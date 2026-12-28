//! Retail's pooled float constants, reproduced in a component.
//!
//! Retail's game code reaches its common float constants (0.0f, 1.0f, pi, epsilon...) from one `lis`/`addi`
//! base and keeps the values in registers like literals (hoisted into f27..f31 across calls). The sources wrote
//! literals; under /LTCG the code generator materializes a literal from a read-only datum of the same value that
//! the program already defines with internal linkage (a namespace-scope `const float` some translation unit
//! uses), and when several such datums sit in one section it forms one base for them. A component has no such
//! datums, so each literal gets its own `__real@` constant and its own `lis`.
//!
//! `pool_sources` reads the target's retail code for constants loaded at offsets from a shared base and writes
//! one translation unit per group of them: the values as internal-linkage constants in retail's address order,
//! kept alive by an exported function. Linked into the component, they give the target's literals the same
//! shared base (the comparison retargets base and offsets where the bytes agree). Constants retail loads with
//! a `lis` of their own are left out, so they keep theirs.
//!
//! The callees' retail code is read too (`merge`, LTCG_POOL_CALLEES=0 turns it off): a callee whose body depends
//! on pooled datums compiles to retail's only when they exist (0x45a6e8 under 0x369fc0). Every group after the
//! first sits in a section of its own, so LTCG forms one base per group as retail did (0x56af20: a second base at
//! 0x82033bc0); in one section it formed a single base for all.
//!
//! Vector constants count too (16 bytes, loaded with lvx/lvx128 indexed off the base by an `li`; 0x4616a0 reaches
//! 0.0f and two vectors off one base): they become `const __vector4` datums in the group.
//!
//! LTCG_POOL=0 or `// @ltcg-nopool` in the target's source turns it off; a source that defines its own file-scope
//! float constants gets no pool (see `enabled`).

use super::compare::{access, holds_in_retail};
use super::project::RETAIL_BASE;
use super::py::{self, sext, w};
use std::collections::{BTreeMap, HashMap};

/// One pooled constant: retail address and its 4 or 8 bytes; or, with `name`, a read-only datum retail derives a
/// pointer to from the group's base (`addi rT,base,offset`) that the target's source names with
/// `// @ltcg-pool-datum DAT_<va>`: its retail bytes, defined under that name in the group's section.
#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub address: i64,
    pub bytes: Vec<u8>,
    pub name: Option<String>,
}

/// Whether to add retail's pool for a target with this source: not with LTCG_POOL=0 or `// @ltcg-nopool`, and
/// not when the source defines float constants of its own at file scope (`const float k = ...;`, a const float
/// array): those sources build their pool themselves, and a second datum of the same value would compete with
/// theirs (0x266908, 0x3a6ac8).
pub fn enabled(text: &str) -> bool {
    use regex::Regex;
    use std::sync::OnceLock;
    static OWN: OnceLock<Regex> = OnceLock::new();
    let own = OWN.get_or_init(|| {
        Regex::new(r"(?m)^\s*(?:static\s+|extern\s+)?const\s+(?:float|double|real)\s+(\w+)\s*(?:\[[^\]]*\])?\s*=").unwrap()
    });
    // the source's own float constants turn the pool off, except the datums it binds with @ltcg-pool-datum
    let named: Vec<String> = named_datums(text).into_values().collect();
    let own_constants = own.captures_iter(text).any(|c| !named.iter().any(|n| n == &c[1]));
    std::env::var("LTCG_POOL").map_or(true, |v| v != "0") && !text.contains("@ltcg-nopool") && !own_constants
}

/// Whether a retail address lies in the image's read-only data (before the first code section).
fn read_only(image: &[u8], address: i64) -> bool {
    let rva = address - RETAIL_BASE;
    let sections = crate::pe::pe_sections(image);
    sections.iter().any(|s| s.flags & 0x20 == 0 && s.flags & 0x8000_0000 == 0 && s.va <= rva && rva < s.va + s.vsize)
}

/// Groups of constants retail's code at ``rva`` (``size`` bytes) loads at offsets from one lis/addi base (lfs/lfd,
/// and vector loads indexed off it by an `li`), each group with at least two distinct addresses, in address order.
/// Groups that share an address are merged. A base is followed in address order and along every path where its
/// register keeps it (compare::holds_in_retail: only writes end it, not calls).
pub fn groups(image: &[u8], rva: i64, size: i64) -> Vec<Vec<Constant>> {
    groups_named(image, rva, size, &BTreeMap::new())
}

/// The datums a source names with `// @ltcg-pool-datum <name> <retail va>` (one per line): {retail address: name}.
/// The source defines the datum itself (`const real_matrix4x3 global_identity4x3 = {...};`); `place_datums` puts that
/// definition in its group's section in the build's copy.
pub fn named_datums(text: &str) -> BTreeMap<i64, String> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        if let Some(at) = line.find("@ltcg-pool-datum") {
            let words: Vec<&str> = line[at + "@ltcg-pool-datum".len()..].split_whitespace().collect();
            if let [name, va, ..] = words.as_slice() {
                if let Ok(a) = i64::from_str_radix(va.trim_start_matches("0x"), 16) {
                    out.insert(if a < RETAIL_BASE { a + RETAIL_BASE } else { a }, name.to_string());
                }
            }
        }
    }
    out
}

/// The target's text with each named datum's definition (a statement `const ... <name> = ...;` at the start of a
/// line) wrapped in the section of its group (`.rdp<g>` for every group after the first, as pool_sources places
/// them): retail derives the datum's address from that group's base.
pub fn place_datums(text: &str, groups: &[Vec<Constant>]) -> String {
    let mut out = text.to_string();
    for (g, group) in groups.iter().enumerate() {
        if g == 0 {
            continue;
        }
        for c in group {
            let Some(name) = &c.name else { continue };
            let lines: Vec<&str> = out.lines().collect();
            let Some(start) = lines.iter().position(|l| {
                let t = l.trim_start();
                (t.starts_with("const ") || t.starts_with("static const ") || t.starts_with("extern const "))
                    && t.contains(&format!(" {} ", name))
                    && t.contains('=')
            }) else {
                continue;
            };
            let end = (start..lines.len()).find(|&i| lines[i].trim_end().ends_with(';')).unwrap_or(start);
            let mut rebuilt: Vec<String> = Vec::new();
            for (i, l) in lines.iter().enumerate() {
                if i == start {
                    rebuilt.push(format!("#pragma const_seg(\".rdp{}\")", g));
                }
                rebuilt.push(l.to_string());
                if i == end {
                    rebuilt.push("#pragma const_seg()".into());
                }
            }
            out = rebuilt.join("\n") + "\n";
        }
    }
    out
}

/// groups, and the datums in ``named`` (retail addresses) that retail's code derives a pointer to from a group's
/// base with an `addi` (0xfe428: &global_identity4x3.up off the base of 1/255, the damage owner off the base of
/// 0.5f). Retail keeps such a pointer's base in its register, so the datum lies in the group's section; a named
/// datum joins its group as a byte copy of retail's data (to the next constant, at most 64 bytes) and keeps a
/// group of one float alive.
pub fn groups_named(image: &[u8], rva: i64, size: i64, named: &BTreeMap<i64, String>) -> Vec<Vec<Constant>> {
    let code = py::slice(image, rva, rva + size);
    let words = code.len() / 4;
    // value: (constant, formed by lis then addi); small: an `li` immediate (the index of a vector load)
    let mut value: [Option<(i64, bool)>; 32] = [None; 32];
    let mut small: [Option<i64>; 32] = [None; 32];
    // stack slots holding a formed base (`stw rB,d(r1)` of a base, reloaded later by `lwz rX,d(r1)`)
    let mut spilled: BTreeMap<i64, i64> = BTreeMap::new();
    let mut by_base: BTreeMap<i64, BTreeMap<i64, usize>> = BTreeMap::new();
    // every base the scan sees formed: (index of its addi, register, base); every vector load with the `li` offset its
    // index register held in the scan
    let mut definitions: Vec<(usize, u32, i64)> = Vec::new();
    let mut vector_sites: Vec<(usize, Option<i64>)> = Vec::new();
    for i in 0..words {
        let word = w(code, 4 * i);
        let (op, rt, ra) = (word >> 26, ((word >> 21) & 31) as usize, ((word >> 16) & 31) as usize);
        if op == 18 && word & 1 != 0 {
            for r in [0usize, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] {
                value[r] = None;
                small[r] = None;
            }
            continue;
        }
        if op == 15 && ra == 0 {
            value[rt] = Some((((word & 0xFFFF) as i64) << 16, false));
            small[rt] = None;
            continue;
        }
        if op == 14 && ra == 0 {
            value[rt] = None;
            small[rt] = Some(sext((word & 0xFFFF) as i64, 16));
            continue;
        }
        if op == 14 && ra != 0 {
            if let Some((v, false)) = value[ra] {
                let base = (v + sext((word & 0xFFFF) as i64, 16)) & 0xFFFF_FFFF;
                value[rt] = Some((base, true));
                small[rt] = None;
                definitions.push((i, rt as u32, base));
                continue;
            }
            // a pointer derived from a formed base: a named datum of the group (size 0 until the group is known)
            if let Some((base, true)) = value[ra] {
                let address = (base + sext((word & 0xFFFF) as i64, 16)) & 0xFFFF_FFFF;
                if named.contains_key(&address) {
                    by_base.entry(base).or_default().entry(address).or_insert(0);
                }
            }
        }
        if (op == 48 || op == 50) && ra != 0 {
            if let Some((base, true)) = value[ra] {
                let address = (base + sext((word & 0xFFFF) as i64, 16)) & 0xFFFF_FFFF;
                let n = access(op).unwrap_or(4) as usize;
                by_base.entry(base).or_default().insert(address, n);
            }
            continue;
        }
        // 16-byte vector loads (lvx, lvxl, lvx128, lvxl128) indexed off the base by an `li` (0x4616a0: two vector
        // constants and 0.0f off one base), or through a base of their own
        if vector_load(word) {
            let rb = ((word >> 11) & 31) as usize;
            vector_sites.push((i, small[rb]));
            let at = match (ra, value[ra], small[rb], value[rb]) {
                (0, _, _, Some((v, true))) => Some((v, v)),
                (_, Some((base, true)), Some(o), _) if ra != 0 => Some((base, (base + o) & 0xFFFF_FFFF)),
                _ => None,
            };
            if let Some((base, address)) = at {
                by_base.entry(base).or_default().insert(address, 16);
            }
            continue;
        }
        // a base spilled to the stack and reloaded (0x34eba0: `stw r11,160(r1)` after the addi, then `lwz r8,160(r1);
        // lfs f0,1548(r8)` deep in a loop): the reload holds the base again
        if op == 36 && ra == 1 {
            let slot = sext((word & 0xFFFF) as i64, 16);
            match value[rt] {
                Some((base, true)) => {
                    spilled.insert(slot, base);
                }
                _ => {
                    spilled.remove(&slot);
                }
            }
            continue;
        }
        if op == 32 && ra == 1 {
            if let Some(&base) = spilled.get(&sext((word & 0xFFFF) as i64, 16)) {
                value[rt] = Some((base, true));
                small[rt] = None;
                continue;
            }
        }
        // anything else that writes a general register ends what it held
        if let Some(r) = super::compare::written_register(word) {
            value[r as usize] = None;
            small[r as usize] = None;
        }
        if matches!(op, 33 | 35 | 41 | 43 | 37 | 39 | 45 | 49 | 51 | 53 | 55) {
            value[ra] = None;
            small[ra] = None;
        }
    }
    // the same loads wherever the base register holds the base on every path, past what the scan ends: another
    // block's write in address order, or a call retail's code reads the register after (0x570fd8: r5 off
    // `lis r11,-32254; addi r5,r11,17108` loads 1.5f before `bl actor_executing_layer`, 3.0f and 2.5f on the paths
    // after it; the scan kept one constant and dropped the group)
    let vector_li: HashMap<usize, Option<i64>> = vector_sites.into_iter().collect();
    for &(k, register, base) in definitions.iter().filter(|d| d.1 != 0) {
        let holds = holds_in_retail(code, words, k, register);
        for j in (0..words).filter(|&j| holds[j]) {
            let word = w(code, 4 * j);
            let (op, ra, rb) = (word >> 26, (word >> 16) & 31, (word >> 11) & 31);
            let at = if vector_load(word) {
                match (ra, vector_li.get(&j).copied().flatten()) {
                    (0, _) if rb == register => Some((0, 16)),
                    (r, Some(o)) if r == register => Some((o, 16)),
                    _ => None,
                }
            } else if (op == 48 || op == 50) && ra == register {
                Some((sext((word & 0xFFFF) as i64, 16), access(op).unwrap_or(4) as usize))
            } else if op == 14 && ra == register && (word >> 21) & 31 != register
                && named.contains_key(&((base + sext((word & 0xFFFF) as i64, 16)) & 0xFFFF_FFFF))
            {
                Some((sext((word & 0xFFFF) as i64, 16), 0))
            } else {
                None
            };
            if let Some((offset, n)) = at {
                let held = by_base.entry(base).or_default();
                let address = (base + offset) & 0xFFFF_FFFF;
                if n == 0 {
                    held.entry(address).or_insert(0);
                } else {
                    held.insert(address, n);
                }
            }
        }
    }
    let mut sets: Vec<BTreeMap<i64, usize>> = Vec::new();
    for (_, addresses) in by_base {
        let addresses: BTreeMap<i64, usize> =
            addresses.into_iter().filter(|(a, n)| read_only(image, *a) && read_only(image, *a + (*n).max(1) as i64 - 1)).collect();
        if addresses.len() < 2 {
            continue;
        }
        let mut merged = addresses;
        let mut rest = Vec::new();
        for s in sets.drain(..) {
            if s.keys().any(|a| merged.contains_key(a)) {
                merged.extend(s);
            } else {
                rest.push(s);
            }
        }
        rest.push(merged);
        sets = rest;
    }
    let mut out = Vec::new();
    for s in sets {
        let mut group = Vec::new();
        let addresses: Vec<i64> = s.keys().copied().collect();
        for (k, (address, n)) in s.into_iter().enumerate() {
            let at = address - RETAIL_BASE;
            if n == 0 {
                // a named datum: retail's bytes up to the next constant of the group, at most 64, read-only only
                let mut end = addresses.get(k + 1).copied().unwrap_or(address + 64).min(address + 64);
                while end > address + 1 && !read_only(image, end - 1) {
                    end -= 1;
                }
                let bytes = py::slice(image, at, at + (end - address)).to_vec();
                group.push(Constant { address, bytes, name: named.get(&address).cloned() });
                continue;
            }
            group.push(Constant { address, bytes: py::slice(image, at, at + n as i64).to_vec(), name: None });
        }
        // two loads of different widths at one address, or overlapping constants: not a pool of scalars
        if group.windows(2).any(|p| p[0].address + p[0].bytes.len() as i64 > p[1].address) {
            continue;
        }
        out.push(group);
    }
    out.sort_by_key(|g| g[0].address);
    out
}

/// A C++ literal that reads back as exactly these bytes (None for NaN and infinities).
pub fn literal(bytes: &[u8]) -> Option<(&'static str, String)> {
    if bytes.len() == 4 {
        let v = f32::from_bits(u32::from_be_bytes(bytes.try_into().ok()?));
        if !v.is_finite() {
            return None;
        }
        // nine significant digits read back exactly; the shortest form can round past FLT_MAX (C2177)
        let text = format!("{:.8e}f", v);
        // 9 digits of FLT_MAX (3.40282347e38) read as more than FLT_MAX: the compiler rejects it
        let text = if text.trim_end_matches('f').parse::<f64>().map_or(false, |d| d.abs() > f32::MAX as f64) {
            format!("{}3.40282346e38f", if v < 0.0 { "-" } else { "" })
        } else {
            text
        };
        Some(("float", text))
    } else if bytes.len() == 8 {
        let v = f64::from_bits(u64::from_be_bytes(bytes.try_into().ok()?));
        if !v.is_finite() {
            return None;
        }
        Some(("double", format!("{:.16e}", v)))
    } else if bytes.len() == 16 {
        // a vector constant: its four lanes as floats (vector loads off the pooled base, 0x4616a0)
        let lanes: Option<Vec<String>> = bytes.chunks(4).map(|c| literal(c).map(|(_, t)| t)).collect();
        Some(("__vector4", format!("{{ {} }}", lanes?.join(", "))))
    } else {
        None
    }
}

/// (file name, text) of one translation unit per group: its constants in address order, each
/// stored by an exported function so the datum is emitted (a volatile read through its address instead keeps the
/// datum but stops the code generator from materializing literals from it).
pub fn pool_sources(groups: &[Vec<Constant>], flags: &[String]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (g, group) in groups.iter().enumerate() {
        let mut text = format!("// @flags {}\n", flags.join(" "));
        text.push_str(&format!("/* retail's pooled constants {:#x}..{:#x} (ltcg pool) */\n", group[0].address, group.last().unwrap().address));
        // vector constants (16 bytes) need the vector type
        let vectors = group.iter().any(|c| c.bytes.len() == 16 && literal(&c.bytes).is_some());
        if vectors {
            text.push_str("#include <vectorintrinsics.h>\n");
        }
        // every group after the first in a section of its own: retail reaches each group from a base of its own
        // (they lie more than 32K apart or in other sections); packed into one section, LTCG forms one base for all
        // of them (0x56af20: 0.25f and 1/15 from a second base at 0x82033bc0)
        if g > 0 {
            text.push_str(&format!("#pragma const_seg(\".rdp{}\")\n", g));
        }
        let mut reads = Vec::new();
        let mut datums = 0;
        for (k, c) in group.iter().enumerate() {
            // a named datum (@ltcg-pool-datum): the target's source defines it (place_datums puts it in this section)
            if c.name.is_some() {
                datums += 1;
                continue;
            }
            let (kind, value) = match literal(&c.bytes) {
                Some(l) => l,
                None => continue,
            };
            let name = format!("bfb_pool_{}_{}", g, k);
            text.push_str(&format!("const {} {} = {}; /* {:#x} */\n", kind, name, value, c.address));
            let sink = match kind {
                "float" => "f",
                "double" => "d",
                _ => "v",
            };
            reads.push(format!("    {}[{}] = {};\n", sink, k, name));
        }
        if reads.len() + datums < 2 || reads.is_empty() {
            continue;
        }
        text.push_str(&format!(
            "extern \"C\" __declspec(dllexport) void bfb_pool_keep_{}(float *f, double *d{})\n{{\n",
            g,
            if vectors { ", __vector4 *v" } else { "" }
        ));
        for r in reads {
            text.push_str(&r);
        }
        text.push_str("}\n");
        if g > 0 {
            text.push_str("#pragma const_seg()\n");
        }
        out.push((format!("bfb_pool_{}.cpp", g), text));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literals_round_trip() {
        for bits in [0x7f7f_ffffu32, 0x3f80_0000, 0, 0x4049_0fdb, 0x38d1_b717, 0x8000_0000, 0x3a83_126f, 0x0000_0001] {
            let (_, text) = literal(&bits.to_be_bytes()).unwrap();
            let parsed: f32 = text.trim_end_matches('f').parse().unwrap();
            assert_eq!(parsed.to_bits(), bits, "{}", text);
        }
        let (_, text) = literal(&0x4000_0000_0000_0000u64.to_be_bytes()).unwrap();
        assert_eq!(text, "2.0000000000000000e0");
        assert!(literal(&0x7fc0_0000u32.to_be_bytes()).is_none());
        let mut vector = Vec::new();
        for bits in [0x4040_0000u32; 4] {
            vector.extend(bits.to_be_bytes());
        }
        assert_eq!(literal(&vector).unwrap(), ("__vector4", "{ 3.00000000e0f, 3.00000000e0f, 3.00000000e0f, 3.00000000e0f }".to_string()));
        // lvx128 v0,r28,r10 (0x4616a0) and lvx v0,r3,r4; not stvx128 v0,0,r10
        assert!(vector_load(0x101c_50c1) && vector_load(0x7c03_20ce) && !vector_load(0x1000_51c1));
    }
}

/// ``groups`` with ``more`` (a callee's groups) added: a group that shares an address with one already there
/// joins it (its new constants in address order), any other comes after them, so the target's own groups keep
/// their order and their sections.
pub fn merge(groups: &mut Vec<Vec<Constant>>, more: Vec<Vec<Constant>>) {
    for group in more {
        match groups.iter_mut().find(|g| g.iter().any(|c| group.iter().any(|d| d.address == c.address))) {
            Some(g) => {
                let mut joined = g.clone();
                for c in group {
                    if !joined.iter().any(|d| d.address == c.address) {
                        joined.push(c);
                    }
                }
                joined.sort_by_key(|c| c.address);
                // two widths at one place: not scalars, leave the group as it was
                if !joined.windows(2).any(|p| p[0].address + p[0].bytes.len() as i64 > p[1].address) {
                    *g = joined;
                }
            }
            None => {
                if !groups.iter().any(|g| g.iter().any(|c| group.iter().any(|d| d.address == c.address))) {
                    groups.push(group);
                }
            }
        }
    }
}

/// Whether the callees' pools join the target's (LTCG_POOL_CALLEES=0 turns it off): a callee whose retail code
/// reaches pooled constants compiles to retail's body only with those datums in the program (0x45a6e8 under
/// 0x369fc0: its strict fsel table needs retail's 1.0f/0.0f datums).
pub fn callees_enabled() -> bool {
    std::env::var("LTCG_POOL_CALLEES").map_or(true, |v| v != "0")
}

#[cfg(test)]
mod merge_tests {
    use super::*;

    fn c(address: i64) -> Constant {
        Constant { address, bytes: vec![0, 0, 0, 0], name: None }
    }

    #[test]
    fn callee_groups_join_or_follow() {
        let mut groups = vec![vec![c(0x100), c(0x200)]];
        merge(&mut groups, vec![vec![c(0x200), c(0x180)], vec![c(0x9000), c(0x9004)]]);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0].iter().map(|k| k.address).collect::<Vec<_>>(), vec![0x100, 0x180, 0x200]);
        assert_eq!(groups[1][0].address, 0x9000);
        // a group that already sits in another is not added twice
        merge(&mut groups, vec![vec![c(0x9000), c(0x9004)]]);
        assert_eq!(groups.len(), 2);
    }
}

/// Whether ``word`` loads a vector register from rA+rB: lvx, lvxl (primary 31) or lvx128, lvxl128 (primary 4).
pub fn vector_load(word: u32) -> bool {
    match word >> 26 {
        31 => matches!((word >> 1) & 0x3FF, 103 | 359),
        4 => matches!(word & 0x7f1, 0x0c1 | 0x2c1),
        _ => false,
    }
}
