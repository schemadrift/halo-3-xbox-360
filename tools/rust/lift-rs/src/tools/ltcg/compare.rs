//! The comparison of a component's linked code with retail (tools/ltcg.py translate and its helpers): branches
//! retargeted to retail's functions, the component's literals and shared constant bases to where retail's code
//! addresses the same bytes, the function's own jump tables moved, and the structured exception handling data
//! compared.

use super::project::RETAIL_BASE;
use super::py::{self, sext, w, R};
use super::source::literal_size;
use indexmap::IndexMap;
use regex::Regex;
use std::collections::{BTreeSet, HashMap};
use std::sync::OnceLock;

/// Where the component is linked: above retail's image, within branch range of its .text.
pub const BASE: i64 = 0x8340_0000;
pub const SEH_HANDLER: &str = "__C_specific_handler";

/// D-form loads and stores: bytes accessed.
pub fn access(op: u32) -> Option<i64> {
    Some(match op {
        48 | 49 | 52 | 53 | 32 | 33 | 36 | 37 => 4,
        50 | 51 | 54 | 55 => 8,
        34 | 35 | 38 | 39 => 1,
        40 | 41 | 42 | 43 | 44 | 45 => 2,
        _ => return None,
    })
}

/// The linked component: its mapped image and its map's symbols.
pub struct Linked<'a> {
    pub image: &'a [u8],
    /// {VA: name} (the last name the map gives an address).
    pub by_address: HashMap<i64, String>,
    /// (VA, name) sorted.
    pub owners: Vec<(i64, String)>,
    /// (start, end) VAs of the map's data contributions.
    pub data: Vec<(i64, i64)>,
    /// {stub name: retail RVA}.
    pub where_: IndexMap<String, i64>,
}

impl<'a> Linked<'a> {
    /// linked(va, size): the image's bytes at a VA (Python slice rules).
    pub fn at(&self, va: i64, size: i64) -> &'a [u8] {
        py::slice(self.image, va - BASE, va - BASE + size)
    }
}

/// ltcg.symbols(mapped): {name: VA} of the map's public symbols, in the map's order.
pub fn symbols(mapped: &str) -> IndexMap<String, i64> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?m)^\s*[0-9a-f]{4}:[0-9a-f]{8}\s+(\S+)\s+([0-9a-f]{8})\s").unwrap());
    let mut out = IndexMap::new();
    for m in re.captures_iter(mapped) {
        out.insert(m[1].to_string(), i64::from_str_radix(&m[2], 16).unwrap());
    }
    out
}

/// ltcg.contributions(mapped, image): (start, end) VAs of the map's data contributions.
pub fn contributions(mapped: &str, image: &[u8]) -> Vec<(i64, i64)> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?m)^\s*([0-9a-f]{4}):([0-9a-f]{8}) ([0-9a-f]{8})H\s+\S+\s+DATA\s*$").unwrap());
    let sections = crate::pe::pe_sections(image);
    let mut out = Vec::new();
    for m in re.captures_iter(mapped) {
        let segment = i64::from_str_radix(&m[1], 16).unwrap();
        if 1 <= segment && segment <= sections.len() as i64 {
            let start = BASE + sections[(segment - 1) as usize].va + i64::from_str_radix(&m[2], 16).unwrap();
            out.push((start, start + i64::from_str_radix(&m[3], 16).unwrap()));
        }
    }
    out
}

/// ltcg.lookup(owners, address): the last owner at or below the address.
pub fn lookup(owners: &[(i64, String)], address: i64) -> Option<&(i64, String)> {
    let i = owners.partition_point(|(a, _)| *a <= address);
    if i == 0 {
        None
    } else {
        Some(&owners[i - 1])
    }
}

/// ltcg.data_run: bytes of the component's data from ``address`` to the next symbol or the end of its
/// contribution (0 outside the data).
pub fn data_run(address: i64, owners: &[(i64, String)], data: &[(i64, i64)]) -> i64 {
    let section = match data.iter().find(|(s, e)| *s <= address && address < *e) {
        Some(s) => *s,
        None => return 0,
    };
    let after = owners.partition_point(|(a, _)| *a <= address);
    let following = owners[after..].iter().map(|(a, _)| *a).find(|a| *a < section.1);
    following.unwrap_or(section.1) - address
}

/// ltcg.component_rva(name): the retail RVA a component member's symbol stands for.
pub fn component_rva(name: Option<&str>, names: &HashMap<String, i64>) -> Option<i64> {
    static FUN: OnceLock<Regex> = OnceLock::new();
    let fun = FUN.get_or_init(|| Regex::new(r"^FUN_8[0-9a-f]{7}$").unwrap());
    let name = name?;
    if name.is_empty() {
        return None;
    }
    if fun.is_match(name) {
        return Some(i64::from_str_radix(&name[4..], 16).unwrap() - RETAIL_BASE);
    }
    // a datum the component defines under its retail name (DAT_8203aac8, global_identity4x3 by value: 0x324588)
    static DAT: OnceLock<Regex> = OnceLock::new();
    if DAT.get_or_init(|| Regex::new(r"^DAT_8[0-9a-f]{7}$").unwrap()).is_match(name) {
        return names.get(name).copied().or_else(|| Some(i64::from_str_radix(&name[4..], 16).unwrap() - RETAIL_BASE));
    }
    names.get(name).copied()
}

fn retail_of(name: Option<&str>, linked: &Linked, names: &HashMap<String, i64>) -> Option<i64> {
    match name {
        Some(n) if linked.where_.contains_key(n) => linked.where_.get(n).copied(),
        _ => component_rva(name, names),
    }
}

/// ltcg.translate: the target's linked bytes with branches and component literals retargeted to retail.
pub fn translate(
    code: &[u8],
    at: i64,
    rva: i64,
    reference: &[u8],
    linked: &Linked,
    names: &HashMap<String, i64>,
    retail: &[u8],
) -> (Vec<u8>, Vec<String>) {
    let mut out = code.to_vec();
    let mut notes = Vec::new();
    let words = code.len() / 4;
    for i in 0..words {
        let word = w(&out, 4 * i);
        let primary = word >> 26;
        if primary == 18 && word & 2 == 0 {
            let destination = at + 4 * i as i64 + sext((word & 0x03FF_FFFC) as i64, 26);
            let name = linked.by_address.get(&destination).map(|s| s.as_str());
            let mut target = retail_of(name, linked, names);
            if at <= destination && destination < at + code.len() as i64 {
                // inside the compared bytes: a local branch, unless a span over funclets took in another function the
                // link placed there (a callee with a retail address of its own)
                match target {
                    Some(t) if destination != at && t != rva + (destination - at) => {}
                    _ => continue,
                }
            }
            if target.is_none() && 4 * i + 4 <= reference.len() {
                let theirs = w(reference, 4 * i);
                if theirs >> 26 == 18
                    && rva + 4 * i as i64 + sext((theirs & 0x03FF_FFFC) as i64, 26) - rva == destination - at
                {
                    target = Some(rva + (destination - at));
                }
            }
            let target = match target {
                Some(t) => t,
                None => {
                    notes.push(format!("+{:#x}: branch to {:#x} ({})", 4 * i, destination, name.unwrap_or("None")));
                    continue;
                }
            };
            let displacement = target - (rva + 4 * i as i64);
            py::put(&mut out, 4 * i, word & 0xFC00_0003 | (displacement & 0x03FF_FFFC) as u32);
        }
    }
    let mut handled = shared_bases(&mut out, words, reference, linked, &mut notes, retail);
    handled.extend(own_tables(&mut out, words, at, rva));
    // The component's own data (literals): a lis/addi pair whose address lies in the component.
    for i in 0..words {
        if handled.contains(&i) {
            continue;
        }
        let word = w(&out, 4 * i);
        if word >> 26 != 15 || (word >> 16) & 31 != 0 {
            continue;
        }
        let (register, high) = ((word >> 21) & 31, (word & 0xFFFF) as i64);
        let uses = literal_uses(&out, words, i, register);
        for j in uses {
            if handled.contains(&j) {
                continue;
            }
            let other = w(&out, 4 * j);
            let full = ((high << 16) + sext(other as i64, 16)) & 0xFFFF_FFFF;
            if !(BASE <= full && full < BASE + 0x100_0000) {
                continue;
            }
            let owner = match lookup(&linked.owners, full) {
                Some(o) => o.clone(),
                None => continue,
            };
            if 4 * j + 4 > reference.len() {
                continue;
            }
            let theirs_high = (w(reference, 4 * i) & 0xFFFF) as i64;
            let theirs_low = (w(reference, 4 * j) & 0xFFFF) as i64;
            let retail_address = ((theirs_high << 16) + sext(theirs_low, 16)) & 0xFFFF_FFFF;
            let mut size = if full == owner.0 { literal_size(&owner.1) } else { 0 };
            if size == 0 {
                size = data_run(full, &linked.owners, &linked.data);
                if size != 0 {
                    if let Some(n) = access(other >> 26) {
                        size = size.min(n);
                    }
                }
            }
            let mut ours: &[u8] = linked.at(full, size);
            let mut theirs: &[u8] = if size != 0 {
                py::slice(retail, retail_address - RETAIL_BASE, retail_address - RETAIL_BASE + size)
            } else {
                b""
            };
            let named_at = retail_of(Some(&owner.1), linked, names);
            if let Some(n) = named_at {
                if full == owner.0 && retail_address == RETAIL_BASE + n {
                    size = 1;
                    ours = b"=";
                    theirs = b"=";
                }
            }
            if size != 0 && ours == theirs {
                py::put(&mut out, 4 * i, word & 0xFFFF_0000 | theirs_high as u32);
                py::put(&mut out, 4 * j, other & 0xFFFF_0000 | theirs_low as u32);
            } else {
                notes.push(format!("+{:#x}: component data {} not found at retail's address", 4 * j, owner.1));
            }
        }
    }
    (out, notes)
}

/// ltcg.own_tables: the function's own jump tables moved from the component's VA to retail's.
pub fn own_tables(out: &mut [u8], words: usize, at: i64, rva: i64) -> BTreeSet<usize> {
    let mut handled = BTreeSet::new();
    let end = at + 4 * words as i64;
    let retail = RETAIL_BASE + rva;
    for i in 0..words {
        if w(out, 4 * i) != 0x4E80_0420 {
            continue;
        }
        let mut j = i + 1;
        // (an entry may name the function's end: an unreachable case, `__assume(0)`, lands on the next function, 0x289a10)
        while j < words && at <= w(out, 4 * j) as i64 && (w(out, 4 * j) as i64) <= end {
            let v = w(out, 4 * j) as i64 - at + retail;
            py::put(out, 4 * j, v as u32);
            handled.insert(j);
            j += 1;
        }
    }
    for i in 0..words.saturating_sub(1) {
        let word = w(out, 4 * i);
        if word >> 26 != 15 || (word >> 16) & 31 != 0 {
            continue;
        }
        let register = (word >> 21) & 31;
        for k in i + 1..words.min(i + 6) {
            let other = w(out, 4 * k);
            if other >> 26 == 14 && (other >> 16) & 31 == register {
                let full = ((((word & 0xFFFF) as i64) << 16) + sext(other as i64, 16)) & 0xFFFF_FFFF;
                if at <= full && full < end {
                    let moved = full - at + retail;
                    let (high, low) = (((moved + 0x8000) >> 16) & 0xFFFF, moved & 0xFFFF);
                    py::put(out, 4 * i, word & 0xFFFF_0000 | high as u32);
                    py::put(out, 4 * k, other & 0xFFFF_0000 | low as u32);
                    handled.insert(i);
                    handled.insert(k);
                }
                break;
            }
        }
    }
    handled
}

/// ltcg.writes_gpr: whether an instruction writes the general register in its first field.
pub fn writes_gpr(word: u32) -> bool {
    let op = word >> 26;
    if matches!(op, 36 | 37 | 38 | 39 | 44 | 45 | 47 | 52 | 53 | 54 | 55 | 62 | 10 | 11 | 16 | 18 | 19 | 48 | 49 | 50 | 51 | 59 | 63 | 4 | 5 | 6 | 3 | 2) {
        return false;
    }
    if op == 31 {
        let extended = (word >> 1) & 0x3FF;
        return !matches!(
            extended,
            151 | 215 | 407 | 183 | 247 | 439 | 149 | 181 | 662 | 918 | 150 | 0 | 32 | 4 | 68 | 54 | 86 | 278 | 246 | 1014 | 598 | 854
                | 467 | 144 | 146 | 178 | 210 | 242 | 535 | 567 | 663 | 695 | 727 | 759 | 983
        );
    }
    true
}

/// The instructions that use the `lis` at ``i`` through ``register``: in the 12 after it, the `addi`s and D-form loads and
/// stores before the register's first overwrite on the straight path; and every D-form load or store the register holds
/// this `lis` for on every path reaching it, past the window (the scheduler hoists a literal's `lis` well above its load:
/// 0x377030, 30 instructions; 0x5c5968, 14, past branches) and inside it (a branch can skip the overwrite: 0x1fb078).
pub fn literal_uses(out: &[u8], words: usize, i: usize, register: u32) -> Vec<usize> {
    let mut uses = Vec::new();
    for j in i + 1..words.min(i + 12) {
        let other = w(out, 4 * j);
        let op = other >> 26;
        if matches!(op, 14 | 32 | 34 | 40 | 42 | 48 | 50 | 36 | 38 | 44 | 52 | 54 | 58 | 62) && (other >> 16) & 31 == register {
            uses.push(j);
        }
        // stop where the base register is overwritten; floating loads and arithmetic name a float register in
        // the same field (`lfs f11` is not a write to r11), so ask written_register instead of the raw field
        if written_register(other) == Some(register) {
            break;
        }
    }
    let holds = holds_base(out, words, i, register);
    for j in i + 1..words {
        let other = w(out, 4 * j);
        if holds[j] && !uses.contains(&j) && matches!(other >> 26, 32 | 34 | 40 | 42 | 48 | 50 | 36 | 38 | 44 | 52 | 54) && (other >> 16) & 31 == register {
            uses.push(j);
        }
    }
    uses.sort_unstable();
    uses
}

/// ltcg.written_register: the general register an instruction writes, or None.
pub fn written_register(word: u32) -> Option<u32> {
    let op = word >> 26;
    if matches!(op, 20 | 21 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30) {
        return Some((word >> 16) & 31);
    }
    if op == 31
        && matches!(
            (word >> 1) & 0x3FF,
            28 | 60 | 124 | 284 | 316 | 412 | 444 | 476 | 24 | 536 | 792 | 824 | 922 | 954 | 986 | 26 | 58 | 27 | 539 | 794 | 413
        )
    {
        return Some((word >> 16) & 31);
    }
    if writes_gpr(word) {
        Some((word >> 21) & 31)
    } else {
        None
    }
}

/// ltcg.shared_bases: constants reached from one base register, retargeted to retail's when every address
/// loaded through the base holds the same bytes in retail as in the component. Past the straight-line scan the
/// base is followed along every path, in any register that holds it and through the stack slots it is spilled to
/// (base_holders).
pub fn shared_bases(
    out: &mut [u8],
    words: usize,
    reference: &[u8],
    linked: &Linked,
    notes: &mut Vec<String>,
    retail: &[u8],
) -> BTreeSet<usize> {
    let mut handled = BTreeSet::new();
    for i in 0..words {
        let word = w(out, 4 * i);
        if word >> 26 != 15 || (word >> 16) & 31 != 0 {
            continue;
        }
        let high_register = (word >> 21) & 31;
        let mut found: Option<usize> = None;
        // the scheduler can sink the addi well below its lis (0x250c48: 8 instructions apart)
        for k in i + 1..words.min(i + 32) {
            let other = w(out, 4 * k);
            if other >> 26 == 14 && (other >> 16) & 31 == high_register {
                found = Some(k);
                break;
            }
            if (other >> 21) & 31 == high_register && writes_gpr(other) {
                break;
            }
        }
        let k = match found {
            Some(k) if 4 * k + 4 <= reference.len() => k,
            _ => continue,
        };
        let addi = w(out, 4 * k);
        let base_register = (addi >> 21) & 31;
        let base = ((((word & 0xFFFF) as i64) << 16) + sext(addi as i64, 16)) & 0xFFFF_FFFF;
        if !(BASE <= base && base < BASE + 0x100_0000) {
            continue;
        }
        // uses: (index, bytes, deriving index or None); derived: {register: index} in insertion order
        let mut uses: Vec<(usize, i64, Option<usize>)> = Vec::new();
        let mut pointers: Vec<usize> = Vec::new();
        let mut derived: IndexMap<u32, usize> = IndexMap::new();
        let mut live = true;
        // vector loads through the base: (index, the `li` giving the offset, or None for offset 0); smalls: {register:
        // index of the `li` that set it}
        let mut vector_uses: Vec<(usize, Option<usize>)> = Vec::new();
        let mut smalls: HashMap<u32, usize> = HashMap::new();
        for j in k + 1..words {
            let other = w(out, 4 * j);
            let (op, first, second) = (other >> 26, (other >> 21) & 31, (other >> 16) & 31);
            if super::pool::vector_load(other) {
                let index = (other >> 11) & 31;
                if live && second == base_register && second != 0 {
                    if let Some(&l) = smalls.get(&index) {
                        vector_uses.push((j, Some(l)));
                    }
                } else if live && second == 0 && index == base_register {
                    vector_uses.push((j, None));
                }
                // a vector load writes no general register
                continue;
            }
            if op == 14 && second == 0 {
                smalls.insert(first, j);
            } else if let Some(r) = written_register(other) {
                smalls.remove(&r);
            }
            if (op == 18 && other & 1 != 0) || (op == 19 && other & 1 != 0) {
                smalls.retain(|r, _| !(*r == 0 || (3..=12).contains(r)));
            }
            if let Some(n) = access(op) {
                if live && second == base_register {
                    uses.push((j, n, None));
                } else if let Some(&d) = derived.get(&second) {
                    uses.push((j, n, Some(d)));
                }
            }
            let written = written_register(other);
            if live && op == 14 && second == base_register && first != base_register {
                derived.insert(first, j);
                pointers.push(j);
                continue;
            }
            if live && op == 31 && (other >> 1) & 0x3FF == 444 && first == base_register && base_register == (other >> 11) & 31 && second != base_register {
                derived.insert(second, j);
                pointers.push(j);
                continue;
            }
            if written == Some(base_register) {
                live = false;
            }
            if let Some(r) = written {
                derived.shift_remove(&r);
            }
            if (op == 18 && other & 1 != 0) || (op == 19 && other & 1 != 0) {
                derived.retain(|r, _| !(*r == 0 || (3..=12).contains(r)));
            }
            if !live && derived.is_empty() {
                break;
            }
        }
        // loads through the base on every path from its addi, though a straight-line scan saw the register
        // overwritten first (another block reused it, e.g. a constant loaded with its own lis on a path that
        // branches away)
        let holds = holds_base(out, words, k, base_register);
        for j in k + 1..words {
            let other = w(out, 4 * j);
            if let Some(n) = access(other >> 26) {
                if holds[j] && (other >> 16) & 31 == base_register && !uses.iter().any(|u| u.0 == j) {
                    uses.push((j, n, None));
                }
            }
        }
        // the same along every path for every register that holds the base, following it through the stack slots
        // it is spilled to (0x30b3f0: r28 stored to 88(r1), reloaded into r28 past another block's write of it and
        // into r27 and r17 for later walks of a table off the base): D-form loads and stores through a holder, and
        // `addi` pointers off one, each checked below as the straight-line ones are
        let holders = base_holders(out, words, k, base_register);
        for j in 0..words {
            if j == i || j == k || 4 * j + 4 > reference.len() || handled.contains(&j) {
                continue;
            }
            let other = w(out, 4 * j);
            let (op, first, second) = (other >> 26, (other >> 21) & 31, (other >> 16) & 31);
            if !holders[j].holds(second) {
                continue;
            }
            if let Some(n) = access(op) {
                if !uses.iter().any(|u| u.0 == j) {
                    uses.push((j, n, None));
                }
            } else if op == 14 && first != second && !pointers.contains(&j) {
                pointers.push(j);
            }
        }
        uses.sort_by_key(|u| u.0);
        if (uses.is_empty() && pointers.is_empty() && vector_uses.is_empty())
            || uses.iter().map(|u| u.0).chain(pointers.iter().copied()).chain(vector_uses.iter().map(|v| v.0)).any(|j| 4 * j + 4 > reference.len())
        {
            continue;
        }
        let theirs_high = w(reference, 4 * i);
        let theirs_addi = w(reference, 4 * k);
        if theirs_high >> 26 != 15 || theirs_addi >> 26 != 14 {
            continue;
        }
        let retail_base = ((((theirs_high & 0xFFFF) as i64) << 16) + sext(theirs_addi as i64, 16)) & 0xFFFF_FFFF;
        let mut patches: Vec<(usize, u32)> = Vec::new();
        let mut proven = true;
        let mut offsets: HashMap<usize, (i64, i64)> = HashMap::new();
        let same = |address: i64, retail_address: i64, size: i64| -> bool {
            let ours = if BASE <= address && address < BASE + 0x100_0000 && size != 0 { Some(linked.at(address, size)) } else { None };
            let theirs = py::slice(retail, retail_address - RETAIL_BASE, retail_address - RETAIL_BASE + size);
            ours.map_or(false, |o| o == theirs && theirs.len() as i64 == size)
        };
        for &j in &pointers {
            let ours = w(out, 4 * j);
            let theirs = w(reference, 4 * j);
            if ours >> 26 == 14 && ours & 0xFFFF_0000 == theirs & 0xFFFF_0000 {
                offsets.insert(j, (sext(ours as i64, 16), sext(theirs as i64, 16)));
                patches.push((j, ours & 0xFFFF_0000 | theirs & 0xFFFF));
            } else if ours >> 26 == 31 && ours == theirs {
                offsets.insert(j, (0, 0));
            } else {
                proven = false;
            }
        }
        if proven {
            for &(j, size, via) in &uses {
                let ours = w(out, 4 * j);
                let theirs = w(reference, 4 * j);
                let (mine, retails) = match via {
                    Some(v) => offsets[&v],
                    None => (0, 0),
                };
                let address = (base + mine + sext(ours as i64, 16)) & 0xFFFF_FFFF;
                let retail_address = (retail_base + retails + sext(theirs as i64, 16)) & 0xFFFF_FFFF;
                if !same(address, retail_address, size) {
                    proven = false;
                    break;
                }
                patches.push((j, ours & 0xFFFF_0000 | theirs & 0xFFFF));
            }
        }
        if proven {
            for &j in &pointers {
                if !uses.iter().any(|u| u.2 == Some(j)) {
                    let address = (base + offsets[&j].0) & 0xFFFF_FFFF;
                    // the run to the next public symbol takes in the internal-linkage datums after this one (the map
                    // names none of them); bounded by where retail's next datum starts (0x369fc0: global_identity4x3, then
                    // pooled constants that differ from retail's neighbours)
                    let theirs = (retail_base + offsets[&j].1) & 0xFFFF_FFFF;
                    let mut run = data_run(address, &linked.owners, &linked.data);
                    let bound = retail_run(retail, theirs);
                    if bound > 0 {
                        run = run.min(bound);
                    }
                    if !same(address, theirs, run) {
                        proven = false;
                    }
                }
            }
        }
        // vector loads off the base: retail's `li` offset where ours and retail's 16 bytes agree
        if proven {
            for &(j, li) in &vector_uses {
                let (mine, retails) = match li {
                    Some(l) => {
                        let (ours, theirs) = (w(out, 4 * l), w(reference, 4 * l));
                        if theirs >> 26 != 14 || theirs & 0x03FF_0000 != ours & 0x03FF_0000 {
                            proven = false;
                            break;
                        }
                        patches.push((l, ours & 0xFFFF_0000 | theirs & 0xFFFF));
                        (sext(ours as i64, 16), sext(theirs as i64, 16))
                    }
                    None => (0, 0),
                };
                if w(out, 4 * j) != w(reference, 4 * j)
                    || !same((base + mine) & 0xFFFF_FFFF, (retail_base + retails) & 0xFFFF_FFFF, 16)
                {
                    proven = false;
                    break;
                }
            }
        }
        // loads and stores off the bare `lis` on a path that skips the `addi` (0x1fb078: `lis r11; bne; addi r11,r11,8700;
        // ...; b`, and on the taken path `lfs f0,8700(r11)` off the `lis` alone): retargeted with the base where ours and
        // retail's bytes agree
        let mut direct: Vec<(usize, u32)> = Vec::new();
        if proven {
            let holds_lis = holds_base(out, words, i, high_register);
            for j in i + 1..words {
                if j == k || 4 * j + 4 > reference.len() || uses.iter().any(|u| u.0 == j) || pointers.contains(&j) || handled.contains(&j) {
                    continue;
                }
                let other = w(out, 4 * j);
                let Some(n) = access(other >> 26) else { continue };
                if !holds_lis[j] || (other >> 16) & 31 != high_register {
                    continue;
                }
                let theirs = w(reference, 4 * j);
                if theirs >> 26 != other >> 26 || theirs & 0x03FF_0000 != other & 0x03FF_0000 {
                    continue;
                }
                let address = ((((word & 0xFFFF) as i64) << 16) + sext(other as i64, 16)) & 0xFFFF_FFFF;
                let retail_address = ((((theirs_high & 0xFFFF) as i64) << 16) + sext(theirs as i64, 16)) & 0xFFFF_FFFF;
                if same(address, retail_address, n) {
                    direct.push((j, other & 0xFFFF_0000 | theirs & 0xFFFF));
                }
            }
        }
        handled.extend(direct.iter().map(|d| d.0));
        handled.insert(i);
        handled.insert(k);
        handled.extend(uses.iter().map(|u| u.0));
        handled.extend(pointers.iter().copied());
        handled.extend(vector_uses.iter().flat_map(|(j, l)| std::iter::once(*j).chain(*l)));
        if !proven {
            notes.push(format!("+{:#x}: constants off a shared base not found at retail's addresses", 4 * i));
            continue;
        }
        py::put(out, 4 * i, word & 0xFFFF_0000 | theirs_high & 0xFFFF);
        py::put(out, 4 * k, addi & 0xFFFF_0000 | theirs_addi & 0xFFFF);
        for (j, value) in patches.into_iter().chain(direct) {
            py::put(out, 4 * j, value);
        }
    }
    handled
}

/// For each instruction, the instructions control reaches it from: the one before it (unless that one branches
/// away for good) and every relative branch (not a call) to it. Jumps through the count register (jump tables) are
/// not followed.
fn predecessors(out: &[u8], words: usize) -> Vec<Vec<usize>> {
    let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); words];
    for i in 0..words {
        let word = w(out, 4 * i);
        let op = word >> 26;
        let unconditional = (op == 18 && word & 1 == 0)
            || (op == 19 && matches!((word >> 1) & 0x3FF, 16 | 528) && (word >> 21) & 0x14 == 0x14 && word & 1 == 0);
        if i + 1 < words && !unconditional {
            predecessors[i + 1].push(i);
        }
        let target = match op {
            18 if word & 2 == 0 && word & 1 == 0 => Some(4 * i as i64 + sext((word & 0x03FF_FFFC) as i64, 26)),
            16 if word & 2 == 0 && word & 1 == 0 => Some(4 * i as i64 + sext((word & 0xFFFC) as i64, 16)),
            _ => None,
        };
        if let Some(t) = target {
            if t >= 0 && t % 4 == 0 && ((t / 4) as usize) < words {
                predecessors[(t / 4) as usize].push(i);
            }
        }
    }
    predecessors
}

/// For each instruction, whether ``register`` holds the value the instruction at ``definition`` gave it on
/// every path reaching it (a must-analysis over the function's branches; calls end volatile registers).
pub fn holds_base(out: &[u8], words: usize, definition: usize, register: u32) -> Vec<bool> {
    let volatile = register == 0 || (3..=12).contains(&register);
    holds_until(out, words, definition, register, |word| volatile && is_call(word))
}

/// holds_base over retail's own code (pool::groups): only a write of the register ends it (an update form's address
/// register too), and a call only for r3 and r4 (its result). Retail's code reads a volatile register past a call
/// only where LTCG knew the callee leaves it alone (0x570fd8: r5, the pooled base, read after `bl
/// actor_executing_layer` on one path); the component's code may not know it, but retail's grouping does not depend
/// on that. Code no branch reaches from the entry (a jump table's cases) holds nothing.
pub fn holds_in_retail(code: &[u8], words: usize, definition: usize, register: u32) -> Vec<bool> {
    let mut holds = holds_until(code, words, definition, register, |word| {
        updated_register(word) == Some(register) || (matches!(register, 3 | 4) && is_call(word))
    });
    for (h, r) in holds.iter_mut().zip(reached(code, words)) {
        *h &= r;
    }
    holds
}

/// Which instructions a path of branches from the entry reaches (jump tables are not followed).
fn reached(out: &[u8], words: usize) -> Vec<bool> {
    let mut successors: Vec<Vec<usize>> = vec![Vec::new(); words];
    for (i, from) in predecessors(out, words).into_iter().enumerate() {
        for p in from {
            successors[p].push(i);
        }
    }
    let mut seen = vec![false; words];
    let mut stack: Vec<usize> = if words > 0 { vec![0] } else { Vec::new() };
    while let Some(i) = stack.pop() {
        if !seen[i] {
            seen[i] = true;
            stack.extend(successors[i].iter().copied().filter(|&s| !seen[s]));
        }
    }
    seen
}

/// The must-analysis behind holds_base: ``register`` holds its value from ``definition`` on until an instruction
/// writes it or ``ends`` says the instruction ends it.
fn holds_until(out: &[u8], words: usize, definition: usize, register: u32, ends: impl Fn(u32) -> bool) -> Vec<bool> {
    let predecessors = predecessors(out, words);
    let out_of = |i: usize, input: bool| -> bool {
        if i == definition {
            return true;
        }
        let word = w(out, 4 * i);
        if written_register(word) == Some(register) || ends(word) {
            return false;
        }
        input
    };
    let mut input = vec![true; words];
    if words > 0 {
        input[0] = false;
    }
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..words {
            let v = !predecessors[i].is_empty() && predecessors[i].iter().all(|&p| out_of(p, input[p]));
            if v != input[i] {
                input[i] = v;
                changed = true;
            }
        }
    }
    input
}

/// Where a base is kept before an instruction: the general registers and the 4-byte stack slots that hold it on
/// every path reaching the instruction (base_holders).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Holders {
    /// bit r: general register r holds it
    pub registers: u32,
    /// the offsets from r1 of the stack slots that hold it, sorted
    pub slots: Vec<i64>,
}

impl Holders {
    /// Whether general register ``register`` holds it (never r0, which reads as 0 in an address).
    pub fn holds(&self, register: u32) -> bool {
        register != 0 && register < 32 && self.registers & (1 << register) != 0
    }

    fn meet(&self, other: &Holders) -> Holders {
        Holders {
            registers: self.registers & other.registers,
            slots: self.slots.iter().copied().filter(|s| other.slots.binary_search(s).is_ok()).collect(),
        }
    }
}

/// The general registers a call ends: r0, r3..r12.
const VOLATILE: u32 = 1 | 0x1FF8;

/// A caller's frame below this offset from r1 is the callee's to write: the back chain, the reserved words and the
/// eight register parameters' 8-byte home slots from 20(r1) (stack parameters start at 84(r1): 0x30b3f0 reads its
/// first one at 452(r1) after `stwu r1,-368(r1)`).
const CALLEE_AREA: i64 = 20 + 8 * 8;

/// Indexed (primary 31) stores: of general, floating and vector registers, stswi/stswx, dcbz.
const INDEXED_STORES: &[u32] = &[
    135, 149, 150, 151, 167, 181, 183, 199, 214, 215, 231, 247, 407, 439, 487, 647, 661, 662, 663, 679, 695, 725, 727,
    759, 903, 918, 935, 983, 1014,
];
/// The indexed stores of general registers.
const INDEXED_GPR_STORES: &[u32] = &[149, 150, 151, 181, 183, 214, 215, 247, 407, 439, 661, 662, 725, 918];
/// Indexed (primary 31) loads and cache hints: they write no memory.
const INDEXED_LOADS: &[u32] = &[
    6, 7, 20, 21, 23, 38, 39, 53, 54, 55, 71, 84, 86, 87, 103, 119, 246, 278, 279, 311, 341, 343, 359, 373, 375, 470,
    519, 533, 534, 535, 551, 567, 597, 599, 631, 775, 790, 807, 982,
];

/// Whether an instruction calls: `bl`, `bcl`, `bclrl`, `bcctrl`.
fn is_call(word: u32) -> bool {
    matches!(word >> 26, 16 | 18 | 19) && word & 1 != 0
}

/// The register an update-form load or store (`lwzu`, `stwu`, `lfsu`, `lwzux`...) writes its address back to
/// (written_register names only the loaded register).
fn updated_register(word: u32) -> Option<u32> {
    let update = match word >> 26 {
        33 | 35 | 37 | 39 | 41 | 43 | 45 | 49 | 51 | 53 | 55 => true,
        58 | 62 => word & 3 == 1,
        31 => matches!((word >> 1) & 0x3FF, 53 | 55 | 119 | 181 | 183 | 247 | 311 | 373 | 375 | 439 | 567 | 631 | 695 | 759),
        _ => false,
    };
    let ra = (word >> 16) & 31;
    if update && ra != 0 {
        Some(ra)
    } else {
        None
    }
}

/// Whether an instruction pushes a stack frame: `stwu r1,d(r1)`, `stdu r1,d(r1)`, `stwux r1,r1,rB`.
fn pushes_frame(word: u32) -> bool {
    let (op, rs, ra) = (word >> 26, (word >> 21) & 31, (word >> 16) & 31);
    rs == 1 && ra == 1 && (op == 37 || (op == 62 && word & 3 == 1) || (op == 31 && (word >> 1) & 0x3FF == 183))
}

/// What an instruction writes in the stack frame.
enum StackWrite {
    Nothing,
    /// the bytes [start, end) at offsets from r1
    Bytes(i64, i64),
    /// anything: a store through r1 at an offset in a register, or r1 itself changed
    Anything,
}

fn stack_write(word: u32) -> StackWrite {
    if written_register(word) == Some(1) || updated_register(word) == Some(1) {
        return StackWrite::Anything;
    }
    let (op, rs, ra, rb) = (word >> 26, (word >> 21) & 31, (word >> 16) & 31, (word >> 11) & 31);
    let d = sext((word & 0xFFFF) as i64, 16);
    match op {
        36 | 38 | 44 | 52 | 54 if ra == 1 => StackWrite::Bytes(d, d + access(op).unwrap_or(8)),
        // stmw rS..r31
        47 if ra == 1 => StackWrite::Bytes(d, d + 4 * (32 - rs as i64)),
        // std (stdu moves r1: above)
        62 if ra == 1 => {
            let ds = sext((word & 0xFFFC) as i64, 16);
            StackWrite::Bytes(ds, ds + 8)
        }
        31 if (ra == 1 || rb == 1) && INDEXED_STORES.contains(&((word >> 1) & 0x3FF)) => StackWrite::Anything,
        // VMX128 stores: stvewx128, stvx128, stvxl128, stvlx128, stvrx128, stvlxl128, stvrxl128
        4 if (ra == 1 || rb == 1) && matches!(word & 0x7F1, 0x181 | 0x1C1 | 0x3C1 | 0x501 | 0x541 | 0x701 | 0x741) => {
            StackWrite::Anything
        }
        _ => StackWrite::Nothing,
    }
}

/// The lowest offset from r1 whose address the function takes (`addi rX,r1,d`): the slots from there up may be
/// written through that address (by a callee, or a store through another register), so a base is followed only
/// through slots below it. In a function that pushes a frame a negative offset is the register save area at the
/// top of the frame (`addi r12,r1,-104` before a save helper), above every slot. i64::MIN (no slot followed) when r1
/// reaches anything else (copied, combined, stored).
fn stack_escape(out: &[u8], words: usize) -> i64 {
    let pushes = (0..words).any(|i| pushes_frame(w(out, 4 * i)));
    let mut lowest = i64::MAX;
    for i in 0..words {
        let word = w(out, 4 * i);
        let (op, rt, ra) = (word >> 26, (word >> 21) & 31, (word >> 16) & 31);
        let xo = (word >> 1) & 0x3FF;
        let escapes = match op {
            // the address of a stack slot, or the frame moved (addi r1,r1,d)
            14 if ra == 1 => {
                let d = sext((word & 0xFFFF) as i64, 16);
                if rt != 1 && !(pushes && d < 0) {
                    lowest = lowest.min(d);
                }
                false
            }
            // loads and stores through r1 let nothing escape; a store of r1 does, but for the frame's push
            32..=47 | 58 | 62 => {
                let stores_r1 = match op {
                    36..=39 | 44 | 45 | 62 => rt == 1,
                    47 => rt <= 1,
                    _ => false,
                };
                stores_r1 && !pushes_frame(word)
            }
            // floating and vector loads and stores name a general register only for their address
            4 | 48..=55 => false,
            31 if INDEXED_STORES.contains(&xo) || INDEXED_LOADS.contains(&xo) => {
                rt == 1 && INDEXED_GPR_STORES.contains(&xo) && !pushes_frame(word)
            }
            _ => reg_fields(word).iter().any(|&(bit, class)| class == 0 && (word >> bit) & 31 == 1),
        };
        if escapes {
            return i64::MIN;
        }
    }
    lowest
}

/// For each instruction, where the value the instruction at ``definition`` gave ``register`` (a constant base) is
/// held on every path reaching it: holds_base over every general register and over the stack slots the base is
/// spilled to. A `stw` of a holder to d(r1) makes the slot a holder, an `lwz` from a holding slot makes its register
/// one; a store over the slot ends it (a store through r1 at an offset in a register, or a change of r1, ends every
/// slot), a write ends a register (update forms end their address register), a call ends the volatile registers and
/// the slots in its parameter area, and slots at or above an address the function takes are not followed
/// (stack_escape). Code only a jump table reaches holds nothing.
pub fn base_holders(out: &[u8], words: usize, definition: usize, register: u32) -> Vec<Holders> {
    let predecessors = predecessors(out, words);
    let followed = stack_escape(out, words);
    let after = |i: usize, input: &Holders| -> Holders {
        let word = w(out, 4 * i);
        let (op, rt, ra) = (word >> 26, (word >> 21) & 31, (word >> 16) & 31);
        let d = sext((word & 0xFFFF) as i64, 16);
        let mut h = input.clone();
        match stack_write(word) {
            StackWrite::Nothing => {}
            StackWrite::Anything => h.slots.clear(),
            StackWrite::Bytes(start, end) => h.slots.retain(|&s| s + 4 <= start || end <= s),
        }
        // a spill: `stw` of a holder to a stack slot
        if op == 36 && ra == 1 && input.holds(rt) && d < followed {
            if let Err(at) = h.slots.binary_search(&d) {
                h.slots.insert(at, d);
            }
        }
        // a reload: `lwz` from a slot that holds it (into any register but r1, whose load ends the frame's slots)
        let reload = op == 32 && ra == 1 && rt != 1 && input.slots.binary_search(&d).is_ok();
        for r in [written_register(word), updated_register(word)].into_iter().flatten() {
            h.registers &= !(1 << r);
        }
        if is_call(word) {
            h.registers &= !VOLATILE;
            h.slots.retain(|&s| s >= CALLEE_AREA);
        }
        if reload {
            h.registers |= 1 << rt;
        }
        if i == definition {
            h.registers |= 1 << register;
        }
        h
    };
    // None: no path from the entry reaches it yet (the meet's identity)
    let mut input: Vec<Option<Holders>> = vec![None; words];
    if words > 0 {
        input[0] = Some(Holders::default());
    }
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..words {
            let mut meet: Option<Holders> = None;
            for &p in &predecessors[i] {
                if let Some(h) = &input[p] {
                    let o = after(p, h);
                    meet = Some(match meet {
                        None => o,
                        Some(m) => m.meet(&o),
                    });
                }
            }
            if meet.is_some() && meet != input[i] {
                input[i] = meet;
                changed = true;
            }
        }
    }
    input.into_iter().map(Option::unwrap_or_default).collect()
}

/// ltcg.seh_problem: why the target's structured exception handling data differs from retail's (None when it
/// agrees).
pub fn seh_problem(
    rva: i64,
    at: i64,
    size: i64,
    table: &IndexMap<String, i64>,
    linked: &Linked,
    pe: &[u8],
    stubs: &IndexMap<String, i64>,
) -> R<Option<String>> {
    let handler = table.get(SEH_HANDLER).copied();
    let retail_handler = stubs.get(SEH_HANDLER).copied();
    let ours = match handler {
        Some(h) if at - 8 >= BASE => py::word(linked.at(at - 8, 4), 0)? as i64 == h,
        _ => false,
    };
    let theirs = match retail_handler {
        Some(h) if rva >= 8 => py::word(pe, rva - 8)? as i64 == RETAIL_BASE + h,
        _ => false,
    };
    if !ours && !theirs {
        return Ok(None);
    }
    if ours != theirs {
        return Ok(Some(format!("{} prefix only in {}", SEH_HANDLER, if ours { "the component" } else { "retail" })));
    }
    let mine = py::word(linked.at(at - 4, 4), 0)? as i64;
    let retail = py::word(pe, rva - 4)? as i64;
    let count = py::word(linked.at(mine, 4), 0)? as i64;
    let retail_count = py::word(pe, retail - RETAIL_BASE)? as i64;
    if count != retail_count || !(0 < count && count < 256) {
        return Ok(Some(format!("SEH scope count {} (retail {})", count, retail_count)));
    }
    let a = linked.at(mine + 4, 16 * count);
    let b = py::slice(pe, retail - RETAIL_BASE + 4, retail - RETAIL_BASE + 4 + 16 * count);
    for k in 0..4 * count {
        let x = py::word(a, 4 * k)? as i64;
        let y = py::word(b, 4 * k)? as i64;
        let left = if at <= x && x < at + size { x - at } else { x };
        let right = if 0 <= y - RETAIL_BASE - rva && y - RETAIL_BASE - rva < size { y - RETAIL_BASE - rva } else { y };
        if left != right {
            return Ok(Some(format!("SEH scope table word {} differs ({:#x}, retail {:#x})", k, x, y)));
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------- register-blind distance

/// The register fields of a PowerPC word: (bit shift, class) for each field that names a register, class 0 GPR,
/// 1 FPR, 2 VR. Everything else in the word (opcode, immediates, condition fields, SPR numbers) is the word's shape.
fn reg_fields(word: u32) -> Vec<(u32, u8)> {
    let op = word >> 26;
    let g = |s: &[u32]| s.iter().map(|&b| (b, 0u8)).collect::<Vec<_>>();
    match op {
        7 | 8 | 12 | 13 | 14 | 15 | 24 | 25 | 26 | 27 | 28 | 29 | 32..=47 | 58 | 62 => g(&[21, 16]),
        10 | 11 => g(&[16]),
        48..=55 => vec![(21, 1), (16, 0)],
        20 | 21 => g(&[21, 16]),
        23 => g(&[21, 16, 11]),
        31 => {
            let xo = (word >> 1) & 0x3FF;
            match xo {
                0 | 32 => g(&[16, 11]),                                    // cmp, cmpl: BF is shape
                339 | 467 | 371 | 19 | 144 | 146 | 83 | 595 | 210 => vec![], // spr, cr, msr moves: all shape
                535 | 567 | 599 | 631 | 663 | 695 | 727 | 759 | 983 => vec![(21, 1), (16, 0), (11, 0)],
                7 | 39 | 71 | 103 | 135 | 167 | 199 | 231 | 359 | 487 | 519 | 551 | 647 | 679 | 775 | 807 => {
                    vec![(21, 2), (16, 0), (11, 0)]
                }
                _ => g(&[21, 16, 11]),
            }
        }
        59 | 63 => {
            let xo5 = (word >> 1) & 0x1F;
            let xo10 = (word >> 1) & 0x3FF;
            if op == 63 && (xo10 == 0 || xo10 == 32) {
                vec![(16, 1), (11, 1)]
            } else if op == 63 && matches!(xo10, 583 | 711 | 70 | 38 | 134 | 64) {
                vec![]
            } else if xo5 >= 18 {
                vec![(21, 1), (16, 1), (11, 1), (6, 1)]
            } else {
                vec![(21, 1), (16, 1), (11, 1)]
            }
        }
        4 => vec![(21, 2), (16, 2), (11, 2)],
        _ => vec![],
    }
}

/// A word with its register fields cleared: two words with the same shape differ at most in registers.
fn shape(word: u32) -> u32 {
    // branch displacements follow layout, not code: a shift anywhere earlier changes them all
    let mut s = match word >> 26 {
        16 => word & !0xFFFC,
        18 => word & !0x03FF_FFFC,
        _ => word,
    };
    for (b, _) in reg_fields(word) {
        s &= !(31 << b);
    }
    s
}

/// Differing bytes with register numbers ignored: the words are aligned by their shapes (opcode, immediates and
/// every non-register field; longest common subsequence) and each unaligned word counts 4 bytes. 0 means the code is
/// retail's up to which registers hold what.
pub fn regblind(candidate: &[u8], reference: &[u8]) -> i64 {
    regdist(candidate, reference, false)
}

/// regblind with the renaming check: aligned words also count as different when no single bijective renaming per
/// class maps ours onto retail's (strict; stricter than register allocation needs, since one register holds
/// different values in different places).
pub fn regdist(candidate: &[u8], reference: &[u8], strict: bool) -> i64 {
    let a: Vec<u32> = candidate.chunks(4).filter(|c| c.len() == 4).map(|c| u32::from_be_bytes([c[0], c[1], c[2], c[3]])).collect();
    let b: Vec<u32> = reference.chunks(4).filter(|c| c.len() == 4).map(|c| u32::from_be_bytes([c[0], c[1], c[2], c[3]])).collect();
    let (n, m) = (a.len(), b.len());
    if n == 0 || m == 0 || n * m > 40_000_000 {
        return 4 * n.max(m) as i64;
    }
    let sa: Vec<u32> = a.iter().map(|&w| shape(w)).collect();
    let sb: Vec<u32> = b.iter().map(|&w| shape(w)).collect();
    // LCS table, row-major (n+1) x (m+1)
    let mut t = vec![0u16; (n + 1) * (m + 1)];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            t[i * (m + 1) + j] = if sa[i] == sb[j] {
                t[(i + 1) * (m + 1) + j + 1] + 1
            } else {
                t[(i + 1) * (m + 1) + j].max(t[i * (m + 1) + j + 1])
            };
        }
    }
    let mut fwd: [HashMap<u32, u32>; 3] = [HashMap::new(), HashMap::new(), HashMap::new()];
    let mut back: [HashMap<u32, u32>; 3] = [HashMap::new(), HashMap::new(), HashMap::new()];
    let (mut i, mut j, mut bad) = (0usize, 0usize, 0i64);
    while i < n && j < m {
        if sa[i] == sb[j] {
            let fields = reg_fields(a[i]);
            let ok = !strict || fields.iter().all(|&(bit, class)| {
                let (x, y) = ((a[i] >> bit) & 31, (b[j] >> bit) & 31);
                let c = class as usize;
                fwd[c].get(&x).map_or(true, |&v| v == y) && back[c].get(&y).map_or(true, |&v| v == x)
            });
            if ok {
                for &(bit, class) in &fields {
                    let (x, y) = ((a[i] >> bit) & 31, (b[j] >> bit) & 31);
                    fwd[class as usize].insert(x, y);
                    back[class as usize].insert(y, x);
                }
            } else {
                bad += 1;
            }
            i += 1;
            j += 1;
        } else if t[(i + 1) * (m + 1) + j] >= t[i * (m + 1) + j + 1] {
            bad += 1;
            i += 1;
        } else {
            bad += 1;
            j += 1;
        }
    }
    bad += (n - i) as i64 + (m - j) as i64;
    4 * bad
}

/// The words of both bodies aligned as regblind aligns them (by shape, longest common subsequence): (candidate
/// index, reference index) in order, None on the side a word is missing from. Empty when too big to align.
pub fn shape_alignment(candidate: &[u8], reference: &[u8]) -> Vec<(Option<usize>, Option<usize>)> {
    let a: Vec<u32> = candidate.chunks(4).filter(|c| c.len() == 4).map(|c| u32::from_be_bytes([c[0], c[1], c[2], c[3]])).collect();
    let b: Vec<u32> = reference.chunks(4).filter(|c| c.len() == 4).map(|c| u32::from_be_bytes([c[0], c[1], c[2], c[3]])).collect();
    let (n, m) = (a.len(), b.len());
    if n == 0 || m == 0 || n * m > 40_000_000 {
        return Vec::new();
    }
    let sa: Vec<u32> = a.iter().map(|&w| shape(w)).collect();
    let sb: Vec<u32> = b.iter().map(|&w| shape(w)).collect();
    let mut t = vec![0u16; (n + 1) * (m + 1)];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            t[i * (m + 1) + j] = if sa[i] == sb[j] { t[(i + 1) * (m + 1) + j + 1] + 1 } else { t[(i + 1) * (m + 1) + j].max(t[i * (m + 1) + j + 1]) };
        }
    }
    let (mut i, mut j) = (0usize, 0usize);
    let mut out = Vec::new();
    while i < n && j < m {
        if sa[i] == sb[j] {
            out.push((Some(i), Some(j)));
            i += 1;
            j += 1;
        } else if t[(i + 1) * (m + 1) + j] >= t[i * (m + 1) + j + 1] {
            out.push((Some(i), None));
            i += 1;
        } else {
            out.push((None, Some(j)));
            j += 1;
        }
    }
    out.extend((i..n).map(|i| (Some(i), None)));
    out.extend((j..m).map(|j| (None, Some(j))));
    out
}

/// Every data address retail's code forms with a `lis` and an `addi` or a load/store displacement, sorted: the
/// starts of retail's data (and of fields it reaches directly), to bound a datum whose extent the component's map
/// does not give (internal-linkage constants have no symbol there).
pub fn retail_starts(retail: &[u8]) -> &'static [i64] {
    static CACHE: OnceLock<Vec<i64>> = OnceLock::new();
    CACHE.get_or_init(|| {
        let sections = crate::pe::pe_sections(retail);
        let data: Vec<(i64, i64)> =
            sections.iter().filter(|s| s.flags & 0x20 == 0).map(|s| (s.va + RETAIL_BASE, s.va + s.vsize + RETAIL_BASE)).collect();
        let mut out = Vec::new();
        for s in sections.iter().filter(|s| s.flags & 0x20 != 0) {
            let code = py::slice(retail, s.va, s.va + s.vsize.min(s.rsize.max(s.vsize)));
            let mut high: [Option<i64>; 32] = [None; 32];
            for i in 0..code.len() / 4 {
                let word = w(code, 4 * i);
                let op = word >> 26;
                let (rd, ra) = (((word >> 21) & 31) as usize, ((word >> 16) & 31) as usize);
                let imm = sext((word & 0xFFFF) as i64, 16);
                if op == 15 && ra == 0 {
                    high[rd] = Some(imm << 16);
                    continue;
                }
                if (op == 14 || access(op).is_some()) && ra != 0 {
                    if let Some(h) = high[ra] {
                        let address = (h + imm) & 0xFFFF_FFFF;
                        if data.iter().any(|(a, b)| *a <= address && address < *b) {
                            out.push(address);
                        }
                    }
                }
                if matches!(op, 16 | 18 | 19) {
                    high = [None; 32];
                } else if let Some(r) = written_register(word) {
                    high[r as usize] = None;
                }
            }
        }
        out.sort();
        out.dedup();
        out
    })
}

/// Bytes from ``retail_address`` to the next start of retail's data after it (0 when none is known).
pub fn retail_run(retail: &[u8], retail_address: i64) -> i64 {
    let starts = retail_starts(retail);
    let i = starts.partition_point(|a| *a <= retail_address);
    starts.get(i).map_or(0, |next| next - retail_address)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_be_bytes()).collect()
    }

    #[test]
    fn base_followed_through_a_spill() {
        // 0x30b3f0's shape: the base spilled to 88(r1); on one path r28 is overwritten and reloaded; after a call it
        // is reloaded into r27; then the slot is reused
        let mut words = vec![
            0x3D60_8340, // lis r11,-31936
            0x3B8B_0100, // addi r28,r11,256
            0x9381_0058, // stw r28,88(r1)
            0x2F03_0000, // cmpwi cr6,r3,0
            0x419A_000C, // beq cr6,+12 (to the addi r8)
            0x7F8A_4850, // subf r28,r10,r9
            0x8381_0058, // lwz r28,88(r1)
            0x391C_0020, // addi r8,r28,32
            0x4800_1001, // bl
            0x8361_0058, // lwz r27,88(r1)
            0x38FB_FF50, // addi r7,r27,-176
            0x90A1_0058, // stw r5,88(r1)
            0x8341_0058, // lwz r26,88(r1)
            0x38DA_0004, // addi r6,r26,4
            0x4E80_0020, // blr
        ];
        let h = base_holders(&code(&words), words.len(), 1, 28);
        assert!(h[7].holds(28) && h[10].holds(27) && !h[13].holds(26));
        assert_eq!(h[9].slots, vec![88]);
        assert!(h[8].holds(28) && h[9].holds(28) && !h[8].holds(8));
        // holds_base alone loses r28 on the path that overwrote it
        assert!(!holds_base(&code(&words), words.len(), 1, 28)[7]);
        // the address of a slot at or below 88 taken: the slot is not followed
        words[3] = 0x3861_0050; // addi r3,r1,80
        let h = base_holders(&code(&words), words.len(), 1, 28);
        assert!(!h[7].holds(28) && !h[10].holds(27) && h[5].holds(28));
        // a slot in the callee's parameter area does not survive the call
        words[3] = 0x2F03_0000;
        for (i, at) in [(2usize, 0x9381_0050u32), (6, 0x8381_0050), (9, 0x8361_0050)] {
            words[i] = at; // 80(r1)
        }
        let h = base_holders(&code(&words), words.len(), 1, 28);
        assert!(h[7].holds(28) && !h[10].holds(27));
    }

    #[test]
    fn literal_used_on_a_path_that_skips_the_overwrite() {
        // 0x1fb078's shape: the `lis` is the base of a pooled group on the fall-through path (`addi r11,r11,8700`)
        // and loads a constant off the bare `lis` on the taken path, inside the 12-instruction window
        let words = vec![
            0x3D60_8202, // lis r11,-32254
            0x409A_0018, // bne cr6,+24 (to the lfs f0,8700(r11))
            0x396B_21FC, // addi r11,r11,8700
            0xC00B_2068, // lfs f0,8296(r11)
            0x3D60_8203, // lis r11,-32253
            0xC02B_B10C, // lfs f1,-20212(r11)
            0x4800_0010, // b +16 (to the blr)
            0xC00B_21FC, // lfs f0,8700(r11)
            0x3D60_8203, // lis r11,-32253
            0xC02B_B10C, // lfs f1,-20212(r11)
            0x4E80_0020, // blr
        ];
        assert_eq!(literal_uses(&code(&words), words.len(), 0, 11), vec![2, 7]);
        // the bare `lis` is held on the taken path only
        let h = holds_base(&code(&words), words.len(), 0, 11);
        assert!(h[7] && !h[3] && !h[9]);
    }

    #[test]
    fn retail_base_kept_past_a_call() {
        // 0x570fd8's shape: r5 is the pooled base; one path calls before the other two loads
        let mut words = vec![
            0x3D60_8202, // lis r11,-32254
            0x38AB_42D4, // addi r5,r11,17108
            0x2F03_0000, // cmpwi cr6,r3,0
            0x419A_0010, // beq cr6,+16 (to lfs f2)
            0xC1A5_21B0, // lfs f13,8624(r5)
            0x4800_1001, // bl
            0x3880_0031, // li r4,49
            0xC045_0000, // lfs f2,0(r5)
            0xC025_E938, // lfs f1,-5832(r5)
            0x4E80_0020, // blr
            0xC065_0004, // lfs f3,4(r5): reached by no branch
        ];
        let retail = holds_in_retail(&code(&words), words.len(), 1, 5);
        assert!(retail[4] && retail[7] && retail[8] && !retail[10]);
        // the component's analysis ends volatile r5 at the call
        assert!(!holds_base(&code(&words), words.len(), 1, 5)[7]);
        // a call's result register is not the base after it
        words[1] = 0x386B_42D4; // addi r3,r11,17108
        assert!(!holds_in_retail(&code(&words), words.len(), 1, 3)[7]);
        // nor is a register written on one path
        words[1] = 0x38AB_42D4;
        words[6] = 0x38A0_0031; // li r5,49
        assert!(!holds_in_retail(&code(&words), words.len(), 1, 5)[7]);
    }
}
