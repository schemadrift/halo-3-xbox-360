//! Retail's address-taken data, reproduced in a component.
//!
//! The code generator of an /LTCG build sees the whole program and knows which globals (and thread-local slots)
//! have their address taken somewhere. One whose address nothing takes cannot change behind a pointer store or a
//! call that does not name it, so its loads are hoisted over stores and its value kept in a register across calls;
//! one whose address is taken is reloaded after any store through a pointer or call that may write memory. A
//! component holds a handful of translation units, so to its code generator nearly every global looks untaken:
//! where retail reloads, the component keeps the value (objects 0xe3c98: the object_header_data slot reloaded after
//! memory_pool_block_free, the dispose-list head loaded after a byte store through a pointer).
//!
//! `alias_source` writes one translation unit that takes the address of chosen data the component names (stored
//! through a parameter of an exported function, so the address escapes). Which data: `escaped` reads retail's
//! code for data whose address it materializes and lets escape (passed to a call, stored, copied, compared);
//! `// @ltcg-alias NAME ...` in any source of the component adds names, `// @ltcg-noalias NAME ...` removes them,
//! `// @ltcg-alias all` takes every datum the component names, `// @ltcg-alias none` none.
//!
//! Retail-escaped data that is read-only, or that escapes only by a spill into the frame, is left out. The build
//! (Ltcg::build_best) links the component with the alias unit and, when that is not exact, again without it, and
//! keeps the better: a few recorded sources match only without it (0x2c70e8, 0xaa188), though retail passes their
//! TLS slots to 0x1ec830 just like the slot 0xe3c98 needs.
//!
//! Globals and thread-local slots only: a stack local whose address goes only to callees inside the component is
//! left to LTCG's own escape analysis (it loads it once, with no reload after the calls), as retail's was when the
//! component holds the callees retail had; the unit does not and should not touch locals.
//!
//! LTCG_ALIAS=0 (or off) turns it off; LTCG_ALIAS=all takes every datum (and never falls back); LTCG_ALIAS=retail
//! (the default) the retail-escaped ones; LTCG_ALIAS=directives only the names the sources list. LTCG_ADDALIAS and
//! LTCG_NOALIAS (comma-separated names) are the directives from the environment, for experiments. `ltcg escapes
//! NAME ...` prints where retail lets a datum's address escape.

use super::compare::written_register;
use super::project::RETAIL_BASE;
use super::py::{self, sext, w};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mode {
    Off,
    /// only names the sources' directives list
    Directives,
    /// retail-escaped data (and directives)
    Retail,
    /// every datum the component names
    All,
}

/// The mode from LTCG_ALIAS.
pub fn mode() -> Mode {
    match std::env::var("LTCG_ALIAS").as_deref() {
        Ok("0") | Ok("off") | Ok("no") => Mode::Off,
        Ok("directives") | Ok("dir") => Mode::Directives,
        Ok("all") => Mode::All,
        Ok("retail") | Ok("1") => Mode::Retail,
        _ => DEFAULT,
    }
}

/// The mode without LTCG_ALIAS.
pub const DEFAULT: Mode = Mode::Retail;

/// The sources' alias directives: (added names, removed names, `all`, `none`).
#[derive(Default, Debug)]
pub struct Directives {
    pub add: BTreeSet<String>,
    pub remove: BTreeSet<String>,
    pub all: bool,
    pub none: bool,
}

pub fn directives(texts: &[String]) -> Directives {
    static RE: OnceLock<regex::Regex> = OnceLock::new();
    let re = RE.get_or_init(|| regex::Regex::new(r"(?m)^\s*//\s*@ltcg-(alias|noalias)\s+([^\n]+)$").unwrap());
    let mut d = Directives::default();
    // LTCG_NOALIAS=NAME,NAME and LTCG_ADDALIAS=NAME,NAME: the same as the directives, for experiments
    for (var, add) in [("LTCG_NOALIAS", false), ("LTCG_ADDALIAS", true)] {
        if let Ok(v) = std::env::var(var) {
            for n in v.split(|c: char| c == ',' || c.is_whitespace()).filter(|n| !n.is_empty()) {
                if add { d.add.insert(n.to_string()); } else { d.remove.insert(n.to_string()); }
            }
        }
    }
    for text in texts {
        for m in re.captures_iter(text) {
            for name in m[2].split_whitespace() {
                match (&m[1], name) {
                    ("alias", "all") => d.all = true,
                    ("alias", "none") => d.none = true,
                    ("alias", n) => {
                        d.add.insert(n.to_string());
                    }
                    (_, n) => {
                        d.remove.insert(n.to_string());
                    }
                }
            }
        }
    }
    d
}

/// A datum's register-tracked value in the scan of retail's code.
#[derive(Clone, Copy, PartialEq, Debug)]
enum V {
    None,
    /// lis: the high half
    High(i64),
    /// an address in the image (lis + addi)
    Address(i64),
    /// the thread's TLS block (lwz rX,0(r13))
    TlsBase,
    /// an address in the TLS block: its offset
    Tls(i64),
    /// li: a small constant (TLS offsets are added from one)
    Constant(i64),
}

impl V {
    fn is_address(self) -> bool {
        matches!(self, V::Address(_) | V::Tls(_))
    }
}

/// Retail addresses (absolute, and TLS block offsets) of data whose address escapes in retail's code, with the
/// places it escapes (instruction rva, how).
pub struct Escapes {
    pub absolute: HashSet<i64>,
    pub tls: HashSet<i64>,
    /// {(thread-local, address or TLS offset): [(instruction rva, kind)]}
    pub sites: HashMap<(bool, i64), Vec<(i64, &'static str)>>,
}

fn data_section(sections: &[crate::pe::Section], address: i64) -> bool {
    let rva = address - RETAIL_BASE;
    sections.iter().any(|s| s.flags & 0x20 == 0 && s.va <= rva && rva < s.va + s.vsize && s.name != ".tls")
}

/// Data whose address retail's code lets escape: an address formed (lis/addi, or the TLS block plus an offset)
/// and then passed to a call in an argument register without being used as a base first, stored as a value,
/// copied (`mr`, a loop's pointer variable starting at the datum), or compared.
pub fn escaped(image: &[u8], extents: &HashMap<i64, i64>) -> &'static Escapes {
    static CACHE: OnceLock<Escapes> = OnceLock::new();
    CACHE.get_or_init(|| scan(image, extents))
}

fn scan(image: &[u8], extents: &HashMap<i64, i64>) -> Escapes {
    let sections = crate::pe::pe_sections(image);
    let mut out = Escapes { absolute: HashSet::new(), tls: HashSet::new(), sites: HashMap::new() };
    let mut starts: Vec<(i64, i64)> = extents.iter().map(|(a, b)| (*a, *b)).collect();
    starts.sort();
    for (rva, size) in starts {
        if size <= 0 || size % 4 != 0 || rva + size > image.len() as i64 {
            continue;
        }
        let code = py::slice(image, rva, rva + size);
        let mut value = [V::None; 32];
        let mut based = [false; 32];
        let escape = |v: V, out: &mut Escapes, site: i64, kind: &'static str| match v {
            V::Address(a) if data_section(&sections, a) => {
                out.absolute.insert(a);
                out.sites.entry((false, a)).or_default().push((site, kind));
            }
            V::Tls(o) => {
                out.tls.insert(o);
                out.sites.entry((true, o)).or_default().push((site, kind));
            }
            _ => {}
        };
        let set = |value: &mut [V; 32], based: &mut [bool; 32], r: usize, v: V| {
            value[r] = v;
            based[r] = false;
        };
        for i in 0..code.len() / 4 {
            let site = rva + 4 * i as i64;
            let word = w(code, 4 * i);
            let op = word >> 26;
            let (rd, ra, rb) = (((word >> 21) & 31) as usize, ((word >> 16) & 31) as usize, ((word >> 11) & 31) as usize);
            let imm = sext((word & 0xFFFF) as i64, 16);
            match op {
                // lis / addis
                15 => {
                    let v = if ra == 0 { V::High(imm << 16) } else { V::None };
                    set(&mut value, &mut based, rd, v);
                }
                // li / addi
                14 => {
                    let v = if ra == 0 {
                        V::Constant(imm)
                    } else {
                        match value[ra] {
                            V::High(h) => V::Address((h + imm) & 0xFFFF_FFFF),
                            V::Address(a) => V::Address((a + imm) & 0xFFFF_FFFF),
                            V::TlsBase => V::Tls(imm),
                            V::Tls(o) => V::Tls(o + imm),
                            _ => V::None,
                        }
                    };
                    if ra != 0 && value[ra].is_address() {
                        based[ra] = true;
                    }
                    set(&mut value, &mut based, rd, v);
                }
                // D-form loads (the base is rA)
                32 | 33 | 34 | 35 | 40 | 41 | 42 | 43 | 48 | 49 | 50 | 51 | 58 => {
                    if ra != 0 {
                        based[ra] = true;
                    }
                    let v = if op == 32 && ra == 13 && imm == 0 { V::TlsBase } else { V::None };
                    if matches!(op, 33 | 35 | 41 | 43 | 49 | 51) {
                        set(&mut value, &mut based, ra, V::None);
                    }
                    if !matches!(op, 48 | 49 | 50 | 51) {
                        set(&mut value, &mut based, rd, v);
                    }
                }
                // D-form stores: the stored register (a GPR for stw/stb/sth/std) escapes when it holds an address
                36 | 37 | 38 | 39 | 44 | 45 | 52 | 53 | 54 | 55 | 62 => {
                    // (not a spill: a store into the frame keeps the address for later, it does not publish it)
                    if matches!(op, 36 | 37 | 38 | 39 | 44 | 45 | 62) && value[rd].is_address() && ra != 1 {
                        escape(value[rd], &mut out, site, "store");
                    }
                    if ra != 0 {
                        based[ra] = true;
                    }
                    if matches!(op, 37 | 39 | 45 | 53 | 55) {
                        set(&mut value, &mut based, ra, V::None);
                    }
                }
                31 => {
                    let xo = (word >> 1) & 0x3FF;
                    match xo {
                        // or rA,rS,rB (mr when rS == rB)
                        444 => {
                            if rd == rb && value[rd].is_address() {
                                escape(value[rd], &mut out, site, "copy");
                            }
                            set(&mut value, &mut based, ra, V::None);
                        }
                        // add
                        266 => {
                            let v = match (value[ra], value[rb]) {
                                (V::TlsBase, V::Constant(c)) | (V::Constant(c), V::TlsBase) => V::Tls(c),
                                (V::Address(a), V::Constant(c)) | (V::Constant(c), V::Address(a)) => V::Address(a + c),
                                _ => V::None,
                            };
                            for r in [ra, rb] {
                                if value[r].is_address() {
                                    based[r] = true;
                                }
                            }
                            set(&mut value, &mut based, rd, v);
                        }
                        // cmp, cmpl
                        0 | 32 => {
                            for r in [ra, rb] {
                                if value[r].is_address() {
                                    escape(value[r], &mut out, site, "compare");
                                }
                            }
                        }
                        // X-form stores: the stored register
                        151 | 183 | 215 | 247 | 407 | 439 | 149 | 181 => {
                            if value[rd].is_address() {
                                escape(value[rd], &mut out, site, "store");
                            }
                            for r in [ra, rb] {
                                if r != 0 && value[r].is_address() {
                                    based[r] = true;
                                }
                            }
                        }
                        _ => {
                            // X-form loads and everything else: indexing through an address is a base use
                            for r in [ra, rb] {
                                if r != 0 && value[r].is_address() {
                                    based[r] = true;
                                }
                            }
                            if let Some(r) = written_register(word) {
                                set(&mut value, &mut based, r as usize, V::None);
                            }
                        }
                    }
                }
                // b / bl
                18 => {
                    if word & 1 != 0 {
                        for r in 3..=10 {
                            if value[r].is_address() && !based[r] {
                                escape(value[r], &mut out, site, "call");
                            }
                        }
                        for r in [0usize, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] {
                            set(&mut value, &mut based, r, V::None);
                        }
                    } else {
                        value = [V::None; 32];
                        based = [false; 32];
                    }
                }
                // bclr / bcctr (and their linking forms)
                19 => {
                    let xo = (word >> 1) & 0x3FF;
                    if (xo == 16 || xo == 528) && word & 1 != 0 {
                        for r in 3..=10 {
                            if value[r].is_address() && !based[r] {
                                escape(value[r], &mut out, site, "call");
                            }
                        }
                        for r in [0usize, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] {
                            set(&mut value, &mut based, r, V::None);
                        }
                    } else if (xo == 16 || xo == 528) && (word >> 21) & 0x14 == 0x14 {
                        value = [V::None; 32];
                        based = [false; 32];
                    }
                }
                _ => {
                    if let Some(r) = written_register(word) {
                        set(&mut value, &mut based, r as usize, V::None);
                    }
                }
            }
            // r13 holds the thread's pointer throughout
            value[13] = V::None;
        }
    }
    out
}

/// Whether ``name`` can be named from a C translation unit (not a decorated C++ name).
pub fn plain(name: &str) -> bool {
    static RE: OnceLock<regex::Regex> = OnceLock::new();
    RE.get_or_init(|| regex::Regex::new(r"^[A-Za-z_][A-Za-z0-9_]*$").unwrap()).is_match(name)
}

/// (file name, text) of the translation unit that takes the address of ``names`` ((name, thread-local) pairs),
/// or None when there are none.
pub fn alias_source(names: &[(String, bool)]) -> Option<(String, String)> {
    if names.is_empty() {
        return None;
    }
    let mut text = String::from("// @flags /TC /O2\n/* data the whole program takes the address of (ltcg alias) */\n");
    for (name, thread) in names {
        text.push_str(&format!("extern {}char {};\n", if *thread { "__declspec(thread) " } else { "" }, name));
    }
    text.push_str("__declspec(dllexport) void bfb_alias_keep(void **table)\n{\n");
    for (k, (name, _)) in names.iter().enumerate() {
        text.push_str(&format!("    table[{}] = &{};\n", k, name));
    }
    text.push_str("}\n");
    Some(("bfb_alias.c".to_string(), text))
}

/// The alias unit for a real link (wpl's image build): the addresses as data, the table `bfb_alias_keep`, which is no
/// code and so has no .pdata entry of its own (the function's was the image's one foreign entry); a thread-local
/// datum's address is no constant, so those stay in functions, `bfb_alias_keep_tls_<k>`, four addresses each: up to
/// seven such stores the compiler needs no stack frame, so no .pdata entry (docs/attempts/tls-toy/). With the names
/// the link keeps (/INCLUDE).
pub fn alias_table_source(names: &[(String, bool)]) -> Option<(String, String, Vec<String>)> {
    if names.is_empty() {
        return None;
    }
    let mut text = String::from("// @flags /TC /O2\n/* data the whole program takes the address of (ltcg alias) */\n");
    for (name, thread) in names {
        text.push_str(&format!("extern {}char {};\n", if *thread { "__declspec(thread) " } else { "" }, name));
    }
    let plain: Vec<&String> = names.iter().filter(|(_, t)| !t).map(|(n, _)| n).collect();
    let thread: Vec<&String> = names.iter().filter(|(_, t)| *t).map(|(n, _)| n).collect();
    text.push_str("void *bfb_alias_keep[] = {\n");
    for name in &plain {
        text.push_str(&format!("    &{name},\n"));
    }
    if plain.is_empty() {
        text.push_str("    0,\n");
    }
    text.push_str("};\n");
    let mut keep = vec!["bfb_alias_keep".to_string()];
    for (k, chunk) in thread.chunks(4).enumerate() {
        let name = format!("bfb_alias_keep_tls_{k}");
        text.push_str(&format!("void {name}(void **table)\n{{\n"));
        for (j, datum) in chunk.iter().enumerate() {
            text.push_str(&format!("    table[{j}] = &{datum};\n"));
        }
        text.push_str("}\n");
        keep.push(name);
    }
    Some(("bfb_alias.c".to_string(), text, keep))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn directives_and_unit() {
        let d = directives(&["// @ltcg-alias DAT_827fc360 all\n// @ltcg-noalias DAT_831df8c8\nint x;\n".to_string()]);
        assert!(d.all && !d.none && d.add.contains("DAT_827fc360") && d.remove.contains("DAT_831df8c8"));
        let (name, text) = alias_source(&[("DAT_827fc360".into(), false), ("DAT_831df6a8".into(), true)]).unwrap();
        assert_eq!(name, "bfb_alias.c");
        assert!(text.contains("extern __declspec(thread) char DAT_831df6a8;") && text.contains("table[1] = &DAT_831df6a8;"));
        assert!(alias_source(&[]).is_none());
        assert!(plain("DAT_827fc360") && !plain("?x@@3HA"));
    }
}
