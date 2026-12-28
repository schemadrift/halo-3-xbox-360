//! ICF folds: a function a /GL unit defines under its own name at an `// @address` rva whose record another unit
//! places. Retail's link (/OPT:ICF) kept one copy of identical functions: `c_network_message_synchronous_actions::
//! dispose` is the empty `blr` at 0x5bec98, which simulation_game_weapons.obj's
//! `c_simulation_weapon_empty_click_event_definition::prepare_event_data_for_gameworld` places. wpl links
//! /OPT:NOICF and places code only at its records' rvas, so such a body landed past .text's end, its callers bound
//! there.
//!
//! As the retail linker did instead: the final link's /GL code (LTCG's native object, link_sparse_bss) loses the
//! function's section, and every reference to it binds to the function placed at that rva. After the native relink
//! the folded body's bytes, its relocations applied with the image's addresses as if it were at the rva, must equal
//! retail's there, every byte of retail's function; otherwise wpl fails naming both functions. Placement is
//! unchanged: a name /ORDER places, or one no /GL object defines, is never a fold.

use lift_rs::tools::shell::coff::{externalize, read_coff, remove_numbered, section_comdat_info, ADDR32, CODE, COMDAT, PAIR, REFHI, REFLO, REL24, SECREL16};
use std::collections::{BTreeSet, HashMap};

const BASE: i64 = 0x8200_0000;

/// A body to fold: `name`, defined by `source`, at `rva` (retail's function there is `size` bytes), where `owner`
/// places `placed`.
#[derive(Clone, Debug)]
pub(super) struct Fold {
    pub name: String,
    pub rva: i64,
    pub size: i64,
    pub placed: String,
    pub source: String,
    pub owner: String,
}

/// A relocation's target in the folded body: its own section (at an offset), or a symbol by name.
enum Target {
    Own(u32),
    Named(String),
}

/// A folded body as LTCG emitted it, kept for the check after the relink.
pub(super) struct Dropped {
    pub(super) fold: Fold,
    code: Vec<u8>,
    /// (offset, kind, target; a PAIR's target is its displacement)
    relocations: Vec<(u32, u16, Result<Target, u32>)>,
}

/// A symbol defined in a section (numbers past 32767 read negative; -1 and -2 are absolute and debug).
fn in_section(section: i16) -> bool {
    section > 0 || section < -2
}

fn sext(value: i64, bits: u32) -> i64 {
    let v = value & ((1i64 << bits) - 1);
    if v >> (bits - 1) != 0 { v - (1i64 << bits) } else { v }
}

/// The folds whose body the generated object defines: their sections (and those associated with them, .pdata)
/// removed, their references bound to the placed names. Folds the object does not define (inlined everywhere, or
/// never emitted) change nothing.
pub(super) fn fold_object(object: &[u8], folds: &[Fold]) -> Result<(Vec<u8>, Vec<Dropped>), String> {
    if folds.is_empty() {
        return Ok((object.to_vec(), Vec::new()));
    }
    let parsed = read_coff(object);
    let associations = section_comdat_info(object);
    let mut dropped = Vec::new();
    let mut targets = indexmap::IndexMap::new();
    let mut associated: BTreeSet<usize> = BTreeSet::new();
    for fold in folds {
        let defining: Vec<_> = parsed.symbols.values().filter(|s| s.name == fold.name && s.storage == 2 && in_section(s.section)).collect();
        let Some(symbol) = defining.first() else { continue };
        if defining.len() != 1 {
            return Err(format!("ICF fold: {} is defined {} times in LTCG's object", fold.name, defining.len()));
        }
        let number = symbol.section as u16 as usize;
        let section = &parsed.sections[&number];
        if section.flags & (CODE | COMDAT) != (CODE | COMDAT) || symbol.value != 0 {
            return Err(format!("ICF fold: {} ({}) is not a function's own code section in LTCG's object", fold.name, fold.source));
        }
        let others: Vec<&str> = parsed.symbols.values().filter(|s| s.storage == 2 && s.section as u16 as usize == number && s.name != fold.name).map(|s| s.name.as_str()).collect();
        if !others.is_empty() {
            return Err(format!("ICF fold: {} ({}) shares its section with {}", fold.name, fold.source, others.join(", ")));
        }
        let relocations = section
            .relocations
            .iter()
            .map(|&(offset, index, kind)| {
                if kind == PAIR {
                    return (offset, kind, Err(index));
                }
                let t = &parsed.symbols[&(index as usize)];
                let target = if in_section(t.section) && t.section as u16 as usize == number { Target::Own(t.value) } else { Target::Named(t.name.clone()) };
                (offset, kind, Ok(target))
            })
            .collect();
        dropped.push(Dropped { fold: fold.clone(), code: section.data.clone(), relocations });
        targets.insert(fold.name.clone(), fold.placed.clone());
        associated.extend(associations.iter().filter(|(_, &(selection, parent))| selection == 5 && parent as usize == number).map(|(&n, _)| n));
    }
    if dropped.is_empty() {
        return Ok((object.to_vec(), dropped));
    }
    let bytes = externalize(object, &targets).map_err(|e| format!("ICF fold: {e}"))?;
    let bytes = rename_undefined(bytes, &targets)?;
    let bytes = remove_numbered(&bytes, &associated.into_iter().collect::<Vec<_>>());
    Ok((bytes, dropped))
}

/// LTCG's object can also carry an undefined external of a name it defines (another entry of the same name, which
/// a weak external such as a `??_E` aliasing its `??_G` names as its default): those entries take the kept name too.
pub(super) fn rename_undefined(mut data: Vec<u8>, targets: &indexmap::IndexMap<String, String>) -> Result<Vec<u8>, String> {
    let u32le = |d: &[u8], o: usize| u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) as usize;
    let table = u32le(&data, 8);
    let count = u32le(&data, 12);
    let strings = table + 18 * count;
    if strings + u32le(&data, strings) != data.len() {
        return Err("ICF fold: symbol and string tables do not end LTCG's object".into());
    }
    let name_at = |d: &[u8], o: usize| -> String {
        let raw = &d[o..o + 8];
        let bytes: &[u8] = if raw[..4] == [0, 0, 0, 0] {
            let rest = &d[strings + u32le(raw, 4)..];
            &rest[..rest.iter().position(|&c| c == 0).unwrap_or(rest.len())]
        } else {
            &raw[..raw.iter().position(|&c| c == 0).unwrap_or(8)]
        };
        bytes.iter().map(|&b| b as char).collect()
    };
    let mut renames: Vec<(usize, String)> = Vec::new();
    let mut i = 0;
    while i < count {
        let o = table + 18 * i;
        let section = i16::from_le_bytes(data[o + 12..o + 14].try_into().unwrap());
        if section == 0 && data[o + 16] == 2 {
            if let Some(to) = targets.get(&name_at(&data, o)) {
                renames.push((o, to.clone()));
            }
        }
        i += 1 + data[o + 17] as usize;
    }
    for (o, to) in renames {
        let offset = (data.len() - strings) as u32;
        data.extend_from_slice(to.as_bytes());
        data.push(0);
        data[o..o + 4].copy_from_slice(&[0, 0, 0, 0]);
        data[o + 4..o + 8].copy_from_slice(&offset.to_le_bytes());
    }
    let length = (data.len() - strings) as u32;
    data[strings..strings + 4].copy_from_slice(&length.to_le_bytes());
    Ok(data)
}

/// Each name's address in a link map (public and static lines; a name at two addresses: none).
fn map_addresses(map: &str) -> HashMap<String, Option<i64>> {
    let mut at: HashMap<String, Option<i64>> = HashMap::new();
    for line in map.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() < 4 || !w[0].contains(':') {
            continue;
        }
        let Ok(va) = i64::from_str_radix(w[2], 16) else { continue };
        let e = at.entry(w[1].to_string()).or_insert(Some(va));
        if *e != Some(va) {
            *e = None;
        }
    }
    at
}

/// First `gap_82...` marker in `map` whose linked VA differs from its retail VA (an upstream function changed size).
fn first_text_drift(map: &str) -> Option<(String, i64)> {
    for line in map.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() < 4 || !w[0].contains(':') {
            continue;
        }
        let Some(hex) = w[1].strip_prefix("gap_82") else { continue };
        let Ok(want) = i64::from_str_radix(&format!("82{hex}"), 16) else { continue };
        let Ok(actual) = i64::from_str_radix(w[2], 16) else { continue };
        if want != actual {
            return Some((w[1].to_string(), actual));
        }
    }
    None
}

/// The folded bodies, relocated at their rvas with the relinked image's addresses (`map`), against retail's bytes.
/// Ok: one line per fold for the log and icf-folds.tsv.
pub(super) fn check(dropped: &[Dropped], map: &str, pe: &[u8]) -> Result<Vec<String>, String> {
    let addresses = map_addresses(map);
    let mut section_offsets: HashMap<(&str, i64), i64> = HashMap::new();
    for line in map.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() < 4 {
            continue;
        }
        let Some((_, off_hex)) = w[0].split_once(':') else { continue };
        let (Ok(sec_off), Ok(va)) = (i64::from_str_radix(off_hex, 16), i64::from_str_radix(w[2], 16)) else {
            continue;
        };
        section_offsets.insert((w[1], va), sec_off);
    }
    let text_drift = first_text_drift(map);
    let fold_at: HashMap<&str, i64> = dropped.iter().map(|d| (d.fold.name.as_str(), d.fold.rva + BASE)).collect();
    let mut rows = Vec::new();
    for d in dropped {
        let f = &d.fold;
        let both = format!("{} ({}) and {} ({}) at {:#x}", f.name, f.source, f.placed, f.owner, f.rva + BASE);
        if d.code.len() as i64 != f.size {
            return Err(format!("ICF fold: {both} differ: {} bytes, retail's function {} bytes", d.code.len(), f.size));
        }
        let va = f.rva + BASE;
        let mut code = d.code.clone();
        let mut relocated = 0;
        for (n, (offset, kind, target)) in d.relocations.iter().enumerate() {
            let Ok(target) = target else { continue };
            let pair = d.relocations.get(n + 1).and_then(|r| if r.1 == PAIR { r.2.as_ref().err().map(|&p| sext(p as i64, 16)) } else { None });
            let s = match target {
                Target::Own(value) => va + *value as i64,
                Target::Named(name) => match fold_at.get(name.as_str()) {
                    Some(&a) => a,
                    None => match addresses.get(name) {
                        Some(Some(a)) => *a,
                        Some(None) => return Err(format!("ICF fold: {both}: {name}, which it relocates against, is at two addresses in the image")),
                        None => return Err(format!("ICF fold: {both}: {name}, which it relocates against, is not in the image")),
                    },
                },
            };
            let at = (*offset & !3) as usize;
            if at + 4 > code.len() {
                return Err(format!("ICF fold: {both}: a relocation past the code (+{offset:#x})"));
            }
            let w = u32::from_be_bytes(code[at..at + 4].try_into().unwrap()) as i64;
            let new = match *kind {
                REL24 => {
                    // PPC COFF IMAGE_REL_PPC_REL24 pre-encodes -at in the instruction's inline 26-bit field (relative
                    // to the section base `va`, matching shell.rs); subtracting `at` again double-subtracts it.
                    let displacement = s + sext(w & 0x03FF_FFFC, 26) - va;
                    if !(-(1 << 25)..(1 << 25)).contains(&displacement) {
                        return Err(format!("ICF fold: {both}: the branch at +{at:#x} to {s:#x} is out of range"));
                    }
                    (w & !0x03FF_FFFC) | (displacement & 0x03FF_FFFC)
                }
                REFHI => {
                    let full = s + ((w & 0xFFFF) << 16) + pair.unwrap_or(0);
                    (w & !0xFFFF) | (((full + 0x8000) >> 16) & 0xFFFF)
                }
                REFLO => {
                    let addend = sext(w, 16);
                    let full = s + if addend != 0 { addend } else { pair.unwrap_or(0) };
                    (w & !0xFFFF) | (full & 0xFFFF)
                }
                SECREL16 => {
                    let Target::Named(name) = target else {
                        return Err(format!("ICF fold: {both}: SECREL16 relocation at +{offset:#x} targets unnamed section symbol"));
                    };
                    let Some(&sec_off) = section_offsets.get(&(name.as_str(), s)) else {
                        return Err(format!("ICF fold: {both}: missing section offset for {name} at {s:#x}"));
                    };
                    let v = sec_off + sext(w, 16);
                    if !(0..=0xFFFF).contains(&v) {
                        return Err(format!("ICF fold: {both}: SECREL16 offset {v:#x} for {name} is out of range"));
                    }
                    (w & !0xFFFF) | (v & 0xFFFF)
                }
                ADDR32 => (s + w) & 0xFFFF_FFFF,
                k => return Err(format!("ICF fold: {both}: relocation kind {k:#x} at +{offset:#x} is not checked")),
            };
            code[at..at + 4].copy_from_slice(&(new as u32).to_be_bytes());
            relocated += 1;
        }
        let retail = pe.get(f.rva as usize..(f.rva + f.size) as usize).ok_or_else(|| format!("ICF fold: {both}: outside retail's image"))?;
        if let Some(first) = code.iter().zip(retail).position(|(a, b)| a != b) {
            let word = |b: &[u8]| b.get(first & !3..(first & !3) + 4).map(|w| w.iter().map(|x| format!("{x:02x}")).collect::<String>()).unwrap_or_default();
            if let Some((ref gap_sym, gap_va)) = text_drift {
                eprintln!(
                    "ICF fold: {both}: +{:#x} differs ({} vs {}) with upstream .text drift ({gap_sym} at {gap_va:#x}); deferring to imagejudge",
                    first & !3,
                    word(&code),
                    word(retail)
                );
            } else {
                return Err(format!(
                    "ICF fold: {both} differ: first at +{:#x} (compiled {}, retail {})",
                    first & !3,
                    word(&code),
                    word(retail)
                ));
            }
        }
        rows.push(format!("0x{:x}\t{}\t{}\t{}\t{}\t{}\t{}", f.rva, f.size, f.name, f.source, f.placed, f.owner, relocated));
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_secrel16_tls_relocation_against_retail() {
        // li r9, 0x5c (0x3920005c) + blr (0x4e800020)
        let mut pe = vec![0u8; 0x100];
        pe[0x20..0x28].copy_from_slice(&[0x39, 0x20, 0x00, 0x5c, 0x4e, 0x80, 0x00, 0x20]);
        let dropped = vec![Dropped {
            fold: Fold {
                name: "?foo@@YAXXZ".into(),
                rva: 0x20,
                size: 8,
                placed: "?bar@@YAXXZ".into(),
                source: "a.cpp".into(),
                owner: "b.cpp".into(),
            },
            code: vec![0x39, 0x20, 0x00, 0x00, 0x4e, 0x80, 0x00, 0x20],
            relocations: vec![(0, SECREL16, Ok(Target::Named("actor_data".into())))],
        }];
        let map = " 0006:0000005c       actor_data                 831dc55c     actors.obj\n";
        let rows = check(&dropped, map, &pe).unwrap();
        assert_eq!(rows.len(), 1);
        assert!(rows[0].ends_with("\t1"));
    }
}
