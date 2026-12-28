//! Public names for compiler-emitted native SEH entries retained with their parent section.

use lift_rs::tools::shell::coff::{read_coff, u32be, u32le, ADDR32, CODE, REMOVE};
use std::collections::BTreeSet;

/// Name only a local code label whose parent-relative offset is also a compiled .pdata entry.
/// The callers supply parents and declared records from the same translation unit. Appending
/// symbols preserves every original symbol index, relocation, section and auxiliary record.
pub(super) fn name_funclets(
    object: &[u8],
    parents: &[(i64, usize, u32)],
    records: &[(i64, String, i64)],
) -> Result<(Vec<u8>, Vec<(i64, String)>), String> {
    let parsed = read_coff(object);
    let symbols = &parsed.symbols;
    let entries: BTreeSet<(usize, u32)> = parsed.sections.values()
        .filter(|s| s.name == ".pdata" && s.flags & REMOVE == 0)
        .flat_map(|s| s.relocations.iter().filter_map(move |&(offset, index, kind)| {
            if kind != ADDR32 || offset % 8 != 0 || offset as usize + 8 > s.data.len() { return None; }
            let symbol = symbols.get(&(index as usize))?;
            if symbol.section <= 0 { return None; }
            let value = symbol.value.checked_add(u32be(&s.data, offset as usize))?;
            Some((symbol.section as usize, value))
        })).collect();
    let mut aliases = Vec::new();
    let mut named = Vec::new();
    for (rva, name, size) in records {
        if *size <= 0 || parsed.symbols.values().any(|s| s.name == *name && s.section != 0) {
            continue;
        }
        let homes: BTreeSet<(usize, u32)> = parents.iter().filter_map(|&(parent, section, value)| {
            let delta = rva.checked_sub(parent).filter(|&d| d > 0)?;
            let offset = u32::try_from(value as i64 + delta).ok()?;
            let sec = parsed.sections.get(&section)?;
            if sec.flags & (CODE | REMOVE) != CODE || !sec.name.starts_with(".text")
                || offset % 4 != 0 || offset as i64 + size > sec.size as i64
                || !entries.contains(&(section, offset)) {
                return None;
            }
            parsed.symbols.values().any(|s| s.section as usize == section && s.value == offset
                && matches!(s.storage, 3 | 6) && s.name.starts_with('$'))
                .then_some((section, offset))
        }).collect();
        if homes.len() > 1 { return Err(format!("ambiguous native SEH entry {name} at {rva:#x}")); }
        if let Some(&(section, offset)) = homes.first() {
            aliases.push((name.clone(), section, offset));
            named.push((*rva, name.clone()));
        }
    }
    if aliases.is_empty() { return Ok((object.to_vec(), named)); }

    let table = u32le(object, 8) as usize;
    let count = u32le(object, 12) as usize;
    let strings_at = table + 18 * count;
    if strings_at + 4 > object.len() || strings_at + u32le(object, strings_at) as usize != object.len() {
        return Err("native SEH symbol and string tables do not end the object".into());
    }
    let mut bytes = object[..strings_at].to_vec();
    let mut strings = object[strings_at..].to_vec();
    for (name, section, offset) in &aliases {
        if name.len() <= 8 {
            let mut field = name.as_bytes().to_vec();
            field.resize(8, 0);
            bytes.extend(field);
        } else {
            bytes.extend_from_slice(&0u32.to_le_bytes());
            bytes.extend_from_slice(&(strings.len() as u32).to_le_bytes());
            strings.extend_from_slice(name.as_bytes());
            strings.push(0);
        }
        bytes.extend_from_slice(&offset.to_le_bytes());
        bytes.extend_from_slice(&(*section as i16).to_le_bytes());
        bytes.extend_from_slice(&0x20u16.to_le_bytes());
        bytes.extend_from_slice(&[2, 0]); // external function, no auxiliary record
    }
    let string_size = strings.len() as u32;
    strings[..4].copy_from_slice(&string_size.to_le_bytes());
    bytes[12..16].copy_from_slice(&((count + aliases.len()) as u32).to_le_bytes());
    bytes.extend(strings);
    Ok((bytes, named))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lift_rs::tools::shell::coff::{coff, Part, ALIGN_4, INITIALIZED};

    const PARENT: i64 = 0x198338;
    const FILTER: i64 = 0x198490;
    const NAME: &str = "FUN_82198490";

    fn fixture(storage: u8) -> Vec<u8> {
        let text = Part { name: ".text".into(), data: vec![0x60; 0x1a8], uninitialized: 0,
            flags: CODE | ALIGN_4, comdat: None, relocations: vec![], associative: None };
        // cl.exe relocates the filter's .pdata entry against main with an addend of 0x158.
        let pdata = Part { name: ".pdata".into(), data: vec![0, 0, 1, 0x58, 0, 0, 0x12, 1],
            uninitialized: 0, flags: INITIALIZED | ALIGN_4, comdat: None,
            relocations: vec![(0, "main".into(), ADDR32)], associative: Some(0) };
        let mut object = coff(&[text, pdata], &[("main".into(), 0, 8), ("$LN6".into(), 0, 0x160)]);
        let parsed = read_coff(&object);
        let table = u32le(&object, 8) as usize;
        for (&index, symbol) in &parsed.symbols {
            if symbol.name == "$LN6" { object[table + 18 * index + 16] = storage; }
        }
        object
    }

    fn name(object: &[u8], rva: i64, symbol: &str, size: i64) -> (Vec<u8>, Vec<(i64, String)>) {
        name_funclets(object, &[(PARENT, 1, 8)], &[(rva, symbol.into(), size)]).unwrap()
    }

    #[test]
    fn names_label_and_static_entries_without_changing_compiled_sections() {
        for storage in [3, 6] {
            let original = fixture(storage);
            let (bytes, named) = name(&original, FILTER, NAME, 72);
            assert_eq!(named, vec![(FILTER, NAME.into())]);
            let (before, after) = (read_coff(&original), read_coff(&bytes));
            let alias = after.symbols.values().find(|s| s.name == NAME).unwrap();
            assert_eq!((alias.section, alias.value, alias.kind, alias.storage), (1, 0x160, 0x20, 2));
            for (number, section) in &before.sections {
                let new = &after.sections[number];
                assert_eq!(section.data, new.data);
                assert_eq!(section.relocations, new.relocations);
                assert_eq!(section.flags, new.flags);
            }
            for (index, symbol) in &before.symbols {
                let new = &after.symbols[index];
                assert_eq!((&symbol.name, symbol.value, symbol.section, symbol.storage),
                    (&new.name, new.value, new.section, new.storage));
            }
            let table = u32le(&original, 8) as usize;
            assert_eq!(&original[20..table], &bytes[20..table]);
        }
    }

    #[test]
    fn accepts_short_target_names_and_is_idempotent() {
        for symbol in ["filter", NAME] {
            let (bytes, _) = name(&fixture(6), FILTER, symbol, 72);
            let (again, named) = name(&bytes, FILTER, symbol, 72);
            assert!(named.is_empty());
            assert_eq!(bytes, again);
        }
    }

    #[test]
    fn rejects_missing_label_and_out_of_section_records() {
        let object = fixture(6);
        for (rva, size) in [(FILTER + 4, 68), (FILTER, 76), (PARENT, 72), (PARENT - 4, 72)] {
            let (bytes, named) = name(&object, rva, NAME, size);
            assert!(named.is_empty());
            assert_eq!(bytes, object);
        }
    }

    #[test]
    fn requires_a_compiled_pdata_entry() {
        let mut object = fixture(6);
        let pdata_header = 20 + 40;
        object[pdata_header + 32..pdata_header + 34].copy_from_slice(&0u16.to_le_bytes());
        assert!(name(&object, FILTER, NAME, 72).1.is_empty());
    }

    #[test]
    fn rejects_external_labels_and_removed_code() {
        assert!(name(&fixture(2), FILTER, NAME, 72).1.is_empty());
        let mut object = fixture(6);
        object[56..60].copy_from_slice(&(CODE | ALIGN_4 | REMOVE).to_le_bytes());
        assert!(name(&object, FILTER, NAME, 72).1.is_empty());
    }

    #[test]
    fn requires_a_parent_from_this_unit() {
        let object = fixture(6);
        let records = [(FILTER, NAME.into(), 72)];
        for parents in [vec![], vec![(PARENT, 2, 8)], vec![(PARENT, 1, 12)]] {
            let (bytes, named) = name_funclets(&object, &parents, &records).unwrap();
            assert!(named.is_empty());
            assert_eq!(bytes, object);
        }
    }
}
