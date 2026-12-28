//! Explicit, byte-checked views of integer tables in the shared rdata replica.
use std::sync::LazyLock;

/// Prefer the owner's real compiler symbol. Its address stays in the same
/// compiler section as neighboring pooled literals. Native compilation can
/// reorder tables, so also recognize a unique, complete datum by its bytes.
pub(super) fn owner_views(object: &[u8], window: (i64, i64), requested: &[(i64, u32)], retail: &[u8]) -> Result<Vec<(i64, String)>, String> {
    use lift_rs::tools::shell::coff::read_coff;
    let parsed = read_coff(object);
    let sections: Vec<_> = parsed.sections.iter().filter(|(_, s)| s.name == ".rdata$u").collect();
    if sections.len() != 1 { return Ok(Vec::new()); }
    let (&number, section) = sections[0];
    let mut definitions: Vec<_> = parsed.symbols.values().filter(|s| {
        s.section as u16 as usize == number && s.kind == 0
    }).filter_map(|s| super::plain_cpp_data_ident(&s.name).map(|id| (s.value, id))).filter(|(_, id)| {
        id.bytes().enumerate().all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit()))
    }).collect();
    definitions.sort_unstable();
    definitions.dedup();
    let mut result = Vec::new();
    for &(address, size) in requested {
        if address < window.0 || address + i64::from(size) > window.1 { continue; }
        let offset = (address - window.0) as u32;
        let expected = retail.get(address as usize..(address + i64::from(size)) as usize)
            .ok_or("array owner view outside retail image")?;
        let mut matches: Vec<_> = definitions.iter().copied().filter(|&(start, _)| {
            let limit = definitions.iter().filter(|(at, _)| *at > start).map(|(at, _)| *at).min().unwrap_or(section.size);
            let Some(end) = start.checked_add(size).filter(|&end| end <= limit) else { return false; };
            (start == offset || (size > 4 && end == limit))
                && section.data.get(start as usize..end as usize) == Some(expected)
                && !section.relocations.iter().any(|&(at, _, _)| start <= at && at < end)
        }).collect();
        if matches.iter().any(|(start, _)| *start == offset) { matches.retain(|(start, _)| *start == offset); }
        if matches.len() > 1 || (matches.is_empty() && definitions.iter().any(|(start, _)| *start == offset)) {
            return Err(format!("array address view at {:#x} does not match one native owner datum", address + super::BASE));
        }
        if let Some((_, name)) = matches.first() { result.push((address, name.to_string())); }
    }
    Ok(result)
}

pub(super) fn redirect(text: &str, retail: &[u8], rdata: (i64, i64), c: bool) -> Result<(String, Vec<(String, i64, char, u32)>), String> {
    if !text.contains(" alias") { return Ok((text.to_string(), Vec::new())); }
    static ARRAY: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(
        r"(?m)^[ \t]*//[ \t]*@rdata[ \t]+0x([0-9a-fA-F]{8})[ \t]+alias[ \t]*\r?\n[ \t]*static[ \t]+const[ \t]+((?:unsigned[ \t]+)?(?:long|int))[ \t]+([A-Za-z_]\w*)[ \t]*\[[ \t]*(\d+)[ \t]*\][ \t]*=[ \t]*\{([^{}]*)\}[ \t]*;"
    ).unwrap());
    static INTEGER: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(
        r"^(-?)(0[xX][0-9a-fA-F]+|0[0-7]*|[1-9][0-9]*)(?:[uU](?:[lL])?|[lL](?:[uU])?)?$"
    ).unwrap());
    let mut result = String::with_capacity(text.len());
    let mut found = Vec::new();
    let mut cursor = 0;
    let depths = super::depths(text.as_bytes());
    let code = super::in_code(text.as_bytes());
    for captures in ARRAY.captures_iter(text) {
        let whole = captures.get(0).unwrap();
        let declaration = text[whole.start()..whole.end()].find("static").unwrap() + whole.start();
        if !code[declaration] { continue; }
        let ident = &captures[3];
        let invalid = || format!("{ident}: rdata array alias must be a file-scope 32-bit integer table matching retail bytes");
        let address = i64::from_str_radix(&captures[1], 16).map_err(|_| invalid())? - super::BASE;
        let count: usize = captures[4].parse().map_err(|_| invalid())?;
        let size = count.checked_mul(4).filter(|&n| n > 0 && n <= u32::MAX as usize).ok_or_else(invalid)?;
        let end = address.checked_add(size as i64).ok_or_else(invalid)?;
        if depths[declaration] != 0 || address < rdata.0 || end > rdata.1 || address % 4 != 0 {
            return Err(invalid());
        }
        let expected = retail.get(address as usize..end as usize).ok_or_else(invalid)?;
        let mut values = Vec::new();
        let mut tokens: Vec<_> = captures[5].split(',').map(str::trim).collect();
        if tokens.last() == Some(&"") { tokens.pop(); }
        for token in tokens {
            let parts = INTEGER.captures(token).ok_or_else(invalid)?;
            let negative = &parts[1] == "-";
            let digits = &parts[2];
            let value = if let Some(hex) = digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
                u64::from_str_radix(hex, 16)
            } else if digits.starts_with('0') { u64::from_str_radix(digits, 8) }
            else { digits.parse() }.map_err(|_| invalid())?;
            let word = if negative {
                if value > 0x8000_0000 { return Err(invalid()); }
                (0u32).wrapping_sub(value as u32)
            } else {
                u32::try_from(value).map_err(|_| invalid())?
            };
            values.extend(word.to_be_bytes());
            if values.len() > size { return Err(invalid()); }
        }
        values.resize(size, 0);
        if values != expected { return Err(invalid()); }
        let ty = captures[2].split_whitespace().collect::<Vec<_>>().join(" ");
        let accessor = format!("wpl_at_{:08x}", address + super::BASE);
        let declaration = if c { format!("extern const void *{accessor}(void);") }
            else { format!("extern \"C\" const void *{accessor}();") };
        result.push_str(&text[cursor..whole.start()]);
        result.push_str(&format!("{declaration}\n#define {ident} (*(const {ty} (*)[{count}]){accessor}()) /* wpl: address alias */\n"));
        found.push((String::new(), address, 'R', size as u32));
        cursor = whole.end();
    }
    result.push_str(&text[cursor..]);
    Ok((result, found))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_only_exact_native_owner_symbols_with_identical_bytes() {
        use lift_rs::tools::shell::coff::{coff, Part, INITIALIZED, ALIGN_4};
        let retail: Vec<u8> = (0..64).collect();
        let object = coff(&[Part { name: ".rdata$u".into(), data: retail[16..48].to_vec(), uninitialized: 0,
            flags: INITIALIZED | ALIGN_4, comdat: None, relocations: Vec::new(), associative: None }],
            &[("?first@@3PBJB".into(), 0, 0), ("?second@@3PBJB".into(), 0, 16)]);
        assert_eq!(owner_views(&object, (16, 48), &[(16, 16), (32, 8), (20, 4)], &retail).unwrap(),
            vec![(16, "first".into()), (32, "second".into())]);
        assert!(owner_views(&object, (16, 48), &[(16, 20)], &retail).is_err());
        let mut changed = retail;
        changed[16] ^= 1;
        assert!(owner_views(&object, (16, 48), &[(16, 16)], &changed).is_err());
    }

    #[test]
    fn recognizes_a_complete_table_reordered_by_native_compilation() {
        use lift_rs::tools::shell::coff::{coff, Part, INITIALIZED, ALIGN_4};
        let retail: Vec<u8> = (0..64).collect();
        let data = [retail[40..48].to_vec(), retail[16..40].to_vec()].concat();
        let object = coff(&[Part { name: ".rdata$u".into(), data, uninitialized: 0,
            flags: INITIALIZED | ALIGN_4, comdat: None, relocations: Vec::new(), associative: None }],
            &[("small".into(), 0, 0), ("large".into(), 0, 8)]);
        assert_eq!(owner_views(&object, (16, 48), &[(40, 8), (16, 24)], &retail).unwrap(),
            vec![(40, "small".into()), (16, "large".into())]);
    }

    #[test]
    fn retains_array_type_and_checks_big_endian_initializers() {
        let mut retail = vec![0; 32];
        retail[4..16].copy_from_slice(&[1u32, u32::MAX, 0].into_iter().flat_map(u32::to_be_bytes).collect::<Vec<_>>());
        let text = "// @rdata 0x82000004 alias\nstatic const long labels[3] = { 1, -1 };\nuse(labels, sizeof(labels), &labels);\n";
        let (rewritten, found) = redirect(text, &retail, (0, 32), false).unwrap();
        assert!(rewritten.contains("extern \"C\" const void *wpl_at_82000004();"));
        assert!(rewritten.contains("#define labels (*(const long (*)[3])wpl_at_82000004())"));
        assert!(rewritten.contains("use(labels, sizeof(labels), &labels);"));
        assert_eq!(found, vec![(String::new(), 4, 'R', 12)]);
        assert!(redirect(&text.replace("1, -1", "2, -1"), &retail, (0, 32), false).is_err());
        assert!(redirect(text, &retail, (8, 32), false).is_err());
        assert!(redirect(text, &retail, (0, 12), false).is_err());
        assert!(redirect(&format!("void f() {{\n{text}}}"), &retail, (0, 32), false).is_err());
    }

    #[test]
    fn rejects_invalid_extents_values_and_unaligned_addresses() {
        let text = "// @rdata 0x82000000 alias\nstatic const unsigned int labels[1] = { 0x0UL };";
        assert!(redirect(text, &[0; 8], (0, 8), true).unwrap().0.contains("extern const void *wpl_at_82000000(void);"));
        for changed in [text.replace("[1]", "[0]"), text.replace("[1]", "[18446744073709551615]"),
            text.replace("0x0UL", "0x100000000"), text.replace("0x0UL", "-2147483649"),
            text.replace("0x0UL", "0, 0"), text.replace("0x0UL", ",0"), text.replace("0x0UL", "0,,"),
            text.replace("0x0UL", "09"), text.replace("0x0UL", "0ULLL"),
            text.replace("0x0UL", "some_symbol"), text.replace("82000000", "82000001")] {
            assert!(redirect(&changed, &[0; 8], (0, 8), true).is_err(), "{changed}");
        }
        assert_eq!(redirect(&text.replace(" alias", ""), &[0; 8], (0, 8), false).unwrap(), (text.replace(" alias", ""), Vec::new()));
        let octal = text.replace("0x0UL", "010");
        assert!(redirect(&octal, &8u32.to_be_bytes(), (0, 4), false).is_ok());
    }
}
