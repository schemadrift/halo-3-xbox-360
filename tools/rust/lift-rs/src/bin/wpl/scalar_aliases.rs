//! Distinct read identities over an existing scalar pool slot.
//!
//! `// @rdata 0xADDR distinct` keeps a named float as a memory read rather
//! than a literal. Each declaration gets its own internal CIL symbol, at the
//! same address as the replica's original datum. The original datum remains
//! the literal home. This matters when retail used two different statics
//! which eventually occupied one pool slot: their addresses can share a base
//! without Phase 63 combining their value loads.
//!
//! XDK CIL stores a variable's extent separately from its access type. A
//! zero-extent initialized marker, with an empty initializer record, occupies
//! the current data cursor without allocating bytes. We retain its float
//! type and storage flags and remove only its extent and initializer payload.
//! An uninitialized marker goes to the beginning of its section instead;
//! an initialized marker with a payload still allocates the payload's bytes.
use std::sync::LazyLock;
use lift_rs::tools::shell::BASE;

#[derive(Clone, Debug)]
pub(super) struct Alias {
    pub address: i64,
    pub marker: String,
    pub accessor: String,
    pub bits: u32,
}

pub(super) fn redirect(path: &str, source: &str, pe: &[u8], replica: bool) -> Result<(String, Vec<Alias>), String> {
    static DIRECTIVE: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(
        r"(?m)^[ \t]*//[ \t]*@rdata[ \t]+0x[0-9a-fA-F]{8}[ \t]+distinct[ \t]*\r?$"
    ).unwrap());
    static DECL: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(
        r"(?m)^[ \t]*//[ \t]*@rdata[ \t]+0x([0-9a-fA-F]{8})[ \t]+distinct[ \t]*\r?\n[ \t]*static[ \t]+const[ \t]+(?:float|real)[ \t]+(\w+)[ \t]*=[ \t]*([-+]?[0-9.]+(?:[eE][-+]?[0-9]+)?)[fF]?[ \t]*;[^\n]*"
    ).unwrap());
    if !source.contains("distinct") { return Ok((source.to_string(), Vec::new())); }
    let expected = DIRECTIVE.find_iter(source).count();
    if expected == 0 { return Ok((source.to_string(), Vec::new())); }
    let rdata = lift_rs::pe::pe_sections(pe).into_iter().find(|s| s.name == ".rdata");
    let key = lift_rs::tools::shell::sha256::sha256_hex(path.as_bytes());
    let mut result = String::new();
    let mut aliases = Vec::new();
    let mut cursor = 0;
    for capture in DECL.captures_iter(source) {
        if !replica { return Err("distinct scalar aliases require the rdata replica".into()); }
        let address = i64::from_str_radix(&capture[1], 16).map_err(|e| e.to_string())? - BASE;
        let value: f32 = capture[3].parse().map_err(|_| "invalid distinct scalar initializer")?;
        let bits = value.to_bits();
        let valid = rdata.as_ref().is_some_and(|s| address >= s.va && address % 4 == 0
            && address.checked_add(4).is_some_and(|end| end <= s.va + s.rsize.min(s.vsize) && end <= pe.len() as i64));
        if !valid || !value.is_finite() || pe[address as usize..address as usize + 4] != bits.to_be_bytes() {
            return Err(format!("distinct scalar {} does not match retail's aligned rdata float at {:#x}", &capture[2], address + BASE));
        }
        let ident = &capture[2];
        let alias = Alias {
            address,
            marker: format!("__wpl_scalar_{}_{ident}", &key[..12]),
            accessor: format!("wpl_sv_{}_{ident}", &key[..12]),
            bits,
        };
        if aliases.iter().any(|a: &Alias| a.marker == alias.marker) {
            return Err(format!("duplicate distinct scalar {ident}"));
        }
        let whole = capture.get(0).unwrap();
        result.push_str(&source[cursor..whole.start()]);
        result.push_str(&format!("// @rdata 0x{} distinct\nextern \"C\" const void *{}();\n#define {ident} (*(const float *){}()) /* wpl: distinct scalar view */", &capture[1], alias.accessor, alias.accessor));
        cursor = whole.end();
        aliases.push(alias);
    }
    if aliases.len() != expected { return Err("a distinct scalar directive must precede a static const float or real initialized by a literal".into()); }
    result.push_str(&source[cursor..]);
    Ok((result, aliases))
}

pub(super) fn emit(alias: &Alias, segment: &str, source: &mut String, accessors: &mut Vec<String>) {
    source.push_str(&format!("__declspec(allocate(\"{segment}\")) static float {} = {:e}f;\n", alias.marker, f32::from_bits(alias.bits) as f64));
    accessors.push(format!("extern \"C\" const void *{}() {{ return &{}; }}\n", alias.accessor, alias.marker));
}

fn read16(bytes: &[u8], at: usize) -> Result<usize, String> {
    Ok(u16::from_le_bytes(bytes.get(at..at + 2).ok_or("truncated CIL u16")?.try_into().unwrap()) as usize)
}
fn read32(bytes: &[u8], at: usize) -> Result<usize, String> {
    Ok(u32::from_le_bytes(bytes.get(at..at + 4).ok_or("truncated CIL u32")?.try_into().unwrap()) as usize)
}
fn write32(bytes: &mut [u8], at: usize, value: usize) -> Result<(), String> {
    let value = u32::try_from(value).map_err(|_| "CIL offset overflow")?;
    bytes.get_mut(at..at + 4).ok_or("truncated CIL field")?.copy_from_slice(&value.to_le_bytes());
    Ok(())
}

/// Patch only the anonymous COFF wrapper's .cil$gl and .cil$in data. All
/// section pointers and the section-symbol length follow the shortened stream.
pub(super) fn markers(object: &[u8], aliases: &[&Alias]) -> Result<Vec<u8>, String> {
    if aliases.is_empty() { return Ok(object.to_vec()); }
    if object.get(..6) != Some(&[0, 0, 255, 255, 1, 0]) { return Err("scalar markers require XDK /GL CIL".into()); }
    let body = 32;
    let count = read16(object, body + 2)?;
    let table = body + 20 + read16(object, body + 16)?;
    let symtab = body + read32(object, body + 8)?;
    let symbol_count = read32(object, body + 12)?;
    if symtab.checked_add(18 * symbol_count).is_none_or(|end| end > object.len()) { return Err("invalid CIL symbol table".into()); }
    let section = |name: &[u8; 8]| -> Result<(usize, usize, usize), String> {
        for i in 0..count {
            let header = table + 40 * i;
            if object.get(header..header + 8) == Some(name.as_slice()) {
                let start = body + read32(object, header + 20)?;
                let end = start + read32(object, header + 16)?;
                if end > object.len() { return Err("invalid CIL section extent".into()); }
                return Ok((i + 1, start, end));
            }
        }
        Err("missing CIL data section".into())
    };
    let (_, gl_start, gl_end) = section(b".cil$gl\0")?;
    let (init_section, init_start, init_end) = section(b".cil$in\0")?;
    let mut result = object.to_vec();
    let mut removals = Vec::new();
    for alias in aliases {
        let needle = format!("{}\0", alias.marker);
        let mut occurrences = object[gl_start..gl_end].windows(needle.len()).enumerate().filter(|(_, w)| *w == needle.as_bytes());
        let at = gl_start + occurrences.next().ok_or_else(|| format!("missing CIL scalar {}", alias.marker))?.0;
        if occurrences.next().is_some() || at < gl_start + 3 { return Err("ambiguous CIL scalar marker".into()); }
        let tail = at + needle.len();
        if object.get(tail..tail + 7) != Some(&[0x86, 5, 0, 2, 4, 4, 0x80]) {
            return Err(format!("unexpected CIL scalar storage/type for {}", alias.marker));
        }
        result[tail + 5] = 0;
        let key = [7, 0, object[at - 3], object[at - 2], 0];
        let mut inits = object[init_start..init_end].windows(5).enumerate().filter(|(_, w)| *w == key);
        let init = init_start + inits.next().ok_or("missing scalar initializer")?.0;
        if inits.next().is_some() { return Err("ambiguous scalar initializer".into()); }
        let mut payload = vec![1, 5, 4];
        payload.extend(alias.bits.to_le_bytes());
        if object.get(init + 5..init + 12) != Some(payload.as_slice()) { return Err("unexpected scalar initializer payload".into()); }
        removals.push((init + 5, 7));
    }
    removals.sort_unstable();
    if removals.windows(2).any(|w| w[0].0 + w[0].1 > w[1].0) { return Err("overlapping scalar initializer records".into()); }
    let shrink: usize = removals.iter().map(|(_, n)| n).sum();
    let shift = |pos| removals.iter().filter(|(at, _)| *at < pos).map(|(_, n)| n).sum::<usize>();
    for i in 0..count {
        let header = table + 40 * i;
        if i + 1 == init_section {
            write32(&mut result, header + 16, read32(object, header + 16)?.checked_sub(shrink).ok_or("CIL initializer size underflow")?)?;
        }
        for field in [20, 24, 28] {
            let old = read32(object, header + field)?;
            write32(&mut result, header + field, old.checked_sub(shift(body + old)).ok_or("CIL pointer underflow")?)?;
        }
    }
    let mut i = 0;
    while i < symbol_count {
        let symbol = symtab + 18 * i;
        let aux = object[symbol + 17] as usize;
        if i + aux >= symbol_count { return Err("invalid CIL auxiliary symbols".into()); }
        if aux > 0 && object[symbol + 16] == 3 && read16(object, symbol + 12)? == init_section {
            write32(&mut result, symbol + 18, read32(object, symbol + 18)?.checked_sub(shrink).ok_or("CIL auxiliary size underflow")?)?;
        }
        i += 1 + aux;
    }
    write32(&mut result, body + 8, (symtab - body).checked_sub(shrink).ok_or("CIL symbol pointer underflow")?)?;
    write32(&mut result, 28, read32(object, 28)?.checked_sub(shrink).ok_or("CIL wrapper size underflow")?)?;
    for (at, n) in removals.into_iter().rev() { result.drain(at..at + n); }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn retail() -> Vec<u8> {
        let mut bytes = vec![0; 0x500];
        write32(&mut bytes, 0x3c, 0x80).unwrap();
        bytes[0x86..0x88].copy_from_slice(&1u16.to_le_bytes());
        let section = 0x98;
        bytes[section..section + 8].copy_from_slice(b".rdata\0\0");
        for offset in [8, 12, 16, 20] { write32(&mut bytes, section + offset, if offset == 8 || offset == 16 { 0x100 } else { 0x400 }).unwrap(); }
        bytes[0x400..0x404].copy_from_slice(&0.2f32.to_bits().to_be_bytes());
        bytes
    }

    #[test]
    fn separates_equal_named_reads_and_validates_retail_bytes() {
        let source = "// @rdata 0x82000400 distinct\nstatic const float first = 0.2f;\n// @rdata 0x82000400 distinct\nstatic const real second = 0.2f;\nfloat f() { return first + second; }\n";
        let pe = retail();
        let (rewritten, aliases) = redirect("tu/lib/test.cpp", source, &pe, true).unwrap();
        assert_eq!(aliases.len(), 2);
        assert_eq!(aliases[0].address, aliases[1].address);
        assert_ne!(aliases[0].marker, aliases[1].marker);
        assert_ne!(aliases[0].accessor, aliases[1].accessor);
        assert!(rewritten.contains("float f() { return first + second; }"));
        assert!(!rewritten.contains("static const float first"));
        assert!(redirect("test.cpp", source, &pe, false).is_err());
        assert!(redirect("test.cpp", &source.replace("0.2f", "0.3f"), &pe, true).is_err());
        assert!(redirect("test.cpp", &source.replace("82000400", "82000401"), &pe, true).is_err());
        assert!(redirect("test.cpp", &source.replace("static const float", "static float"), &pe, true).is_err());
        let ordinary = "static const float first = 0.2f;\n";
        assert_eq!(redirect("test.cpp", ordinary, &[], true).unwrap().0, ordinary);
    }

    // The /GL wrapper contains ordinary COFF headers at +32. These symbol
    // and initializer records are the XDK float records from a two-marker
    // compiler probe, with a third initializer and code stream as guards.
    fn fixture() -> (Vec<u8>, Vec<Alias>) {
        let aliases: Vec<_> = ["marker_a", "marker_b"].into_iter().map(|name| Alias {
            address: 0x400, marker: name.into(), accessor: format!("get_{name}"), bits: 0.2f32.to_bits(),
        }).collect();
        let mut gl = Vec::new();
        let mut init = Vec::new();
        for (i, alias) in aliases.iter().enumerate() {
            gl.extend([1, 0, i as u8 + 1, 0, 0x24]);
            gl.extend(alias.marker.as_bytes()); gl.push(0);
            gl.extend([0x86, 5, 0, 2, 4, 4, 0x80, 0x23, 9, 0, 0, 0]);
            init.extend([7, 0, i as u8 + 1, 0, 0, 1, 5, 4]);
            init.extend(alias.bits.to_le_bytes());
        }
        init.extend([7, 0, 3, 0, 0, 1, 5, 4, 1, 2, 3, 4]);
        let sections = [(b".cil$gl\0", gl), (b".cil$in\0", init), (b".cil$ex\0", vec![0xde, 0xad, 0xbe, 0xef])];
        let mut object = vec![0; 32 + 20 + 40 * 3];
        object[..6].copy_from_slice(&[0, 0, 255, 255, 1, 0]);
        object[32..36].copy_from_slice(&[0x13, 0x0c, 3, 0]);
        for (i, (name, data)) in sections.iter().enumerate() {
            let header = 52 + i * 40;
            object[header..header + 8].copy_from_slice(name.as_slice());
            let start = object.len() - 32;
            write32(&mut object, header + 16, data.len()).unwrap();
            write32(&mut object, header + 20, start).unwrap();
            object.extend(data);
        }
        let symtab = object.len() - 32;
        write32(&mut object, 40, symtab).unwrap();
        write32(&mut object, 44, 6).unwrap();
        for (i, (name, data)) in sections.iter().enumerate() {
            object.extend(name.as_slice()); object.extend([0; 4]);
            object.extend((i as u16 + 1).to_le_bytes()); object.extend([0, 0, 3, 1]);
            object.extend((data.len() as u32).to_le_bytes()); object.extend([0; 14]);
        }
        object.extend(4u32.to_le_bytes());
        let size = object.len() - 32;
        write32(&mut object, 28, size).unwrap();
        (object, aliases)
    }

    #[test]
    fn makes_colocated_markers_without_moving_unrelated_cil_data() {
        let (object, aliases) = fixture();
        let original = object.clone();
        let result = markers(&object, &aliases.iter().collect::<Vec<_>>()).unwrap();
        assert_eq!(object, original);
        assert_eq!(result.len() + 14, object.len());
        assert_eq!(read32(&result, 28).unwrap() + 32, result.len());
        assert_eq!(read32(&result, 40).unwrap() + 14, read32(&object, 40).unwrap());
        let init_start = 32 + read32(&result, 52 + 40 + 20).unwrap();
        let init_size = read32(&result, 52 + 40 + 16).unwrap();
        assert_eq!(&result[init_start..init_start + init_size], &[7, 0, 1, 0, 0, 7, 0, 2, 0, 0, 7, 0, 3, 0, 0, 1, 5, 4, 1, 2, 3, 4]);
        let ex_start = 32 + read32(&result, 52 + 80 + 20).unwrap();
        assert_eq!(&result[ex_start..ex_start + 4], &[0xde, 0xad, 0xbe, 0xef]);
        let symtab = 32 + read32(&result, 40).unwrap();
        assert_eq!(read32(&result, symtab + 36 + 18).unwrap(), init_size);
        for alias in &aliases {
            let needle = format!("{}\0", alias.marker);
            let at = result.windows(needle.len()).position(|w| w == needle.as_bytes()).unwrap() + needle.len();
            assert_eq!(&result[at..at + 7], &[0x86, 5, 0, 2, 4, 0, 0x80]);
        }
    }

    #[test]
    fn refuses_unknown_or_malformed_cil_before_rewriting() {
        let (mut object, mut aliases) = fixture();
        let refs = aliases.iter().collect::<Vec<_>>();
        assert!(markers(&object[..100], &refs).is_err());
        object[0] = 1;
        assert!(markers(&object, &refs).is_err());
        object[0] = 0;
        aliases[0].bits = 0.3f32.to_bits();
        assert!(markers(&object, &aliases.iter().collect::<Vec<_>>()).is_err());
    }
}
