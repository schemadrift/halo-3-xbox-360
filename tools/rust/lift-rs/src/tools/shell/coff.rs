//! PowerPC COFF objects as tools/shell.py writes, reads and patches them (coff, read_coff, remove_sections,
//! remove_numbered, rename_section, externalize). Names are bytes read as Latin-1, as the Python reads them.

use indexmap::IndexMap;
use std::collections::BTreeMap;

pub const CODE: u32 = 0x20;
pub const INITIALIZED: u32 = 0x40;
pub const UNINITIALIZED: u32 = 0x80;
pub const COMDAT: u32 = 0x1000;
pub const REMOVE: u32 = 0x800;
pub const ALIGN_MASK: u32 = 0x00F0_0000;
pub const ALIGN_1: u32 = 0x0010_0000;
pub const ALIGN_2: u32 = 0x0020_0000;
pub const ALIGN_4: u32 = 0x0030_0000;
pub const ALIGN_8: u32 = 0x0040_0000;
pub const ALIGN_16: u32 = 0x0050_0000;

pub fn alignment_flag(addr: i64) -> u32 {
    if addr & 15 == 0 {
        ALIGN_16
    } else if addr & 7 == 0 {
        ALIGN_8
    } else if addr & 3 == 0 {
        ALIGN_4
    } else if addr & 1 == 0 {
        ALIGN_2
    } else {
        ALIGN_1
    }
}

pub fn min_align_flag(sec_flags: u32, max_align: u32) -> u32 {
    let a = match sec_flags & ALIGN_MASK {
        0 => ALIGN_4,
        x => x,
    };
    let b = match max_align & ALIGN_MASK {
        0 => ALIGN_4,
        x => x,
    };
    a.min(b)
}

pub const PAIR: u16 = 0x12;
pub const REL24: u16 = 0x06;
pub const ADDR32: u16 = 0x02;
pub const SECREL16: u16 = 0x0F;
pub const REFHI: u16 = 0x10;
pub const REFLO: u16 = 0x11;

pub fn u16le(d: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([d[o], d[o + 1]])
}
pub fn u32le(d: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]])
}
pub fn i16le(d: &[u8], o: usize) -> i16 {
    i16::from_le_bytes([d[o], d[o + 1]])
}
pub fn u32be(d: &[u8], o: usize) -> u32 {
    u32::from_be_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]])
}
fn put_u32le(d: &mut [u8], o: usize, v: u32) {
    d[o..o + 4].copy_from_slice(&v.to_le_bytes());
}

/// bytes.decode("latin-1")
pub fn latin1(b: &[u8]) -> String {
    b.iter().map(|&c| c as char).collect()
}

/// bytes.rstrip(b"\0")
fn rstrip0(b: &[u8]) -> &[u8] {
    let end = b.iter().rposition(|&c| c != 0).map_or(0, |p| p + 1);
    &b[..end]
}

/// One section of an object being written: (name, data, uninitialised size, characteristics, COMDAT symbol,
/// relocations (offset, symbol name, type), the part an associative COMDAT section goes with).
pub struct Part {
    pub name: String,
    pub data: Vec<u8>,
    pub uninitialized: u32,
    pub flags: u32,
    pub comdat: Option<String>,
    /// (a name the object does not define is an undefined external)
    pub relocations: Vec<(u32, String, u16)>,
    /// (index into the parts: a COMDAT section of selection 5, kept and placed with that part, as the compiler emits a
    /// function's .pdata entry)
    pub associative: Option<usize>,
}

/// shell.coff(parts, symbols): ``symbols`` are (name, part index, offset) defined externals.
pub fn coff(parts: &[Part], symbols: &[(String, usize, u32)]) -> Vec<u8> {
    let mut strings: Vec<u8> = vec![0, 0, 0, 0];
    fn name_field(strings: &mut Vec<u8>, name: &str, short_only: bool) -> Vec<u8> {
        let raw = name.as_bytes();
        if raw.len() <= 8 {
            let mut f = raw.to_vec();
            f.resize(8, 0);
            return f;
        }
        let offset = strings.len();
        strings.extend_from_slice(raw);
        strings.push(0);
        if short_only {
            let mut f = format!("/{offset}").into_bytes();
            f.resize(8, 0);
            f
        } else {
            let mut f = vec![0, 0, 0, 0];
            f.extend_from_slice(&(offset as u32).to_le_bytes());
            f
        }
    }
    let header_size = 20 + 40 * parts.len();
    // the symbol table's indices first (relocations name their symbols by index): per COMDAT part its section symbol,
    // one auxiliary record and its COMDAT symbol; per associative part its section symbol and one auxiliary record;
    // the defined symbols; the relocations' undefined externals; @comp.id
    let mut index_of: std::collections::HashMap<&str, u32> = std::collections::HashMap::new();
    let mut next = 0u32;
    for p in parts {
        if let Some(comdat) = &p.comdat {
            index_of.entry(comdat.as_str()).or_insert(next + 2);
            next += 3;
        } else if p.associative.is_some() {
            next += 2;
        }
    }
    for (name, _, _) in symbols {
        index_of.entry(name.as_str()).or_insert(next);
        next += 1;
    }
    let mut undefined: Vec<&str> = Vec::new();
    for p in parts {
        for (_, name, _) in &p.relocations {
            if !index_of.contains_key(name.as_str()) {
                index_of.insert(name.as_str(), next);
                undefined.push(name.as_str());
                next += 1;
            }
        }
    }
    let body_size: usize = parts.iter().map(|p| p.data.len()).sum();
    let mut body = Vec::new();
    let mut headers = Vec::new();
    let mut relocations = Vec::new();
    let mut cursor = header_size;
    for p in parts {
        let has = !p.data.is_empty();
        let size = if has { p.data.len() as u32 } else { p.uninitialized };
        let pointer = if has { cursor as u32 } else { 0 };
        let relocations_at = if p.relocations.is_empty() { 0 } else { (header_size + body_size + relocations.len()) as u32 };
        headers.extend(name_field(&mut strings, &p.name, true));
        for v in [0u32, 0, size, pointer, relocations_at, 0] {
            headers.extend_from_slice(&v.to_le_bytes());
        }
        headers.extend_from_slice(&(p.relocations.len() as u16).to_le_bytes());
        headers.extend_from_slice(&[0, 0]);
        headers.extend_from_slice(&p.flags.to_le_bytes());
        if has {
            body.extend_from_slice(&p.data);
            cursor += p.data.len();
        }
        for (offset, name, kind) in &p.relocations {
            relocations.extend_from_slice(&offset.to_le_bytes());
            relocations.extend_from_slice(&index_of[name.as_str()].to_le_bytes());
            relocations.extend_from_slice(&kind.to_le_bytes());
        }
    }
    let mut table = Vec::new();
    let mut count = 0u32;
    let symbol = |table: &mut Vec<u8>, field: Vec<u8>, value: u32, section: i16, kind: u16, storage: u8, aux: u8| {
        table.extend(field);
        table.extend_from_slice(&value.to_le_bytes());
        table.extend_from_slice(&section.to_le_bytes());
        table.extend_from_slice(&kind.to_le_bytes());
        table.push(storage);
        table.push(aux);
    };
    // a section definition's auxiliary record: length, relocation count, line numbers, checksum, the associated
    // section's number, the selection
    let definition = |table: &mut Vec<u8>, p: &Part, number: u16, selection: u8| {
        let len = if !p.data.is_empty() { p.data.len() as u32 } else { p.uninitialized };
        table.extend_from_slice(&len.to_le_bytes());
        table.extend_from_slice(&(p.relocations.len() as u16).to_le_bytes());
        table.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
        table.extend_from_slice(&number.to_le_bytes());
        table.push(selection);
        table.extend_from_slice(&[0, 0, 0]);
    };
    for (index, p) in parts.iter().enumerate() {
        if let Some(comdat) = &p.comdat {
            let is_code = p.flags & CODE != 0;
            let f = name_field(&mut strings, &p.name, false);
            symbol(&mut table, f, 0, (index + 1) as i16, 0, 3, 1);
            definition(&mut table, p, 0, if is_code { 1 } else { 2 });
            let f = name_field(&mut strings, comdat, false);
            symbol(&mut table, f, 0, (index + 1) as i16, if is_code { 0x20 } else { 0 }, 2, 0);
            count += 3;
        } else if let Some(parent) = p.associative {
            let f = name_field(&mut strings, &p.name, false);
            symbol(&mut table, f, 0, (index + 1) as i16, 0, 3, 1);
            definition(&mut table, p, (parent + 1) as u16, 5);
            count += 2;
        }
    }
    for (name, part, offset) in symbols {
        let f = name_field(&mut strings, name, false);
        symbol(&mut table, f, *offset, (*part + 1) as i16, 0, 2, 0);
        count += 1;
    }
    for name in undefined {
        let f = name_field(&mut strings, name, false);
        symbol(&mut table, f, 0, 0, 0, 2, 0);
        count += 1;
    }
    // (the compiler id the 6130 C++ objects carry: an object without one is a Rich header entry of its own, and in
    // the whole program that entry ended the headers past 0x400 and started .rdata 0x200 late, wpl)
    let f = name_field(&mut strings, "@comp.id", false);
    symbol(&mut table, f, (110 << 16) | 6130, -1, 0, 3, 0);
    count += 1;
    let length = strings.len() as u32;
    put_u32le(&mut strings, 0, length);
    let mut out = Vec::with_capacity(20 + headers.len() + body.len() + relocations.len() + table.len() + strings.len());
    out.extend_from_slice(&0x1F2u16.to_le_bytes());
    out.extend_from_slice(&(parts.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&((header_size + body.len() + relocations.len()) as u32).to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&[0, 0, 0, 0]);
    out.extend(headers);
    out.extend(body);
    out.extend(relocations);
    out.extend(table);
    out.extend(strings);
    out
}

/// shell.remove_sections: the named sections marked IMAGE_SCN_LNK_REMOVE (headers read without the optional
/// header, as the Python does).
pub fn remove_sections(obj: &[u8], names: &[&str]) -> Vec<u8> {
    let mut data = obj.to_vec();
    let count = u16le(&data, 2) as usize;
    for i in 0..count {
        let o = 20 + 40 * i;
        let name = latin1(rstrip0(&data[o..o + 8]));
        if names.contains(&name.as_str()) {
            let v = u32le(&data, o + 36) | REMOVE;
            put_u32le(&mut data, o + 36, v);
        }
    }
    data
}

/// shell.remove_numbered: sections numbered ``numbers`` (1-based) marked IMAGE_SCN_LNK_REMOVE (COMDAT cleared and
/// symbols demoted to static so removed sections never raise LNK4078 or duplicate-symbol collisions).
pub fn remove_numbered(obj: &[u8], numbers: &[usize]) -> Vec<u8> {
    let mut data = obj.to_vec();
    let optional = u16le(&data, 16) as usize;
    for &n in numbers {
        let o = 20 + optional + 40 * (n - 1);
        data[o..o + 8].copy_from_slice(b".drop\0\0\0");
        put_u32le(&mut data, o + 36, INITIALIZED | ALIGN_4 | REMOVE | 0x4000_0000);
    }
    let table = u32le(&data, 8) as usize;
    let count = u32le(&data, 12) as usize;
    let mut i = 0;
    while i < count {
        let o = table + 18 * i;
        let sec = i16le(&data, o + 12);
        if sec > 0 && numbers.contains(&(sec as usize)) && data[o + 16] == 2 {
            data[o + 16] = 3;
        }
        i += 1 + data[o + 17] as usize;
    }
    data
}

/// shell.rename_section: section ``number`` (1-based) renamed (8 bytes at most).
pub fn rename_section(obj: &[u8], number: usize, name: &str) -> Vec<u8> {
    let mut data = obj.to_vec();
    let o = 20 + u16le(&data, 16) as usize + 40 * (number - 1);
    let mut f = name.as_bytes().to_vec();
    f.resize(8, 0);
    data[o..o + 8].copy_from_slice(&f);
    data
}

/// Rename section ``number`` (1-based) supporting names > 8 bytes via the COFF string table (`/<offset>`).
pub fn rename_section_long(obj: &[u8], number: usize, name: &str) -> Vec<u8> {
    if name.len() <= 8 {
        return rename_section(obj, number, name);
    }
    let mut data = obj.to_vec();
    let table = u32le(&data, 8) as usize;
    let count = u32le(&data, 12) as usize;
    let optional = u16le(&data, 16) as usize;
    let strings = table + 18 * count;
    let offset = data.len() - strings;
    data.extend_from_slice(name.as_bytes());
    data.push(0);
    let str_len = (data.len() - strings) as u32;
    put_u32le(&mut data, strings, str_len);
    let o = 20 + optional + 40 * (number - 1);
    let mut f = format!("/{offset}").into_bytes();
    f.resize(8, 0);
    data[o..o + 8].copy_from_slice(&f);
    data
}

/// shell.externalize: relocations to the named symbols retargeted to new externals of the replacement names, the
/// sections defining them marked IMAGE_SCN_LNK_REMOVE. Err: the Python's ValueError text.
pub fn externalize(obj: &[u8], targets: &IndexMap<String, String>) -> Result<Vec<u8>, String> {
    let mut data = obj.to_vec();
    let table = u32le(&data, 8) as usize;
    let count = u32le(&data, 12) as usize;
    let strings = table + 18 * count;
    if strings + u32le(&data, strings) as usize != data.len() {
        return Err("symbol and string tables do not end the object".into());
    }
    let mut string_table = data[strings..].to_vec();
    let mut old_index: BTreeMap<usize, String> = BTreeMap::new();
    let mut sections: Vec<i16> = Vec::new();
    let mut i = 0;
    while i < count {
        let o = table + 18 * i;
        let raw = &data[o..o + 8];
        let name = if raw[..4] == [0, 0, 0, 0] {
            let at = u32le(raw, 4) as usize;
            let rest = &string_table[at.min(string_table.len())..];
            latin1(&rest[..rest.iter().position(|&c| c == 0).unwrap_or(rest.len())])
        } else {
            latin1(rstrip0(raw))
        };
        let section = i16le(&data, o + 12);
        if targets.contains_key(&name) && (section > 0 || section < -2) {
            old_index.insert(i, name);
            data[o + 16] = 3;
            if !sections.contains(&section) {
                sections.push(section);
            }
        }
        i += 1 + data[o + 17] as usize;
    }
    let mut names: Vec<&String> = old_index.values().collect();
    names.sort();
    names.dedup();
    let mut new_index: IndexMap<String, usize> = IndexMap::new();
    let mut records = Vec::new();
    for (n, name) in names.iter().enumerate() {
        let replacement = targets[*name].as_bytes();
        if replacement.len() <= 8 {
            let mut f = replacement.to_vec();
            f.resize(8, 0);
            records.extend(f);
        } else {
            records.extend_from_slice(&[0, 0, 0, 0]);
            records.extend_from_slice(&(string_table.len() as u32).to_le_bytes());
            string_table.extend_from_slice(replacement);
            string_table.push(0);
        }
        records.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 2, 0]);
        new_index.insert((*name).clone(), count + n);
    }
    let length = string_table.len() as u32;
    put_u32le(&mut string_table, 0, length);
    let headers = u16le(&data, 2) as usize;
    let optional = u16le(&data, 16) as usize;
    for s in 0..headers {
        let o = 20 + optional + 40 * s;
        let pointer = u32le(&data, o + 24) as usize;
        let relocations = u16le(&data, o + 32) as usize;
        for r in 0..relocations {
            let at = pointer + 10 * r;
            let index = u32le(&data, at + 4) as usize;
            let kind = u16le(&data, at + 8);
            if kind != PAIR {
                if let Some(name) = old_index.get(&index) {
                    put_u32le(&mut data, at + 4, new_index[name] as u32);
                }
            }
        }
        if sections.contains(&((s + 1) as i16)) {
            data[o..o + 8].copy_from_slice(b".drop\0\0\0");
            put_u32le(&mut data, o + 36, INITIALIZED | ALIGN_4 | REMOVE | 0x4000_0000);
        }
    }
    put_u32le(&mut data, 12, (count + new_index.len()) as u32);
    let mut out = data[..strings].to_vec();
    out.extend(records);
    out.extend(string_table);
    Ok(out)
}

#[derive(Clone, Debug)]
pub struct CoffSection {
    pub name: String,
    pub flags: u32,
    pub size: u32,
    pub data: Vec<u8>,
    /// (offset, symbol index, type)
    pub relocations: Vec<(u32, u32, u16)>,
}

#[derive(Clone, Debug)]
pub struct CoffSymbol {
    pub name: String,
    pub value: u32,
    pub section: i16,
    pub kind: u16,
    pub storage: u8,
}

/// shell.read_coff: sections by number (1-based) and symbols by index, in table order.
pub struct Coff {
    pub sections: BTreeMap<usize, CoffSection>,
    pub symbols: IndexMap<usize, CoffSymbol>,
}

fn c_string(data: &[u8], at: usize) -> String {
    let rest = &data[at..];
    let end = rest.iter().position(|&c| c == 0).expect("ValueError: subsection not found");
    latin1(&rest[..end])
}

pub fn read_coff(data: &[u8]) -> Coff {
    let count = u16le(data, 2) as usize;
    let table = u32le(data, 8) as usize;
    let nsymbols = u32le(data, 12) as usize;
    let optional = u16le(data, 16) as usize;
    let strings = table + 18 * nsymbols;
    let name = |raw: &[u8]| -> String {
        if raw[..4] == [0, 0, 0, 0] {
            return c_string(data, strings + u32le(raw, 4) as usize);
        }
        if raw[0] == b'/' {
            let digits = rstrip0(&raw[1..]);
            if !digits.is_empty() && digits.iter().all(|c| c.is_ascii_digit()) {
                let n: usize = std::str::from_utf8(digits).unwrap().parse().unwrap();
                return c_string(data, strings + n);
            }
        }
        latin1(rstrip0(raw))
    };
    let mut sections = BTreeMap::new();
    for i in 0..count {
        let o = 20 + optional + 40 * i;
        let size = u32le(data, o + 16) as usize;
        let pointer = u32le(data, o + 20) as usize;
        let relocations_at = u32le(data, o + 24) as usize;
        let relocations = u16le(data, o + 32) as usize;
        let flags = u32le(data, o + 36);
        let body = if pointer != 0 && flags & UNINITIALIZED == 0 {
            let start = pointer.min(data.len());
            data[start..(pointer + size).min(data.len())].to_vec()
        } else {
            Vec::new()
        };
        let relocations = (0..relocations)
            .map(|r| {
                let at = relocations_at + 10 * r;
                (u32le(data, at), u32le(data, at + 4), u16le(data, at + 8))
            })
            .collect();
        sections.insert(i + 1, CoffSection { name: name(&data[o..o + 8]), flags, size: size as u32, data: body, relocations });
    }
    let mut symbols = IndexMap::new();
    let mut i = 0;
    while i < nsymbols {
        let o = table + 18 * i;
        symbols.insert(
            i,
            CoffSymbol {
                name: name(&data[o..o + 8]),
                value: u32le(data, o + 8),
                section: i16le(data, o + 12),
                kind: u16le(data, o + 14),
                storage: data[o + 16],
            },
        );
        i += 1 + data[o + 17] as usize;
    }
    Coff { sections, symbols }
}

/// Per 1-based section number with a section-definition auxiliary record: `(selection, associative_section_number)`.
pub fn section_comdat_info(data: &[u8]) -> BTreeMap<usize, (u8, u16)> {
    let count = u16le(data, 2) as usize;
    let table = u32le(data, 8) as usize;
    let nsymbols = u32le(data, 12) as usize;
    let mut info = BTreeMap::new();
    let mut i = 0;
    while i < nsymbols {
        let o = table + 18 * i;
        let value = u32le(data, o + 8);
        let section = i16le(data, o + 12);
        let kind = u16le(data, o + 14);
        let storage = data[o + 16];
        let aux = data[o + 17] as usize;
        if storage == 3 && aux >= 1 && section > 0 && (section as usize) <= count && value == 0 && kind == 0 {
            let aux_o = o + 18;
            if aux_o + 18 <= table + 18 * nsymbols {
                let assoc = u16le(data, aux_o + 12);
                let sel = data[aux_o + 14];
                info.entry(section as usize).or_insert((sel, assoc));
            }
        }
        i += 1 + aux;
    }
    info
}
