//! Opt-in section sharing for adjacent, already placed file-static BSS groups.
//! The compiler still lays out every datum; the ordinary image judge checks it.

use super::{RegionKind, BASE};
use std::collections::HashMap;

/// Different-sized views may share a datum only when both sources explicitly
/// model its complete extent inside a sparse compiler layout.
pub(super) fn compatible_view(
    address: i64, size: i64, owner_size: i64,
    ranges: &[(i64, i64)], owner_ranges: &[(i64, i64)],
) -> bool {
    if size <= 0 || owner_size <= 0 { return false; }
    let Some(end) = address.checked_add(size.max(owner_size)) else { return false; };
    size == owner_size || [ranges, owner_ranges].iter().all(|ranges| {
        ranges.iter().any(|&(lo, hi)| lo <= address && end <= hi)
    })
}

/// An empty ownership set is valid only if every static intersecting this
/// source's requested range has already been connected to an existing owner.
pub(super) fn entirely_borrowed(
    range: (i64, i64), spans: &[(i64, i64, String)], borrowed: &[(i64, String)],
) -> bool {
    let (lo, hi) = range;
    if hi <= lo { return false; }
    let mut found = false;
    for (address, size, ident) in spans {
        let Some(end) = address.checked_add(*size).filter(|_| *size > 0) else { return false; };
        if *address >= hi || end <= lo { continue; }
        found = true;
        if *address < lo || end > hi || !borrowed.iter().any(|(at, name)| at == address && name == ident) {
            return false;
        }
    }
    found
}

/// A source's statics share offsets for code generation, while foreign owners
/// retain their independent contributions in the final image.
#[derive(Debug)]
pub(super) struct Overlay {
    pub source: String,
    pub members: Vec<String>,
    pub keep_index: usize,
    pub destinations: Vec<(i64, i64, String)>,
    section: String,
    lo: i64,
    hi: i64,
    spans: Vec<(i64, i64, String)>,
    expected: Vec<(String, u32)>,
}

impl Overlay {
    pub fn new(source: String, index: usize, members: Vec<String>, mut spans: Vec<(i64, i64, String)>, retail: &[u8]) -> Result<Self, String> {
        spans.sort_by_key(|s| s.0);
        let Some(first) = spans.first() else { return Err(format!("{source}: sparse BSS range contains no owned statics")); };
        let lo = first.0 & !15;
        let hi = spans.last().and_then(|(a, n, _)| a.checked_add(*n)).ok_or("invalid sparse BSS extent")?;
        if spans.iter().any(|(a, n, _)| *n <= 0 || a.checked_add(*n).is_none())
            || spans.windows(2).any(|w| w[0].0 + w[0].1 > w[1].0)
            || lo < 0 || !retail.get(lo as usize..hi as usize).is_some_and(|s| s.iter().all(|&b| b == 0))
        {
            return Err(format!("{source}: sparse BSS layout must contain disjoint statics and verified retail zeros"));
        }
        Ok(Self { source, members, keep_index: 0, destinations: Vec::new(), section: format!(".abss$s{index:05}"), lo, hi, spans, expected: Vec::new() })
    }

    pub fn wrap(&mut self, text: &str) -> Result<String, String> {
        let mut output = text.to_string();
        let mut layout = Vec::new();
        let mut cursor = self.lo;
        for (index, (address, size, ident)) in self.spans.iter().enumerate() {
            if cursor < *address {
                let name = format!("__wpl_sparse_gap_{}_{}", self.keep_index, index);
                output.push_str(&format!("\nstatic __declspec(align(1)) unsigned char {name}[{}];\n", address - cursor));
                layout.push((name, address - cursor));
            }
            layout.push((ident.clone(), *size));
            cursor = address + size;
        }
        let idents: Vec<_> = layout.iter().map(|(id, _)| id.clone()).collect();
        let aliases = super::ordered_static_bss_aliases(&idents, self.keep_index).ok_or("too many sparse BSS statics")?;
        self.expected = aliases.lines().filter_map(|line| {
            let words: Vec<_> = line.split_whitespace().collect();
            self.spans.iter().find(|(_, _, id)| id == words[1])
                .map(|(address, _, _)| (words[2].to_string(), (address - self.lo) as u32))
        }).collect();
        super::wrap_static_bss_definitions(&output, &layout, &self.section, 0, self.keep_index, true, true)
            .ok_or_else(|| format!("{}: cannot wrap sparse BSS declarations", self.source))
    }
}

/// /LTCGOUT flattens C2's module provenance into one object filename. Carry
/// forward the original linker-reported owner for each public code definition
/// actually present in that object. Addresses and names stay those of the final
/// native link; both unmodified maps are retained alongside the composed map.
///
/// `gl_owners`: a code COMDAT's `// @address` owner, a /GL object of this link (by file name). LTCG compiles the
/// first /GL module's copy of a COMDAT in link order, and wpl orders /GL objects for data layout, not as retail's
/// link did: game_state.obj owns ??0game_options@@QAA@XZ (0x19a840), but network_session_parameters.obj, earlier in
/// a shared-BSS group, also carries the implicit constructor. A COMDAT line ("f i") the map gives another /GL module
/// is credited to its owner; returned as (name, map module, owner) for the log. Its bytes are judged as before.
///
/// A "Static symbols" line is a file-local function: it defines no public name, so it is no public definition's
/// provenance (havok_component's hkMath::sqrt and hk_math.h's `static inline` copy in a #pragma optimize("", off)
/// native unit are two functions). Static lines take their owner from the static section, else as before.
pub(super) fn restore_map_owners(
    ltcg: &str, native: &str, definitions: &std::collections::HashSet<String>, gl_owners: &HashMap<String, String>,
) -> Result<(String, Vec<(String, String, String)>), String> {
    let is_static_header = |line: &str| line.trim() == "Static symbols";
    let mut origins: HashMap<&str, &str> = HashMap::new();
    let mut static_origins: HashMap<&str, Option<&str>> = HashMap::new();
    let mut credited: Vec<(String, String, String)> = Vec::new();
    let mut in_static = false;
    for line in ltcg.lines() {
        if is_static_header(line) { in_static = true; continue; }
        let words: Vec<_> = line.split_whitespace().collect();
        if words.len() < 5 || words[3] != "f" || !definitions.contains(words[1]) { continue; }
        let mut owner = *words.last().unwrap();
        if in_static {
            let e = static_origins.entry(words[1]).or_insert(Some(owner));
            if *e != Some(owner) { *e = None; }
            continue;
        }
        if words.len() >= 6 && words[4] == "i" {
            if let Some(o) = gl_owners.get(words[1]).filter(|o| o.as_str() != owner) {
                credited.push((words[1].to_string(), owner.to_string(), o.clone()));
                owner = o.as_str();
            }
        }
        if origins.insert(words[1], owner).is_some_and(|prior| prior != owner) {
            return Err(format!("ambiguous LTCG module provenance for {}", words[1]));
        }
    }
    let mut result = String::with_capacity(native.len());
    in_static = false;
    for line in native.split_inclusive('\n') {
        if is_static_header(line) { in_static = true; }
        let words: Vec<_> = line.split_whitespace().collect();
        if words.len() >= 5 && words[3] == "f" && words.last() == Some(&"sparse-placed.obj") && definitions.contains(words[1]) {
            let from_static = if in_static { static_origins.get(words[1]).copied() } else { None };
            let owner = match from_static {
                Some(Some(owner)) => owner,
                Some(None) => return Err(format!("ambiguous LTCG module provenance for static {}", words[1])),
                None => *origins.get(words[1]).ok_or_else(|| format!("missing LTCG module provenance for {}", words[1]))?,
            };
            let at = line.rfind("sparse-placed.obj").unwrap();
            result.push_str(&line[..at]);
            result.push_str(owner);
            result.push_str(&line[at + "sparse-placed.obj".len()..]);
        } else { result.push_str(line); }
    }
    Ok((result, credited))
}

/// Split only uninitialized section contributions. Code and relocation addends
/// remain exactly as C2 emitted them. All retained offsets must match the source
/// layout before any section is moved to a retail subsection.
pub(super) fn split_object(object: &[u8], overlays: &[Overlay]) -> Result<Vec<u8>, String> {
    use lift_rs::tools::shell::coff::{read_coff, rename_section_long, alignment_flag, UNINITIALIZED, ALIGN_MASK, COMDAT, REMOVE};
    let parsed = read_coff(object);
    let count = parsed.sections.len();
    let optional = u16::from_le_bytes(object[16..18].try_into().unwrap()) as usize;
    let header_end = 20 + optional + 40 * count;
    let table = u32::from_le_bytes(object[8..12].try_into().unwrap()) as usize;
    let mut splits = Vec::new();
    let mut new_headers = Vec::new();
    let mut names = Vec::new();
    for overlay in overlays {
        let sections: Vec<_> = parsed.sections.iter().filter(|(_, s)| s.name == overlay.section).collect();
        if sections.len() != 1 { return Err(format!("{}: expected one native sparse BSS section, found {}", overlay.source, sections.len())); }
        let (&number, section) = sections[0];
        if section.flags & UNINITIALIZED == 0 || section.flags & COMDAT != 0 || !section.data.is_empty() || !section.relocations.is_empty()
            || i64::from(section.size) != overlay.hi - overlay.lo || overlay.destinations.is_empty()
        {
            return Err(format!("{}: invalid native sparse BSS contribution ({} bytes, expected {})", overlay.source, section.size, overlay.hi - overlay.lo));
        }
        for (name, offset) in &overlay.expected {
            if !parsed.symbols.values().any(|s| s.name == *name && s.section as u16 as usize == number && s.value == *offset) {
                return Err(format!("{}: sparse BSS static {name} is not at compiler offset {offset:#x}", overlay.source));
            }
        }
        let mut destinations = overlay.destinations.clone();
        destinations.sort_by_key(|d| d.0);
        let mut pieces = Vec::new();
        for (index, (lo, hi, name)) in destinations.iter().enumerate() {
            if *lo < overlay.lo || *hi > overlay.hi || hi <= lo { return Err("invalid sparse BSS destination".into()); }
            let new_number = if index == 0 { number } else { count + new_headers.len() + 1 };
            let mut header = object[20 + optional + 40 * (number - 1)..20 + optional + 40 * number].to_vec();
            header[8..36].fill(0);
            header[16..20].copy_from_slice(&((*hi - *lo) as u32).to_le_bytes());
            header[36..40].copy_from_slice(&((section.flags & !ALIGN_MASK) | alignment_flag(*lo)).to_le_bytes());
            if index > 0 { new_headers.push(header); }
            pieces.push(((*lo - overlay.lo) as u32, (*hi - overlay.lo) as u32, new_number));
            names.push((new_number, name.clone()));
        }
        // Section-relative relocations could encode a gap in their addend. Do
        // not reinterpret them as datum relocations or modify instructions.
        for (&index, symbol) in &parsed.symbols {
            if symbol.section as u16 as usize != number || !symbol.name.starts_with('.') { continue; }
            if parsed.sections.values().any(|s| s.relocations.iter().any(|&(_, target, kind)| kind != 0x12 && target as usize == index)) {
                return Err("sparse BSS has an unsupported section-relative relocation".into());
            }
        }
        splits.push((number, pieces));
    }
    let final_count = count + new_headers.len();
    if final_count >= u16::MAX as usize { return Err("too many COFF sections after sparse BSS split".into()); }
    let shift = new_headers.len() * 40;
    let mut output = object[..header_end].to_vec();
    for header in new_headers { output.extend(header); }
    output.extend_from_slice(&object[header_end..]);
    output[2..4].copy_from_slice(&(final_count as u16).to_le_bytes());
    output[8..12].copy_from_slice(&((table + shift) as u32).to_le_bytes());
    for index in 0..final_count {
        let header = 20 + optional + 40 * index;
        for field in [20, 24, 28] {
            let old = u32::from_le_bytes(output[header + field..header + field + 4].try_into().unwrap());
            if old != 0 { output[header + field..header + field + 4].copy_from_slice(&(old + shift as u32).to_le_bytes()); }
        }
    }
    for (number, pieces) in splits {
        let first = pieces[0];
        let header = 20 + optional + 40 * (number - 1);
        output[header + 16..header + 20].copy_from_slice(&(first.1 - first.0).to_le_bytes());
        let flags = parsed.sections[&number].flags;
        output[header + 36..header + 40].copy_from_slice(&((flags & !ALIGN_MASK & !REMOVE) | alignment_flag(overlays.iter().find(|o| o.section == parsed.sections[&number].name).unwrap().destinations.iter().map(|d| d.0).min().unwrap())).to_le_bytes());
        for (&index, symbol) in &parsed.symbols {
            if symbol.section as u16 as usize != number { continue; }
            let record = table + shift + 18 * index;
            let piece = if symbol.name.starts_with('.') { Some(first) } else {
                pieces.iter().copied().find(|&(lo, hi, _)| lo <= symbol.value && symbol.value < hi)
            };
            if let Some((lo, hi, section)) = piece {
                output[record + 8..record + 12].copy_from_slice(&(symbol.value.saturating_sub(lo)).to_le_bytes());
                output[record + 12..record + 14].copy_from_slice(&(section as u16).to_le_bytes());
                if symbol.name.starts_with('.') && output[record + 17] > 0 {
                    output[record + 18..record + 22].copy_from_slice(&(hi - lo).to_le_bytes());
                }
            } else {
                // Only synthetic gap roots refer to discarded zero storage.
                if !symbol.name.starts_with("__wpl_") { return Err(format!("unmapped sparse BSS symbol {}", symbol.name)); }
                output[record + 8..record + 12].fill(0);
                output[record + 12..record + 14].copy_from_slice(&(-1i16).to_le_bytes());
            }
        }
    }
    for (number, name) in names { output = rename_section_long(&output, number, &name); }
    Ok(output)
}

pub(super) fn ranges(text: &str) -> Result<Vec<(i64, i64)>, String> {
    let mut result = Vec::new();
    for item in text.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let (lo, hi) = item.split_once("..").ok_or_else(|| format!("bad shared BSS range {item:?}"))?;
        let address = |s: &str| i64::from_str_radix(s.trim().trim_start_matches("0x"), 16)
            .map_err(|_| format!("bad shared BSS address {s:?}"));
        let (lo, hi) = (address(lo)?, address(hi)?);
        if lo < BASE || hi <= lo {
            return Err(format!("invalid shared BSS range {item:?}"));
        }
        result.push((lo - BASE, hi - BASE));
    }
    result.sort_unstable();
    if result.windows(2).any(|w| w[1].0 < w[0].1) {
        return Err("overlapping shared BSS ranges".into());
    }
    Ok(result)
}

pub(super) fn merge(
    items: &mut Vec<(i64, i64, RegionKind)>,
    ranges: &[(i64, i64)],
) -> Result<HashMap<String, Vec<String>>, String> {
    merge_with_gaps(items, ranges, false).map(|r| r.0)
}

/// Sparse reconstruction is opt-in and may consume only verified retail zeros.
/// Validate a copy so every rejected request leaves the original regions intact.
pub(super) fn merge_zeroed(
    items: &mut Vec<(i64, i64, RegionKind)>,
    ranges: &[(i64, i64)],
    retail: &[u8],
) -> Result<(HashMap<String, Vec<String>>, HashMap<String, Vec<(i64, i64)>>), String> {
    let mut next = items.clone();
    let result = merge_with_gaps(&mut next, ranges, true)?;
    for &(lo, hi) in result.1.values().flatten() {
        if lo < 0 || !retail.get(lo as usize..hi as usize).is_some_and(|span| span.iter().all(|&byte| byte == 0)) {
            return Err(format!("sparse BSS gap {:#x}..{:#x} is not a verified retail zero span", lo + BASE, hi + BASE));
        }
    }
    *items = next;
    Ok(result)
}

pub(super) fn merge_with_gaps(
    items: &mut Vec<(i64, i64, RegionKind)>,
    ranges: &[(i64, i64)],
    allow_gaps: bool,
) -> Result<(HashMap<String, Vec<String>>, HashMap<String, Vec<(i64, i64)>>), String> {
    let mut members = HashMap::new();
    let mut padding = HashMap::new();
    for &(lo, hi) in ranges {
        let mut covered: Vec<_> = items.iter().filter(|(a, b, _)| *a < hi && lo < *b).collect();
        if covered.is_empty() {
            continue;
        }
        covered.sort_by_key(|(a, _, _)| *a);
        let mut cursor = lo;
        let mut sources = Vec::new();
        let mut gaps = Vec::new();
        for (a, b, kind) in covered {
            if *a < cursor || (!allow_gaps && *a != cursor) || *b > hi {
                return Err(format!("shared BSS range {:#x}..{:#x} is not exactly covered by adjacent static groups", lo + BASE, hi + BASE));
            }
            let RegionKind::Hole(tag) = kind else {
                return Err(format!("shared BSS range contains native data at {:#x}", a + BASE));
            };
            if *a > cursor { gaps.push((cursor, *a)); }
            let Some(source) = tag.strip_prefix("auto_bss:") else {
                return Err(format!("shared BSS range contains unsupported hole {tag:?}"));
            };
            sources.push(source.to_string());
            cursor = *b;
        }
        if cursor != hi {
            if allow_gaps { gaps.push((cursor, hi)); }
            else { return Err(format!("shared BSS range ends in an unowned gap at {:#x}", cursor + BASE)); }
        }
        if sources.len() < 2 {
            continue;
        }
        let primary = sources.remove(0);
        items.retain(|(a, b, _)| !(*a < hi && lo < *b));
        items.push((lo, hi, RegionKind::Hole(format!("auto_bss:{primary}"))));
        padding.insert(primary.clone(), gaps);
        members.insert(primary, sources);
    }
    Ok((members, padding))
}

pub(super) fn declarations(gaps: &[(i64, i64)], section: &str, index: usize) -> String {
    declarations_named(gaps, section, index, &[]).unwrap()
}

/// Keep prefix padding in the first foreign member and later padding with the
/// member that follows it. A merged pool may alternate between several modules.
pub(super) fn padding_by_source(
    gaps: &[(i64, i64)],
    members: &[(String, i64, i64)],
    names: &[String],
) -> Result<Vec<(String, Vec<(i64, i64)>, Vec<String>)>, String> {
    let Some((primary, _, _)) = members.first() else {
        return Err("sparse BSS padding has no member modules".into());
    };
    let mut ordered: Vec<_> = members.iter().collect();
    ordered.sort_by_key(|member| member.1);
    let secondary = ordered.iter().find(|member| member.0 != *primary);
    let mut result: Vec<(String, Vec<(i64, i64)>, Vec<String>)> = Vec::new();
    let mut used = 0;
    for &(mut lo, hi) in gaps {
        let gap = (lo, hi);
        let owner = if let Some(member) = secondary.filter(|member| hi <= member.1) {
            &member.0
        } else {
            ordered.iter().find(|member| member.1 >= hi)
                .map_or(primary, |member| &member.0)
        };
        let start = used;
        while lo < hi {
            lo += if lo % 4 == 0 && hi - lo >= 4 { 4 } else { 1 };
            used += 1;
        }
        let selected = if names.is_empty() { Vec::new() } else {
            names.get(start..used).ok_or("not enough sparse BSS padding identifiers")?.to_vec()
        };
        let index = result.iter().position(|entry| &entry.0 == owner).unwrap_or_else(|| {
            result.push((owner.clone(), Vec::new(), Vec::new()));
            result.len() - 1
        });
        result[index].1.push(gap);
        result[index].2.extend(selected);
    }
    if !names.is_empty() && used != names.len() {
        return Err("too many sparse BSS padding identifiers".into());
    }
    Ok(result)
}

pub(super) fn declarations_named(gaps: &[(i64, i64)], section: &str, index: usize, names: &[String]) -> Result<String, String> {
    let mut declarations = format!("\n#pragma bss_seg(\"{section}\")\n");
    let mut references = Vec::new();
    for &(mut address, end) in gaps {
        while address < end {
            let size = if address % 4 == 0 && end - address >= 4 { 4 } else { 1 };
            let ident = if names.is_empty() { format!("__wpl_sparse_{index}_{}", references.len()) }
                else { names.get(references.len()).ok_or("not enough sparse BSS padding identifiers")?.clone() };
            if !ident.starts_with("__wpl_") || !ident.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') {
                return Err("invalid sparse BSS padding identifier".into());
            }
            declarations.push_str(&format!("static unsigned {} {ident};\n", if size == 4 { "long" } else { "char" }));
            references.push(format!("&{ident}"));
            address += size;
        }
    }
    if !references.is_empty() {
        declarations.push_str(&format!("#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_sparse_bss_{index}[] = {{ {} }};\n#pragma data_seg()\n", references.join(", ")));
    }
    if !names.is_empty() && names.len() != references.len() { return Err("too many sparse BSS padding identifiers".into()); }
    Ok(declarations)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn differently_sized_views_require_both_complete_sparse_layouts() {
        assert!(compatible_view(32, 16, 16, &[], &[]));
        for (size, owner_size) in [(16, 64), (64, 16)] {
            assert!(compatible_view(32, size, owner_size, &[(16, 128)], &[(32, 96)]));
            assert!(!compatible_view(32, size, owner_size, &[], &[(16, 128)]));
            assert!(!compatible_view(32, size, owner_size, &[(16, 128)], &[]));
            assert!(!compatible_view(32, size, owner_size, &[(16, 64)], &[(16, 128)]));
            assert!(!compatible_view(32, size, owner_size, &[(16, 128)], &[(48, 128)]));
        }
        assert!(!compatible_view(32, 0, 16, &[(0, 128)], &[(0, 128)]));
        assert!(!compatible_view(i64::MAX, 16, 16, &[], &[]));
    }

    #[test]
    fn borrowed_sparse_layout_requires_every_declared_static() {
        let spans = vec![(16, 16, "pad".into()), (32, 64, "view".into()), (128, 16, "outside".into())];
        let borrowed = vec![(16, "pad".into()), (32, "view".into())];
        assert!(entirely_borrowed((16, 96), &spans, &borrowed));
        assert!(!entirely_borrowed((16, 96), &spans, &borrowed[..1]));
        assert!(!entirely_borrowed((16, 96), &spans, &[(16, "pad".into()), (32, "other".into())]));
        assert!(!entirely_borrowed((16, 64), &spans, &borrowed));
        assert!(!entirely_borrowed((24, 96), &spans, &borrowed));
        assert!(!entirely_borrowed((16, 96), &[], &borrowed));
        assert!(!entirely_borrowed((96, 128), &spans, &borrowed));
        assert!(!entirely_borrowed((16, 16), &spans, &borrowed));
    }

    #[test]
    fn native_map_keeps_final_addresses_and_verified_compiler_origins() {
        let none = HashMap::new();
        let original = " 0004:00000000 fn_a 82080000 f owner.obj\r\n 0004:00000010 fn_b 82080010 f other.obj\r\n";
        let native = " 0004:00000004 fn_a 82080004 f sparse-placed.obj\r\n 0004:00000014 fn_b 82080014 f native.obj\r\n";
        let definitions = ["fn_a".to_string(), "fn_b".to_string()].into_iter().collect();
        let (result, credited) = restore_map_owners(original, native, &definitions, &none).unwrap();
        assert_eq!(result, " 0004:00000004 fn_a 82080004 f owner.obj\r\n 0004:00000014 fn_b 82080014 f native.obj\r\n");
        assert!(credited.is_empty());
        assert!(restore_map_owners("", native, &definitions, &none).is_err());
        assert!(restore_map_owners(&format!("{original} 0004:00000000 fn_a 82080000 f unrelated.obj\n"), native, &definitions, &none).is_err());
        assert_eq!(restore_map_owners(original, native, &std::collections::HashSet::new(), &none).unwrap().0, native);
    }

    #[test]
    fn a_static_copy_is_not_a_public_definitions_provenance() {
        let none = HashMap::new();
        let definitions = ["fn_a".to_string()].into_iter().collect();
        let original = " 0004:00000000 fn_a 82080000 f owner.obj\r\n\r\n Static symbols\r\n\r\n 0004:00000100 fn_a 82080100 f native.obj\r\n";
        let native = " 0004:00000004 fn_a 82080004 f sparse-placed.obj\r\n\r\n Static symbols\r\n\r\n 0004:00000104 fn_a 82080104 f native.obj\r\n";
        let (result, _) = restore_map_owners(original, native, &definitions, &none).unwrap();
        assert_eq!(result, " 0004:00000004 fn_a 82080004 f owner.obj\r\n\r\n Static symbols\r\n\r\n 0004:00000104 fn_a 82080104 f native.obj\r\n");
        // (a /GL static in the generated object keeps its own module)
        let original = " 0004:00000000 fn_a 82080000 f owner.obj\r\n Static symbols\r\n 0004:00000100 fn_a 82080100 f gl_static.obj\r\n";
        let native = " 0004:00000004 fn_a 82080004 f sparse-placed.obj\r\n Static symbols\r\n 0004:00000104 fn_a 82080104 f sparse-placed.obj\r\n";
        let (result, _) = restore_map_owners(original, native, &definitions, &none).unwrap();
        assert_eq!(result, " 0004:00000004 fn_a 82080004 f owner.obj\r\n Static symbols\r\n 0004:00000104 fn_a 82080104 f gl_static.obj\r\n");
        // (two public owners stay an error)
        assert!(restore_map_owners(" 0004:00000000 fn_a 82080000 f a.obj\n 0004:00000000 fn_a 82080000 f b.obj\n", native, &definitions, &none).is_err());
    }

    #[test]
    fn a_comdat_is_credited_to_its_gl_owner() {
        let definitions = ["??0c@@QAA@XZ".to_string(), "fn_b".to_string()].into_iter().collect();
        let owners: HashMap<String, String> = [("??0c@@QAA@XZ".to_string(), "owner.obj".to_string()), ("fn_b".to_string(), "owner.obj".to_string())].into_iter().collect();
        let original = " 0004:00000000 ??0c@@QAA@XZ 82080000 f i first.obj\r\n 0004:00000010 fn_b 82080010 f other.obj\r\n";
        let native = " 0004:00000000 ??0c@@QAA@XZ 82080000 f i sparse-placed.obj\r\n 0004:00000010 fn_b 82080010 f sparse-placed.obj\r\n";
        let (result, credited) = restore_map_owners(original, native, &definitions, &owners).unwrap();
        // (only a COMDAT line: a strong definition keeps the module that defines it)
        assert_eq!(result, " 0004:00000000 ??0c@@QAA@XZ 82080000 f i owner.obj\r\n 0004:00000010 fn_b 82080010 f other.obj\r\n");
        assert_eq!(credited, vec![("??0c@@QAA@XZ".to_string(), "first.obj".to_string(), "owner.obj".to_string())]);
    }

    #[test]
    fn splits_sparse_storage_without_changing_code_or_foreign_bss() {
        use lift_rs::tools::shell::coff::{coff, read_coff, Part, UNINITIALIZED, CODE, ALIGN_16, ALIGN_4, ADDR32};
        let mut overlay = Overlay::new("owner.cpp".into(), 0, vec!["a".into(), "b".into()],
            vec![(16, 16, "a".into()), (64, 16, "b".into())], &[0; 80]).unwrap();
        overlay.keep_index = 7;
        let source = overlay.wrap("static unsigned char a[16];\nstatic unsigned char b[16];\n").unwrap();
        assert!(source.contains("__wpl_sparse_gap_7_1[32]"));
        overlay.destinations = vec![(16, 32, ".abss$g00001".into()), (64, 80, ".abss$g00003".into())];
        let parts = [
            Part { name: ".text".into(), data: vec![1, 2, 3, 4, 5, 6, 7, 8], uninitialized: 0, flags: CODE | ALIGN_4, comdat: None,
                relocations: vec![(0, overlay.expected[0].0.clone(), ADDR32), (4, overlay.expected[1].0.clone(), ADDR32)], associative: None },
            Part { name: overlay.section.clone(), data: Vec::new(), uninitialized: 64, flags: UNINITIALIZED | ALIGN_16, comdat: None, relocations: Vec::new(), associative: None },
            Part { name: ".abss$g00002".into(), data: Vec::new(), uninitialized: 32, flags: UNINITIALIZED | ALIGN_16, comdat: None, relocations: Vec::new(), associative: None },
        ];
        let symbols = vec![(overlay.expected[0].0.clone(), 1, 0), (overlay.expected[1].0.clone(), 1, 48),
            ("__wpl_gap".into(), 1, 16), ("native_neighbor".into(), 2, 0)];
        let object = coff(&parts, &symbols);
        let result = split_object(&object, &[overlay]).unwrap();
        let parsed = read_coff(&result);
        assert_eq!(parsed.sections[&1].data, parts[0].data);
        assert_eq!(parsed.sections[&1].relocations, read_coff(&object).sections[&1].relocations);
        assert_eq!((parsed.sections[&2].name.as_str(), parsed.sections[&2].size), (".abss$g00001", 16));
        assert_eq!((parsed.sections[&3].name.as_str(), parsed.sections[&3].size), (".abss$g00002", 32));
        assert_eq!((parsed.sections[&4].name.as_str(), parsed.sections[&4].size), (".abss$g00003", 16));
        let b = parsed.symbols.values().find(|s| s.name == symbols[1].0).unwrap();
        assert_eq!((b.section, b.value), (4, 0));
        let foreign = parsed.symbols.values().find(|s| s.name == "native_neighbor").unwrap();
        assert_eq!((foreign.section, foreign.value), (3, 0));
        assert_eq!(parsed.symbols.values().find(|s| s.name == "__wpl_gap").unwrap().section, -1);

        let mut wrong = object;
        let table = u32::from_le_bytes(wrong[8..12].try_into().unwrap()) as usize;
        wrong[table + 18 + 8..table + 18 + 12].copy_from_slice(&44u32.to_le_bytes());
        let mut overlay = Overlay::new("owner.cpp".into(), 0, vec![], vec![(16, 16, "a".into()), (64, 16, "b".into())], &[0; 80]).unwrap();
        overlay.keep_index = 7;
        overlay.wrap("static unsigned char a[16];\nstatic unsigned char b[16];\n").unwrap();
        overlay.destinations = vec![(16, 32, ".abss$g00001".into()), (64, 80, ".abss$g00003".into())];
        assert!(split_object(&wrong, &[overlay]).unwrap_err().contains("compiler offset"));
    }

    #[test]
    fn sparse_layout_rejects_nonzero_foreign_storage_and_overlapping_statics() {
        let spans = vec![(16, 16, "a".into()), (64, 16, "b".into())];
        let mut retail = [0; 80];
        retail[40] = 1;
        assert!(Overlay::new("a.cpp".into(), 0, vec![], spans.clone(), &retail).is_err());
        assert!(Overlay::new("a.cpp".into(), 0, vec![], spans, &[0; 64]).is_err());
        assert!(Overlay::new("a.cpp".into(), 0, vec![], vec![(16, 32, "a".into()), (32, 16, "b".into())], &[0; 80]).is_err());
    }

    fn hole(source: &str) -> RegionKind { RegionKind::Hole(format!("auto_bss:{source}")) }

    #[test]
    fn merges_only_the_requested_adjacent_static_groups() {
        let mut items = vec![(4, 12, hole("a")), (12, 24, hole("b")), (32, 40, hole("c"))];
        let result = merge(&mut items, &[(4, 24)]).unwrap();
        assert_eq!(result["a"], ["b"]);
        assert_eq!(items.len(), 2);
        assert!(items.iter().any(|(a, b, _)| (*a, *b) == (32, 40)));
        assert!(items.iter().any(|(a, b, _)| (*a, *b) == (4, 24)));
    }

    #[test]
    fn preserves_native_data_and_rejects_partial_or_gapped_groups() {
        for mut items in [
            vec![(4, 12, hole("a")), (12, 24, RegionKind::UnitData("native.obj".into(), 0))],
            vec![(0, 12, hole("a")), (12, 24, hole("b"))],
            vec![(4, 12, hole("a")), (16, 24, hole("b"))],
        ] {
            let before = format!("{items:?}");
            assert!(merge(&mut items, &[(4, 24)]).is_err());
            assert_eq!(format!("{items:?}"), before);
        }
    }

    #[test]
    fn empty_configuration_preserves_every_item() {
        let mut items = vec![(4, 12, hole("a")), (12, 24, hole("b"))];
        let before = format!("{items:?}");
        assert!(merge(&mut items, &[]).unwrap().is_empty());
        assert_eq!(format!("{items:?}"), before);
    }

    #[test]
    fn validates_absolute_nonoverlapping_ranges() {
        assert_eq!(ranges("0x828c4448..0x828c4470").unwrap(), [(0x8c4448, 0x8c4470)]);
        for bad in ["bad", "0x20..0x30", "0x828c4470..0x828c4448", "0x828c4448..0x828c4470,0x828c4450..0x828c4480"] {
            assert!(ranges(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn sparse_mode_records_every_uncompiled_byte_without_swallowing_native_storage() {
        let mut items = vec![(7, 8, hole("a")), (12, 20, hole("b")), (24, 28, hole("c"))];
        let (members, gaps) = merge_with_gaps(&mut items, &[(4, 32)], true).unwrap();
        assert_eq!(members["a"], ["b", "c"]);
        assert_eq!(gaps["a"], [(4, 7), (8, 12), (20, 24), (28, 32)]);
        assert_eq!(items.len(), 1);
        let decls = declarations(&gaps["a"], ".abss$g00001", 1);
        assert_eq!(decls.matches("static unsigned char").count(), 3);
        assert_eq!(decls.matches("static unsigned long").count(), 3);
        let mut native = vec![(4, 8, hole("a")), (12, 20, RegionKind::UnitData("real.obj".into(), 0))];
        assert!(merge_with_gaps(&mut native, &[(4, 24)], true).is_err());
    }

    #[test]
    fn sparse_reconstruction_requires_zero_bytes_and_is_transactional() {
        let original = vec![(7, 8, hole("a")), (12, 16, hole("b"))];
        let mut items = original.clone();
        let mut retail = [0; 20];
        retail[9] = 1;
        assert!(merge_zeroed(&mut items, &[(4, 20)], &retail).is_err());
        assert_eq!(format!("{items:?}"), format!("{original:?}"));
        assert!(merge_zeroed(&mut items, &[(4, 20)], &[0; 12]).is_err());
        assert!(merge_zeroed(&mut items, &[(4, 20)], &[0; 20]).is_ok());
    }

    #[test]
    fn distributes_padding_across_all_member_modules() {
        let members = vec![
            ("sound".into(), 0xba, 0xbc),
            ("vip".into(), 0xcc, 0xd0),
            ("sound".into(), 0xdc, 0xe0),
            ("filter".into(), 0xe0, 0xe4),
            ("filter".into(), 0xf4, 0xfc),
            ("filter".into(), 0x11c, 0x120),
        ];
        let gaps = [(0xb8, 0xba), (0xbc, 0xcc), (0xd0, 0xdc), (0xe4, 0xf4), (0xfc, 0x11c)];
        let names: Vec<_> = (0..21).map(|index| format!("__wpl_padding_{index}")).collect();
        let groups = padding_by_source(&gaps, &members, &names).unwrap();
        assert_eq!(groups[0], ("vip".into(), gaps[..2].to_vec(), names[..6].to_vec()));
        assert_eq!(groups[1], ("sound".into(), gaps[2..3].to_vec(), names[6..9].to_vec()));
        assert_eq!(groups[2], ("filter".into(), gaps[3..].to_vec(), names[9..].to_vec()));
    }

    #[test]
    fn preserves_single_module_padding_and_checks_identifier_count() {
        let members = [("filter".into(), 8, 12), ("filter".into(), 16, 20)];
        let gaps = [(4, 8), (12, 16), (20, 24)];
        let groups = padding_by_source(&gaps, &members, &[]).unwrap();
        assert_eq!(groups, [("filter".into(), gaps.to_vec(), Vec::new())]);
        assert!(padding_by_source(&gaps, &members, &["__wpl_short".into()]).is_err());
        assert!(padding_by_source(&gaps, &members, &vec!["__wpl_extra".into(); 4]).is_err());
    }

    #[test]
    fn preserves_two_module_pre_and_post_padding() {
        let members = [("sound".into(), 0xba, 0xbc), ("vip".into(), 0xcc, 0xd0), ("sound".into(), 0xdc, 0xe0)];
        let gaps = [(0xb8, 0xba), (0xbc, 0xcc), (0xd0, 0xdc)];
        let names: Vec<_> = (0..9).map(|index| format!("__wpl_padding_{index}")).collect();
        let groups = padding_by_source(&gaps, &members, &names).unwrap();
        assert_eq!(groups, [
            ("vip".into(), gaps[..2].to_vec(), names[..6].to_vec()),
            ("sound".into(), gaps[2..].to_vec(), names[6..].to_vec()),
        ]);
    }
}
