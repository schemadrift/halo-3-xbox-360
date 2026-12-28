//! Place compiler-owned function statics without changing their initialization.
use std::collections::{HashMap, HashSet};
use lift_rs::tools::shell::coff::{read_coff, UNINITIALIZED};

#[derive(Clone, Debug)]
pub(super) struct Placement {
    pub native_name: String,
    pub canonical_name: String,
    pub function: String,
    pub ident: Option<String>,
    pub part: usize,
    pub segment: String,
}

pub(super) fn is_guard(name: &str) -> bool {
    name.starts_with("??_B?") || name.strip_prefix("?$S").is_some_and(|tail| {
        let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
        digits > 0 && tail[digits..].starts_with("@?")
    })
}

pub(super) fn function_scope(name: &str) -> Option<&str> {
    let tail = if let Some(tail) = name.strip_prefix("??_B?") {
        tail
    } else {
        name.split_once("@?")?.1
    };
    let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
    if digits == 0 { return None; }
    let function = tail[digits..].strip_prefix('?')?;
    let (function, _) = function.rsplit_once(if name.starts_with("??_B?") { "@5" } else { "@4" })?;
    function.starts_with('?').then_some(function)
}

pub(super) fn ident(name: &str) -> Option<&str> {
    if is_guard(name) { return None; }
    let ident = name.strip_prefix('?')?.split_once("@?")?.0;
    (!ident.is_empty() && ident.bytes().enumerate().all(|(i, c)| c == b'_' || c.is_ascii_alphabetic() || (i > 0 && c.is_ascii_digit()))).then_some(ident)
}

/// Inline and non-inline MSVC definitions spell the same per-function guard
/// differently. Resolve only a unique guard of the identical function and owner.
pub(super) fn canonical_guard(
    name: &str, owner: &str, names: &HashMap<String, i64>, owners: &HashMap<String, HashSet<String>>,
) -> Option<(String, i64)> {
    if !is_guard(name) { return None; }
    let function = function_scope(name)?;
    let mut candidates = names.iter().filter(|(candidate, _)| {
        is_guard(candidate) && function_scope(candidate) == Some(function)
            && owners.get(*candidate).is_some_and(|set| set.contains(owner))
    });
    let (candidate, &rva) = candidates.next()?;
    if candidates.next().is_some() { return None; }
    Some((candidate.clone(), rva))
}

pub(super) fn canonical_variable(
    name: &str, owner: &str, names: &HashMap<String, i64>, owners: &HashMap<String, HashSet<String>>,
) -> Option<(String, i64)> {
    let var_ident = ident(name)?;
    let function = function_scope(name)?;
    let mut candidates = names.iter().filter(|(candidate, _)| {
        !is_guard(candidate) && function_scope(candidate) == Some(function)
            && (ident(candidate) == Some(var_ident) || candidate.starts_with("?$S"))
            && owners.get(*candidate).is_some_and(|set| set.contains(owner))
    });
    let (candidate, &rva) = candidates.next()?;
    if candidates.next().is_some() { return None; }
    Some((candidate.clone(), rva))
}

/// A zero-sized public label precedes the compiler's private contribution to
/// the same subsection. It supplies map provenance, not another storage copy.
pub(super) fn marker_sections(object: &[u8], sections: &[usize]) -> Result<Vec<u8>, String> {
    let parsed = read_coff(object);
    let optional = u16::from_le_bytes(object[16..18].try_into().unwrap()) as usize;
    let mut result = object.to_vec();
    for &number in sections {
        let section = parsed.sections.get(&number).ok_or("missing private-static marker section")?;
        if section.flags & UNINITIALIZED == 0 || !section.data.is_empty() || !section.relocations.is_empty() {
            return Err("private-static marker is not relocation-free BSS".into());
        }
        let offset = 20 + optional + 40 * (number - 1) + 16;
        result[offset..offset + 4].copy_from_slice(&0u32.to_le_bytes());
    }
    Ok(result)
}

fn body_ranges(text: &str, function: &str) -> Vec<(usize, usize, usize, usize)> {
    let Some((ident, class)) = super::spelled(function) else { return Vec::new() };
    let pattern = match class {
        Some(class) => format!(r"\b{}\s*::\s*{}\s*\(", regex::escape(&class), regex::escape(&ident)),
        None => format!(r"(?:^|[^\w:~.>]){}\s*\(", regex::escape(&ident)),
    };
    let re = regex::Regex::new(&pattern).unwrap();
    let bytes = text.as_bytes();
    let code = super::in_code(bytes);
    let depths = super::depths(bytes);
    let mut ranges = Vec::new();
    for found in re.find_iter(text) {
        if !code[found.end() - 1] || depths[found.end() - 1] != 0 { continue; }
        let line = text[..found.start()].rfind('\n').map_or(0, |p| p + 1);
        if text[line..].trim_start().starts_with('#') { continue; }
        let mut at = found.end();
        let mut parens = 1;
        while at < bytes.len() && parens > 0 {
            if code[at] {
                if bytes[at] == b'(' { parens += 1; }
                if bytes[at] == b')' { parens -= 1; }
            }
            at += 1;
        }
        while at < bytes.len() && (!code[at] || !matches!(bytes[at], b'{' | b';' | b'}')) { at += 1; }
        if at == bytes.len() || bytes[at] != b'{' || depths[at] != 0 { continue; }
        let open = at;
        at += 1;
        while at < bytes.len() && depths[at + 1] > 0 { at += 1; }
        let end = (at + 1).min(bytes.len());
        let mut start = line;
        while start > 0 {
            let previous = text[..start - 1].rfind('\n').map_or(0, |p| p + 1);
            let prefix = text[previous..start - 1].trim();
            if prefix.is_empty() || prefix.ends_with([';', '}', '{']) || prefix.starts_with('#') || prefix.starts_with("//") { break; }
            start = previous;
        }
        ranges.push((start, open, at, end));
    }
    ranges
}

fn declaration(text: &str, begin: usize, end: usize, ident: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let code = super::in_code(bytes);
    let re = regex::Regex::new(&format!(r"\bstatic\b[^;{{}}]*?\b{}\b", regex::escape(ident))).ok()?;
    let mut positions = Vec::new();
    for found in re.find_iter(&text[begin..end]) {
        let start = begin + found.start();
        let name = begin + found.end() - ident.len();
        if !code[start] || !code[name] { continue; }
        let prefix = &text[start..name];
        if prefix.contains('=') { continue; }
        let mut depth = 0;
        for (at, &byte) in bytes.iter().enumerate().take(name).skip(start) {
            if code[at] {
                if byte == b'(' { depth += 1; }
                if byte == b')' { depth -= 1; }
            }
        }
        if depth == 0 { positions.push(start); }
    }
    (positions.len() == 1).then(|| positions[0])
}

pub(super) fn place(text: &str, placements: &[Placement]) -> Result<String, String> {
    let mut functions: std::collections::BTreeMap<&str, Vec<&Placement>> = std::collections::BTreeMap::new();
    for placement in placements { functions.entry(&placement.function).or_default().push(placement); }
    let mut edits: Vec<(usize, String)> = Vec::new();
    for (function, members) in functions {
        let guards: Vec<_> = members.iter().filter(|p| p.ident.is_none()).collect();
        if guards.len() != 1 { return Err(format!("{function}: expected exactly one initialization guard")); }
        let guard = guards[0];
        let variables: Vec<_> = members.iter().filter(|p| p.ident.is_some()).collect();
        if variables.is_empty() { return Err(format!("{function}: no mapped private static")); }
        let mut matches = Vec::new();
        for (start, begin, end, finish) in body_ranges(text, function) {
            let positions: Option<Vec<_>> = variables.iter().map(|p| declaration(text, begin + 1, end, p.ident.as_deref().unwrap())).collect();
            if let Some(positions) = positions { matches.push((start, finish, positions)); }
        }
        if matches.len() != 1 { return Err(format!("{function}: private-static declarations are missing or ambiguous")); }
        let (start, end, positions) = matches.pop().unwrap();
        let mut prefix = format!("#pragma bss_seg(push, \"{}\")\n", variables[0].segment);
        for variable in variables.iter().skip(1) { prefix.push_str(&format!("#pragma bss_seg(\"{}\")\n", variable.segment)); }
        prefix.push_str(&format!("#pragma bss_seg(\"{}\")\n", guard.segment));
        edits.push((start, prefix));
        edits.push((end, "\n#pragma bss_seg(pop)\n".into()));
        for (variable, position) in variables.iter().zip(positions) {
            edits.push((position, format!("__declspec(allocate(\"{}\")) ", variable.segment)));
        }
    }
    edits.sort_by_key(|(position, _)| std::cmp::Reverse(*position));
    let mut output = text.to_string();
    for (position, insertion) in edits { output.insert_str(position, &insertion); }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    const FUNCTION: &str = "?submit@@YAXPBUs_info@@@Z";
    const TAG: &str = "?tag@?1??submit@@YAXPBUs_info@@@Z@4UTag@@B";
    const PRIVATE: &str = "?$S2@?1??submit@@YAXPBUs_info@@@Z@4IA";
    const PUBLIC: &str = "??_B?1??submit@@YAXPBUs_info@@@Z@51";

    #[test]
    fn recognizes_the_same_function_without_guessing_the_guard_counter() {
        assert_eq!(function_scope(TAG), Some(FUNCTION));
        assert_eq!(function_scope(PRIVATE), Some(FUNCTION));
        assert_eq!(function_scope(PUBLIC), Some(FUNCTION));
        assert_eq!(ident(TAG), Some("tag"));
        let names = HashMap::from([(PUBLIC.to_string(), 64)]);
        let owners = HashMap::from([(PUBLIC.to_string(), HashSet::from(["owner".to_string()]))]);
        assert_eq!(canonical_guard(PRIVATE, "owner", &names, &owners), Some((PUBLIC.to_string(), 64)));
        assert!(canonical_guard(PRIVATE, "other", &names, &owners).is_none());
    }

    #[test]
    fn refuses_ambiguous_guards_and_different_function_signatures() {
        let other = "??_B?1??submit@@YAXH@Z@51".to_string();
        let names = HashMap::from([(other.clone(), 64)]);
        let owners = HashMap::from([(other, HashSet::from(["owner".to_string()]))]);
        assert!(canonical_guard(PRIVATE, "owner", &names, &owners).is_none());
        let second = "?$S1@?1??submit@@YAXPBUs_info@@@Z@4IA".to_string();
        let names = HashMap::from([(PUBLIC.to_string(), 64), (second.clone(), 80)]);
        let owners = HashMap::from([
            (PUBLIC.to_string(), HashSet::from(["owner".to_string()])),
            (second, HashSet::from(["owner".to_string()])),
        ]);
        assert!(canonical_guard(PRIVATE, "owner", &names, &owners).is_none());
    }

    fn placements() -> Vec<Placement> {
        [(TAG, Some("tag"), ".bss$g00006"), (PRIVATE, None, ".bss$g00007")].into_iter().enumerate().map(|(part, (name, ident, segment))| Placement {
            native_name: name.into(), canonical_name: name.into(), function: FUNCTION.into(), ident: ident.map(String::from), part, segment: segment.into(),
        }).collect()
    }

    #[test]
    fn leaves_the_constructor_and_static_lifetime_to_the_compiler() {
        let input = "void submit(const s_info *info) {\n    static const Tag tag(12, 3);\n    use(tag);\n}\n";
        let output = place(input, &placements()).unwrap();
        assert!(output.starts_with("#pragma bss_seg(push"));
        assert!(output.contains("__declspec(allocate(\".bss$g00006\")) static const Tag tag(12, 3);"));
        assert!(output.ends_with("#pragma bss_seg(pop)\n\n"));
        assert!(!output.contains("new "));
    }

    #[test]
    fn rejects_overloads_with_ambiguous_local_declarations() {
        let text = "void submit(int x) { static const Tag tag(12, 3); }\nvoid submit(float x) { static const Tag tag(12, 3); }\n";
        assert!(place(text, &placements()).is_err());
    }

    #[test]
    fn ignores_comments_and_preserves_surrounding_function_storage() {
        let input = "void before() {}\n\nvoid\nsubmit(const s_info *info) /* { */\n{\n    // static const Tag tag(0, 0);\n    static const Tag tag(12, 3);\n    use(tag);\n}\nvoid after() {}\n";
        let output = place(input, &placements()).unwrap();
        assert!(output.starts_with("void before() {}\n\n#pragma bss_seg(push"));
        assert!(output.ends_with("#pragma bss_seg(pop)\n\nvoid after() {}\n"));
        assert!(output.contains("// static const Tag tag(0, 0);"));
    }

    #[test]
    fn markers_remove_only_bss_storage_and_preserve_symbols() {
        use lift_rs::tools::shell::coff::{coff, Part, ALIGN_4};
        let object = coff(&[Part { name: ".bss$g00006".into(), data: Vec::new(), uninitialized: 16, flags: UNINITIALIZED | ALIGN_4, comdat: None, relocations: Vec::new(), associative: None }], &[(TAG.to_string(), 0, 0)]);
        let result = marker_sections(&object, &[1]).unwrap();
        let parsed = read_coff(&result);
        assert_eq!(parsed.sections[&1].size, 0);
        assert!(parsed.symbols.values().any(|s| s.name == TAG && s.section == 1));
    }
}
