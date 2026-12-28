//! wpl: whole-program LTCG check. Links the given records, and every function their LTCG components contain, as one
//! program under /LTCG at retail's addresses inside retail's bytes, and compares each function's bytes with
//! retail's raw: no branch, literal or pool retargeting. A record is exact here only when the linker itself places
//! every call, datum and constant where retail has them, with every function compiled once from its own source.
//!
//!     wpl [--work DIR] [--no-replica] [--out TSV] (--all | RVA...)
//!
//! How:
//! - The functions: the records, and the functions of their component lists, transitively. Each function's source
//!   is its own record's (a component's stand-in for a function that has a record is replaced by that record's
//!   source); a stand-in for a function without a record is linked outside retail's layout.
//! - Each source is prepared as ltcg prepares a component's (noinline/export marks over all the sources), with its
//!   file-scope floating constants turned into literals of retail's datums (redirect_constants), and compiled /GL.
//! - A probe link names what the program does not define; each such name is defined inside retail's blob of its
//!   section at its retail address. Code sections are cut around the record-backed functions, which /ORDER places
//!   at their retail addresses.
//! - Retail's .rdata from the first constant the functions load to its end is recreated by a /GL unit
//!   (replica_source), so LTCG lays its constants out, and forms its pool bases, as retail did.
//! - Every record-backed function is compared raw with retail.
//! - WPL_SHARED_BSS=0xVA..0xVA[,0xVA..0xVA] explicitly joins complete adjacent
//!   file-static BSS groups into one compiler subsection. Off by default; native
//!   data stays protected. The image judge still checks every byte.
//!   Sources may persist this layout with `// @shared_bss lo..hi` and explicitly
//!   allow compiler-owned zero padding with `// @shared_bss_zero_gaps`.
//! - `// @sparse_bss lo..hi` models one source's separated statics in a single
//!   compiler section. /LTCGOUT preserves C2's code; a native relink splits only
//!   its zero-filled storage into retail subsections, leaving foreign owners
//!   and their shared sections intact. Compiler offsets are checked first.
//! - `// @rdata 0xADDR pooled` on a named floating constant says it is retail's
//!   pooled literal of that value: it always reads the replica's datum at ADDR
//!   by value, which the layout check otherwise finds out with one more link.
//! - `// @rdata 0xADDR alias` on a static const 32-bit integer array verifies
//!   its initializer and gives it a typed view in the shared rdata replica.

#[path = "wpl/private_statics.rs"]
mod private_statics;

#[path = "wpl/shared_bss.rs"]
mod shared_bss;

#[path = "wpl/bss_groups.rs"]
mod bss_groups;
#[path = "wpl/sparse_bss.rs"]
mod sparse_bss;
#[path = "wpl/scalar_aliases.rs"]
mod scalar_aliases;
#[path = "wpl/array_aliases.rs"]
mod array_aliases;
#[path = "wpl/native_seh.rs"]
mod native_seh;
#[path = "wpl/unit_init.rs"]
mod unit_init;
#[path = "wpl/icf_folds.rs"]
mod icf_folds;
use lift_rs::tools::ltcg::{source, Ltcg};
use lift_rs::tools::shell::coff::{
    coff, Part, ADDR32, ALIGN_4, ALIGN_MASK, CODE, COMDAT, INITIALIZED, UNINITIALIZED,
};
use lift_rs::tools::shell::{directive_list, directives, mapped, named, warm_wine, wine_run, Env, Known, Shell, BASE, DEBUG_DIRECTORY, PDB};
use rayon::prelude::*;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

fn fail(message: &str) -> ! {
    eprintln!("wpl: {message}");
    std::process::exit(1);
}

/// Local-static manglings contain their enclosing function's identifier. Resolve
/// that identifier from the source's address, so a source rename keeps placement.
fn function_identifier_at(text: &str, rva: i64) -> Result<String, String> {
    let mut ids: BTreeSet<String> = BTreeSet::new();
    for (name, address) in directive_list(text) {
        if address == rva {
            let id = lift_rs::tools::ltcg::project::identifier(&name)
                .ok_or_else(|| format!("unsupported function symbol {name} at 0x{rva:x}"))?;
            ids.insert(id.to_string());
        }
    }
    if ids.len() != 1 {
        return Err(format!("expected one function identifier at 0x{rva:x}, found {}", ids.len()));
    }
    Ok(ids.into_iter().next().unwrap())
}

#[cfg(test)]
mod function_identifier_tests {
    use super::function_identifier_at;

    #[test]
    fn resolves_c_and_cpp_names_by_address() {
        for (symbol, expected) in [
            ("FUN_82454350", "FUN_82454350"),
            ("rasterizer_main_initialize_loading_camera_curves", "rasterizer_main_initialize_loading_camera_curves"),
            ("?initialize_curves@@YAXPAPATreal_point2d@@@Z", "initialize_curves"),
        ] {
            let text = format!("// @address 0x1234 unrelated\n// @address 0x454350 {symbol}\n");
            assert_eq!(function_identifier_at(&text, 0x454350).unwrap(), expected);
        }
    }

    #[test]
    fn rejects_missing_or_ambiguous_anchors() {
        assert!(function_identifier_at("// @address 0x1234 unrelated\n", 0x454350).is_err());
        assert!(function_identifier_at("// @address 0x454350 first\n// @address 0x454350 second\n", 0x454350).is_err());
    }
}

/// Resolve file-static storage by address, accepting both explicit source
/// directives and the historical address-encoded spelling. Names and types are
/// deliberately not part of a legacy placement anchor's identity.
fn static_data_block_at(text: &str, lo: i64, hi: i64) -> Result<(usize, usize), String> {
    let mut at: BTreeMap<i64, BTreeSet<String>> = BTreeMap::new();
    for (symbol, address) in directive_list(text) {
        if lo <= address && address < hi {
            if let Some(id) = plain_cpp_data_ident(&symbol) {
                if find_static_definition_spans(text, &[id.to_string()]).is_some() {
                    at.entry(address).or_default().insert(id.to_string());
                }
            }
        }
    }
    let encoded = regex::Regex::new(r"\b(?:PTR_)?DAT_8[0-9a-fA-F]{7}\b").unwrap();
    for name in encoded.find_iter(text).map(|m| m.as_str()) {
        if let Some(address) = dat_symbol_rva(name).filter(|a| lo <= *a && *a < hi) {
            if find_static_definition_spans(text, &[name.to_string()]).is_some() {
                at.entry(address).or_default().insert(name.to_string());
            }
        }
    }
    if at.is_empty() || at.values().any(|ids| ids.len() != 1) {
        return Err(format!("missing or ambiguous static storage in 0x{lo:x}..0x{hi:x}"));
    }
    let ids: Vec<_> = at.into_values().map(|ids| ids.into_iter().next().unwrap()).collect();
    let spans = find_static_definition_spans(text, &ids).ok_or("missing or ambiguous static definitions")?;
    Ok((spans.iter().map(|s| s.0).min().unwrap(), spans.iter().map(|s| s.1).max().unwrap()))
}

/// Segment pragmas must start on a new line even when the definition span
/// begins immediately after another declaration's semicolon.
fn wrap_static_data_block_at(text: &str, lo: i64, hi: i64, segment: &str, index: usize, prefix: &str, suffix: &str) -> Result<String, String> {
    let (start, end) = static_data_block_at(text, lo, hi)?;
    Ok(format!("{}\n#pragma bss_seg(\"{segment}$g{index:05}\")\n{}{}{}{}", &text[..start], prefix, &text[start..end], suffix, &text[end..]))
}

#[cfg(test)]
mod static_address_tests {
    use super::{static_data_block_at, wrap_static_data_block_at};

    #[test]
    fn resolves_legacy_and_renamed_storage_without_type_or_name_anchors() {
        for (directive, id) in [("", "DAT_828c4290"), ("// @address 0x8c4290 saved_angles\n", "saved_angles")] {
            let text = format!("{directive}static angles_type {id};\nvoid f() {{ use({id}); }}\n");
            let (lo, hi) = static_data_block_at(&text, 0x8c4260, 0x8c4298).unwrap();
            assert_eq!(text[lo..hi].trim(), format!("static angles_type {id};"));
        }
    }

    #[test]
    fn segment_pragmas_keep_their_own_line_after_a_preceding_declaration() {
        let text = "extern \"C\" {\nextern char table[];\n// @address 0x10 saved\nstatic bool saved;\n}\n";
        let wrapped = wrap_static_data_block_at(text, 16, 32, ".abss", 1,
            "", "\n#pragma bss_seg(\".wplb\")").unwrap();
        assert!(wrapped.contains("\n#pragma bss_seg(\".abss$g00001\")\n"));
        assert!(!wrapped.contains(";#pragma"));
        assert!(wrapped.contains("static bool saved;\n#pragma bss_seg(\".wplb\")"));
    }

    #[test]
    fn ignores_foreign_storage_and_rejects_missing_or_ambiguous_addresses() {
        assert!(static_data_block_at("static int unrelated;", 16, 32).is_err());
        let text = "// @address 0x10 first\nstatic int first;\n// @address 0x10 second\nstatic int second;\n";
        assert!(static_data_block_at(text, 16, 32).is_err());
        let text = "// @address 0x10 first\nstatic int first;\n// @address 0x20 foreign\nstatic int foreign;\n";
        let (lo, hi) = static_data_block_at(text, 16, 32).unwrap();
        assert_eq!(text[lo..hi].trim(), "static int first;");
    }
}

/// Resolve a file-static datum by its address directive. Legacy sources encode
/// the address in DAT_<VA>; use that spelling only when no directive names it.
fn static_data_identifier_at(text: &str, rva: i64) -> Result<String, String> {
    let mut ids = BTreeSet::new();
    for (name, address) in directive_list(text) {
        if address == rva {
            let id = plain_cpp_data_ident(&name)
                .ok_or_else(|| format!("unsupported data symbol {name} at 0x{rva:x}"))?;
            ids.insert(id.to_string());
        }
    }
    if ids.is_empty() {
        ids.insert(format!("DAT_{:08x}", rva + BASE));
    }
    if ids.len() != 1 {
        return Err(format!("expected one data identifier at 0x{rva:x}, found {}", ids.len()));
    }
    let id = ids.into_iter().next().unwrap();
    if find_static_definition_spans(text, &[id.clone()]).is_none() {
        return Err(format!("expected a file-static definition of {id} at 0x{rva:x}"));
    }
    Ok(id)
}

/// Keep a compiler-owned group in one subsection, including its original source
/// order and intervening address directives, without depending on its names/types.
fn wrap_static_data_group(text: &str, ids: &[String], before: &str, after: &str) -> Result<String, String> {
    let spans = find_static_definition_spans(text, ids)
        .filter(|spans| !spans.is_empty())
        .ok_or_else(|| format!("failed to find static data group {ids:?}"))?;
    let lo = spans.first().unwrap().0;
    let hi = spans.last().unwrap().1;
    let mut result = text.to_string();
    result.replace_range(lo..hi, &format!("{before}{}\n{after}", &text[lo..hi]));
    Ok(result)
}

#[cfg(test)]
mod static_data_anchor_tests {
    use super::{plain_cpp_data_ident, static_data_identifier_at, wrap_static_data_group};

    #[test]
    fn resolves_legacy_and_renamed_data_by_address() {
        for (directive, id) in [
            ("", "DAT_8272c4f8"),
            ("// @address 0x72c4f8 caches\n", "caches"),
            ("// @address 0x72c4f8 ?caches@@3PAUCACHE_DETAILS@ROCKALL_FRONT_END@@A\n", "caches"),
        ] {
            let text = format!("{directive}static ROCKALL_FRONT_END::CACHE_DETAILS {id}[] = {{ {{4, 0, 32, 512}} }};\n");
            assert_eq!(static_data_identifier_at(&text, 0x72c4f8).unwrap(), id);
            let compiled = format!("?{id}@@3PAUCACHE_DETAILS@ROCKALL_FRONT_END@@A");
            assert_eq!(plain_cpp_data_ident(&compiled), Some(id));
        }
        // Address directives override a legacy-looking spelling in the same source.
        let text = "// @address 0x72c4f8 renamed\nstatic int renamed[] = {1};\nstatic int DAT_8272c4f8[] = {2};\n";
        assert_eq!(static_data_identifier_at(text, 0x72c4f8).unwrap(), "renamed");
    }

    #[test]
    fn rejects_missing_ambiguous_or_nonstatic_data() {
        for text in [
            "",
            "// @address 0x72c4f8 first\n// @address 0x72c4f8 second\nstatic int first, second;\n",
            "// @address 0x72c4f8 missing\nstatic int DAT_8272c4f8[] = {1};\n",
            "// @address 0x72c4f8 caches\nextern int caches[];\n",
            "// @address 0x72c4f8 caches\nint caches[] = {1};\n",
        ] {
            assert!(static_data_identifier_at(text, 0x72c4f8).is_err(), "{text}");
        }
    }

    #[test]
    fn wraps_resolved_definitions_preserving_source_order_and_neighbors() {
        let text = "static int outside = 7;\n// @address 0x1004 second\nstatic int second[] = {2};\n// @address 0x1000 first\nstatic int first[] = {1};\nstatic int after = 9;\n";
        let ids = [0x1000, 0x1004].map(|rva| static_data_identifier_at(text, rva).unwrap());
        let placed = wrap_static_data_group(text, &ids, "#pragma data_seg(\".data$g00007\")\n", "END").unwrap();
        assert_eq!(placed, "static int outside = 7;\n// @address 0x1004 second\n#pragma data_seg(\".data$g00007\")\nstatic int second[] = {2};\n// @address 0x1000 first\nstatic int first[] = {1};\nEND\nstatic int after = 9;\n");
        assert!(wrap_static_data_group(text, &["missing".into()], "BEGIN", "END").is_err());
        assert!(wrap_static_data_group(text, &[], "BEGIN", "END").is_err());
    }
}

/// Move a function-local static by its compiler symbol. The source may define
/// its template in a header or in the owning unit. All prepared /GL sources
/// have an explicit BSS segment, so changing its CIL section ID is size-neutral.
fn move_cil_static(bytes: &mut [u8], symbol: &str, section: &str) -> Result<(), String> {
    let section_name = format!("{section}\0");
    let ids: Vec<_> = bytes.windows(section_name.len()).enumerate()
        .filter(|(i, w)| *i >= 3 && bytes[*i - 3] == 9 && *w == section_name.as_bytes())
        .map(|(i, _)| [bytes[i - 2], bytes[i - 1]]).collect();
    if ids.len() != 1 { return Err(format!("expected one CIL section {section}, found {}", ids.len())); }
    let needle = format!("{symbol}\0");
    let positions: Vec<_> = bytes.windows(needle.len()).enumerate()
        .filter(|(_, w)| *w == needle.as_bytes()).map(|(i, _)| i + needle.len()).collect();
    if positions.len() != 1 { return Err(format!("expected one CIL static {symbol}, found {}", positions.len())); }
    let tail = positions[0];
    // CIL variable: type, extent, storage flags, segment kind, segment ID.
    // Reject a different record shape instead of searching nearby arbitrary bytes.
    let record = bytes.get(tail..tail + 11).ok_or("truncated CIL static")?;
    if record[0] != 0x86 || record[3] != 2 || !matches!(record[4], 1 | 4) || record[5] != 4
        || !matches!(record[7], 2 | 3) || record[10] != 0 {
        return Err(format!("unsupported CIL static record for {symbol}: {record:02x?}"));
    }
    bytes[tail + 8..tail + 10].copy_from_slice(&ids[0]);
    Ok(())
}

#[cfg(test)]
mod cil_static_tests {
    use super::move_cil_static;

    fn object(storage: u8) -> Vec<u8> {
        let mut bytes = b"\x09\x42\x09.abss$g00001\0\x03\0\0\0\0\0?constant@?1??export_real\0".to_vec();
        bytes.extend_from_slice(&[0x86, 5, 0, 2, storage, 4, 0x20, 3, 0x31, 9, 0, 1, 0]);
        bytes
    }

    #[test]
    fn changes_only_section_id_for_const_and_writable_statics() {
        for storage in [1, 4] {
            let original = object(storage);
            let mut patched = original.clone();
            move_cil_static(&mut patched, "?constant@?1??export_real", ".abss$g00001").unwrap();
            let changed: Vec<_> = original.iter().zip(&patched).enumerate()
                .filter(|(_, (a, b))| a != b).map(|(i, _)| i).collect();
            assert_eq!(changed, vec![patched.len() - 5]);
            assert_eq!(patched[patched.len() - 5], 0x42);
        }
    }

    #[test]
    fn rejects_missing_ambiguous_or_malformed_records_without_mutation() {
        let good = object(1);
        let mut duplicate = good.clone();
        duplicate.extend_from_slice(&good);
        let mut malformed = good.clone();
        let at = malformed.len() - 6;
        malformed[at] = 1; // A default segment has no two-byte section ID.
        for (mut bytes, symbol, section) in [
            (good.clone(), "absent", ".abss$g00001"),
            (good, "?constant@?1??export_real", "absent"),
            (duplicate, "?constant@?1??export_real", ".abss$g00001"),
            (malformed, "?constant@?1??export_real", ".abss$g00001"),
        ] {
            let original = bytes.clone();
            assert!(move_cil_static(&mut bytes, symbol, section).is_err());
            assert_eq!(bytes, original);
        }
    }
}

/// Relinks replace the matcher so completed passes do not retain image-sized
/// allocations while the next pass runs inside the same memory-capped scope.
fn reexec(command: &mut std::process::Command) -> ! {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let error = command.exec();
        fail(&format!("re-exec: {error}"));
    }
    #[cfg(not(unix))]
    {
        let status = command.status().unwrap_or_else(|e| fail(&format!("re-exec: {e}")));
        std::process::exit(status.code().unwrap_or(1));
    }
}

fn windows(p: &Path) -> String {
    format!("Z:{}", p.to_string_lossy().replace('/', "\\"))
}

/// When the name table assigns a record's old name to another RVA, prefer this RVA's current
/// binding. Otherwise retain the record's existing placement and native-alias behavior.
fn preferred_placed_symbol<'a>(recorded: &'a str, current: Option<&'a str>, reassigned: bool, defined: &HashSet<String>, aliases: &'a HashMap<String, String>) -> &'a str {
    for name in current.filter(|_| reassigned).into_iter().chain(std::iter::once(recorded)) {
        if let Some(target) = aliases.get(name).filter(|t| defined.contains(t.as_str())) {
            return target;
        }
        if defined.contains(name) {
            return name;
        }
    }
    recorded
}

/// A function name as source text spells its definition: (identifier, class) from a decorated name
/// (`?m@C@@...` -> m, C; `??0C@@...` -> C, C; `??1C@@...` -> ~C, C), else (name, None).
fn spelled(name: &str) -> Option<(String, Option<String>)> {
    let Some(rest) = name.strip_prefix('?') else { return Some((name.to_string(), None)) };
    let parts: Vec<&str> = rest.split('@').collect();
    let (ident, class) = if let Some(c) = rest.strip_prefix("?0") {
        let c = c.split('@').next()?;
        (c.to_string(), c.to_string())
    } else if let Some(c) = rest.strip_prefix("?1") {
        let c = c.split('@').next()?;
        (format!("~{c}"), c.to_string())
    } else if rest.starts_with('?') {
        return None;
    } else {
        (parts.first()?.to_string(), parts.get(1)?.to_string())
    };
    let plain = |s: &str| !s.is_empty() && s.trim_start_matches('~').chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !plain(&ident) {
        return None;
    }
    Some((ident, if plain(&class) { Some(class) } else { None }))
}

/// Brace depth at each byte of a source (comments, strings and character literals skipped: depth carried over).
fn depths(text: &[u8]) -> Vec<i32> {
    let mut out = vec![0; text.len() + 1];
    let (mut depth, mut i) = (0i32, 0usize);
    while i < text.len() {
        out[i] = depth;
        match text[i] {
            b'/' if text.get(i + 1) == Some(&b'/') => {
                while i < text.len() && text[i] != b'\n' {
                    out[i] = depth;
                    i += 1;
                }
                continue;
            }
            b'/' if text.get(i + 1) == Some(&b'*') => {
                while i + 1 < text.len() && !(text[i] == b'*' && text[i + 1] == b'/') {
                    out[i] = depth;
                    i += 1;
                }
                out[i] = depth;
                i += 1;
            }
            q @ (b'"' | b'\'') => {
                out[i] = depth;
                i += 1;
                while i < text.len() && text[i] != q {
                    out[i] = depth;
                    if text[i] == b'\\' {
                        i += 1;
                        if i < text.len() {
                            out[i] = depth;
                        }
                    }
                    i += 1;
                }
                if i < text.len() {
                    out[i] = depth;
                }
            }
            b'{' => depth += 1,
            b'}' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    out[text.len()] = depth;
    out
}

/// Whether each byte of a source is code (not inside a comment, string or character literal).
fn in_code(text: &[u8]) -> Vec<bool> {
    let mut out = vec![true; text.len() + 1];
    let mut i = 0usize;
    while i < text.len() {
        if text[i] == b'/' && text.get(i + 1) == Some(&b'/') {
            while i < text.len() && text[i] != b'\n' {
                out[i] = false;
                i += 1;
            }
            continue;
        }
        if text[i] == b'/' && text.get(i + 1) == Some(&b'*') {
            while i + 1 < text.len() && !(text[i] == b'*' && text[i + 1] == b'/') {
                out[i] = false;
                i += 1;
            }
            out[i] = false;
            if i + 1 < text.len() {
                out[i + 1] = false;
            }
            i += 2;
            continue;
        }
        if text[i] == b'"' || text[i] == b'\'' {
            let q = text[i];
            out[i] = false;
            i += 1;
            while i < text.len() && text[i] != q {
                out[i] = false;
                if text[i] == b'\\' {
                    i += 1;
                    if i < text.len() {
                        out[i] = false;
                    }
                }
                i += 1;
            }
            if i < text.len() {
                out[i] = false;
            }
        }
        i += 1;
    }
    out
}

/// strict: a placed function the unit defines `static` (file-local, e.g. both `animation_task_submit` definitions,
/// 0x382850 in biped_ground_motor_program.obj and 0x3954f8 in motor_tasks_common.obj) has no public name.
/// /ORDER cannot place it (LNK4037 "does not exist; ignored", the map lists it
/// under "CIL library" with no object), /INCLUDE cannot keep it, and another unit's function of the same decorated
/// name takes its tag (lane-fun82-b: 0x382850 linked motor_tasks_common's 12 bytes). In the unit's own prepared text it
/// gets external linkage under a name of its own, `<name>_wpl<rva>`: `static` comes off its namespace-scope
/// declarations and the name is renamed in the unit's code and in its `// @address` lines (not in string or character
/// literals, not after `.`, `->` or `X::`). Its tag, the probe map and the final link then name it alone; the tree's
/// source keeps the `static`. Returns the text and (old name, new name, rva) for each function so renamed.
fn externalize_statics(text: &str, rvas: &[i64]) -> (String, Vec<(String, String, i64)>) {
    use std::sync::LazyLock;
    static STATIC: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"(?m)^static\b").unwrap());
    static INLINE: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"\b(?:inline|__inline|__forceinline)\b").unwrap());
    static IDENT: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"[A-Za-z_]\w*").unwrap());
    let mut text = text.to_string();
    let mut renamed: Vec<(String, String, i64)> = Vec::new();
    for (name, rva) in directive_list(&text) {
        if !rvas.contains(&rva) {
            continue;
        }
        // (a free function: `?name@@Y...` or a plain C name)
        let ident = match name.strip_prefix('?') {
            Some(rest) => match rest.split_once("@@") {
                Some((i, tail)) if tail.starts_with('Y') && !i.contains('@') && !i.starts_with('?') => i.to_string(),
                _ => continue,
            },
            None => name.clone(),
        };
        if !IDENT.find(&ident).is_some_and(|m| m.start() == 0 && m.end() == ident.len()) || renamed.iter().any(|(o, _, _)| *o == ident) {
            continue;
        }
        let bytes = text.as_bytes();
        let code = in_code(bytes);
        let mut depth = vec![0i32; bytes.len() + 1];
        let mut d = 0i32;
        for (i, &b) in bytes.iter().enumerate() {
            depth[i] = d;
            if code[i] {
                match b {
                    b'{' => d += 1,
                    b'}' => d -= 1,
                    _ => {}
                }
            }
        }
        // the namespace-scope `static` declarations of it (the keyword's range), and whether one is its definition
        let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(&ident))).unwrap();
        let mut cuts: Vec<(usize, usize)> = Vec::new();
        let mut defined = false;
        for m in STATIC.find_iter(&text) {
            if !code[m.start()] || depth[m.start()] != 0 {
                continue;
            }
            // (the statement's first `;`, `=`, `{` or `}` ends the search: `static T name(` before it, the name
            // followed by its parameter list; `static __declspec(noinline) T name(` too)
            let stop = text[m.end()..].find([';', '=', '{', '}']).map_or(text.len(), |p| m.end() + p);
            let Some(paren) = word
                .find_iter(&text[m.end()..stop])
                .map(|w| m.end() + w.end())
                .find_map(|e| text[e..stop].trim_start().starts_with('(').then(|| e + text[e..].find('(').unwrap()))
            else {
                continue;
            };
            let span = &text[m.end()..paren];
            if span.contains('"') || INLINE.is_match(span) {
                continue;
            }
            // (after its parameter list: `{` defines it, `;` declares it)
            let mut level = 0i32;
            let mut close = None;
            for (i, &b) in bytes.iter().enumerate().skip(paren) {
                if !code[i] {
                    continue;
                }
                match b {
                    b'(' => level += 1,
                    b')' => {
                        level -= 1;
                        if level == 0 {
                            close = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let Some(close) = close else { continue };
            let next = (close + 1..bytes.len()).find(|&i| code[i] && !bytes[i].is_ascii_whitespace()).map(|i| bytes[i]);
            match next {
                Some(b'{') => defined = true,
                Some(b';') => {}
                _ => continue,
            }
            let end = m.end() + text[m.end()..].len() - text[m.end()..].trim_start_matches([' ', '\t']).len();
            cuts.push((m.start(), end));
        }
        if !defined {
            continue;
        }
        let new = format!("{ident}_wpl{rva:x}");
        let tag_lines: Vec<(usize, usize)> = {
            let mut v = Vec::new();
            let mut at = 0;
            for line in text.split_inclusive('\n') {
                if line.trim_start().starts_with("// @address") {
                    v.push((at, at + line.len()));
                }
                at += line.len();
            }
            v
        };
        let mut edits: Vec<(usize, usize, String)> = cuts.into_iter().map(|(a, b)| (a, b, String::new())).collect();
        for m in word.find_iter(&text) {
            let a = m.start();
            let in_tag = tag_lines.iter().any(|&(lo, hi)| lo <= a && a < hi);
            if !code[a] && !in_tag {
                continue;
            }
            let before = text[..a].trim_end_matches([' ', '\t']);
            let member = before.ends_with('.') || before.ends_with("->") || (before.ends_with("::") && before[..before.len() - 2].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_' || c == '>'));
            if member && !in_tag {
                continue;
            }
            edits.push((a, m.end(), new.clone()));
        }
        edits.sort_by_key(|e| e.0);
        let mut out = String::with_capacity(text.len() + 64);
        let mut last = 0;
        for (a, b, with) in edits {
            out.push_str(&text[last..a]);
            out.push_str(&with);
            last = b;
        }
        out.push_str(&text[last..]);
        text = out;
        renamed.push((ident, new, rva));
    }
    (text, renamed)
}

/// The tables wpl writes for later tools (link.tsv, placed-alternates.tsv, data-folds.tsv, opaque-call-sites.tsv)
/// with each file-local function's link name `<name>_wpl<rva>` given back as the unit's own `<name>` (census, symaudit,
/// nameaudit and symfix match a row's demangled name to the unit's definition). `names`: (link name, unit's name).
fn restore_file_local(text: &str, names: &[(String, String)]) -> String {
    let mut text = text.to_string();
    for (new, old) in names {
        let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(new))).unwrap();
        text = word.replace_all(&text, regex::NoExpand(old)).into_owned();
    }
    text
}


/// (w1d: C keywords before `(` are statements, not calls or definitions: `if (...) {` read as a definition of `if`
/// made every call in every if/for/while block of a source "called" by every record of it, 0x494598)
const W1_KEYWORDS: &[&str] = &["if", "for", "while", "switch", "return", "sizeof", "do", "else", "case", "catch", "throw", "__alignof"];

/// walls1: the bodies of the definitions of `ident` at the given candidate start positions in `text`.
fn w1_definition_bodies_at(text: &[u8], code: &[bool], id_len: usize, positions: &[usize]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut min_i = 0usize;
    for &i in positions {
        if i < min_i {
            continue;
        }
        let mut j = i + id_len;
        while j < text.len() && text[j].is_ascii_whitespace() {
            j += 1;
        }
        if j >= text.len() || text[j] != b'(' {
            continue;
        }
        // the parameter list
        let mut depth = 0i32;
        let mut k = j;
        while k < text.len() {
            if code[k] {
                if text[k] == b'(' {
                    depth += 1;
                } else if text[k] == b')' {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                } else if text[k] == b';' || text[k] == b'{' || text[k] == b'}' {
                    break;
                }
            }
            k += 1;
        }
        if k >= text.len() || text[k] != b')' {
            continue;
        }
        // qualifiers, an exception specification, comments, a constructor's initializers, up to `{`; a `;`, `,`,
        // operator or anything else ends it (a declaration or a call)
        let mut m = k + 1;
        let mut ok = false;
        let mut inits = false;
        while m < text.len() {
            if !code[m] || text[m].is_ascii_whitespace() {
                m += 1;
                continue;
            }
            if text[m] == b'{' {
                ok = true;
                break;
            }
            if inits {
                if text[m] == b';' || text[m] == b'}' {
                    break;
                }
                m += 1;
                continue;
            }
            if text[m] == b':' && text.get(m + 1) != Some(&b':') {
                inits = true;
                m += 1;
                continue;
            }
            let rest = &text[m..];
            if rest.starts_with(b"const") || rest.starts_with(b"volatile") {
                m += if rest.starts_with(b"const") { 5 } else { 8 };
                continue;
            }
            if rest.starts_with(b"throw") {
                let mut d = 0i32;
                m += 5;
                while m < text.len() {
                    if text[m] == b'(' {
                        d += 1;
                    } else if text[m] == b')' {
                        d -= 1;
                        if d == 0 {
                            m += 1;
                            break;
                        }
                    }
                    m += 1;
                }
                continue;
            }
            break;
        }
        if !ok {
            continue;
        }
        let start = m;
        let mut d = 0i32;
        let mut e = m;
        while e < text.len() {
            if code[e] {
                if text[e] == b'{' {
                    d += 1;
                } else if text[e] == b'}' {
                    d -= 1;
                    if d == 0 {
                        break;
                    }
                }
            }
            e += 1;
        }
        out.push((start, e.min(text.len())));
        min_i = e.max(i + 1);
    }
    out
}

/// walls1: pre-indexes all word tokens and definition-body callees in `text` in a single scan.
fn w1_source_calls(text: &str) -> (HashSet<String>, HashMap<String, Vec<String>>) {
    let bytes = text.as_bytes();
    let code = in_code(bytes);
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut words: HashSet<String> = HashSet::new();
    let mut candidates: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if word(bytes[i]) {
            let start = i;
            while i < bytes.len() && word(bytes[i]) {
                i += 1;
            }
            let w = &text[start..i];
            words.insert(w.to_string());
            if code[start] && !W1_KEYWORDS.contains(&w) {
                let mut b = start;
                while b > 0 && bytes[b - 1].is_ascii_whitespace() {
                    b -= 1;
                }
                let through = b > 0 && (bytes[b - 1] == b'.' || (b > 1 && bytes[b - 1] == b'>' && bytes[b - 2] == b'-'));
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if !through && j < bytes.len() && bytes[j] == b'(' {
                    candidates.entry(w).or_default().push(start);
                }
            }
        } else {
            i += 1;
        }
    }
    let mut def_called: HashMap<String, Vec<String>> = HashMap::new();
    for (ident, positions) in candidates {
        let bodies = w1_definition_bodies_at(bytes, &code, ident.len(), &positions);
        if !bodies.is_empty() {
            let mut set = HashSet::new();
            for sp in bodies {
                set.extend(w1_called(bytes, &code, sp));
            }
            if !set.is_empty() {
                def_called.insert(ident.to_string(), set.into_iter().collect());
            }
        }
    }
    (words, def_called)
}

/// walls1: the identifiers a byte range calls (`name(`, a member's `x.name(` / `p->name(` included).
fn w1_called(text: &[u8], code: &[bool], span: (usize, usize)) -> HashSet<String> {
    let mut out = HashSet::new();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut i = span.0;
    while i < span.1 {
        if code[i] && (text[i].is_ascii_alphabetic() || text[i] == b'_') && (i == 0 || !word(text[i - 1])) {
            let s = i;
            while i < span.1 && word(text[i]) {
                i += 1;
            }
            let mut j = i;
            while j < span.1 && text[j].is_ascii_whitespace() {
                j += 1;
            }
            let w = String::from_utf8_lossy(&text[s..i]).into_owned();
            if j < span.1 && text[j] == b'(' && !W1_KEYWORDS.contains(&w.as_str()) {
                out.insert(w);
            }
            continue;
        }
        i += 1;
    }
    out
}
/// Whether each byte of a source is code inside a function body (a block whose `{` follows a parameter list's `)`,
/// optionally `const`, or lies inside such a block): where a name is used, not declared.
fn in_body(text: &[u8]) -> Vec<bool> {
    let code = in_code(text);
    let mut out = vec![false; text.len() + 1];
    let mut stack: Vec<bool> = Vec::new();
    for i in 0..text.len() {
        if code[i] && text[i] == b'{' {
            let mut j = i;
            while j > 0 && text[j - 1].is_ascii_whitespace() {
                j -= 1;
            }
            if j >= 5 && &text[j - 5..j] == b"const" {
                j -= 5;
                while j > 0 && text[j - 1].is_ascii_whitespace() {
                    j -= 1;
                }
            }
            let parent = stack.last().copied().unwrap_or(false);
            stack.push(parent || (j > 0 && text[j - 1] == b')'));
        } else if code[i] && text[i] == b'}' {
            stack.pop();
        }
        out[i] = code[i] && stack.last().copied().unwrap_or(false);
    }
    out
}

/// A source's datums it marks `// @data 0x<va> NAME [SIZE]` (the unit owns NAME, retail's at va): each file-scope
/// definition of NAME becomes `extern` (its references reach retail's address) plus a copy `NAME_wpldef_<va>` that
/// holds the source's initial bytes, compared with retail's after the link. Returns the text and (va, name, size).
fn split_data_definitions(text: &str) -> (String, Vec<(i64, String, Option<i64>)>) {
    use std::sync::LazyLock;
    static DATA: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"(?m)^\s*//\s*@data\s+(0x[0-9a-fA-F]+)\s+(\S+)(?:\s+(\d+))?").unwrap());
    let mut out = text.to_string();
    let mut found = Vec::new();
    for m in DATA.captures_iter(text) {
        let va = i64::from_str_radix(m[1].trim_start_matches("0x"), 16).unwrap_or(0);
        let name = m[2].to_string();
        let size = m.get(3).and_then(|s| s.as_str().parse().ok());
        let bytes = out.as_bytes().to_vec();
        let depth = depths(&bytes);
        let code = in_code(&bytes);
        let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(&name))).unwrap();
        // the definition: NAME at file scope, in code, in a statement that is no extern declaration or function
        let Some((start, end, at)) = word.find_iter(&out).find_map(|w| {
            if depth[w.start()] != 0 || !code[w.start()] {
                return None;
            }
            let start = bytes[..w.start()].iter().rposition(|&c| c == b';' || c == b'}' || c == b'{').map_or(0, |p| p + 1);
            let start = start + bytes[start..].iter().position(|c| !c.is_ascii_whitespace()).unwrap_or(0);
            let mut end = w.end();
            while end < bytes.len() && !(bytes[end] == b';' && depth[end] == 0 && code[end]) {
                end += 1;
            }
            let head = &out[start..w.start()];
            let after = out[w.end()..end].trim_start();
            let head_code: String = head.lines().filter(|l| !l.trim_start().starts_with("//") && !l.trim_start().starts_with('#')).collect::<Vec<_>>().join("\n");
            (end < bytes.len() && !regex::Regex::new(r"\bextern\b").unwrap().is_match(&head_code) && !after.starts_with('(')).then_some((start, end, w.start()))
        }) else {
            continue;
        };
        let statement = &out[start..end];
        // the declaration: no initializer, no `static`
        let local = at - start;
        let init = statement[local..].find('=').map(|k| local + k);
        let declared = &statement[..init.unwrap_or(statement.len())];
        let declared = regex::Regex::new(r"\bstatic\s+").unwrap().replace_all(declared, "");
        let copy = format!("{}{}_wpldef_{:x}{}", &statement[..local], name, va, &statement[local + name.len()..]);
        let replacement = format!("extern {};\n{};", declared.trim_end(), copy);
        out = format!("{}{}{}", &out[..start], replacement, &out[end + 1..]);
        found.push((va, name, size));
    }
    (out, found)
}

/// The source without its file-scope definition of `name` (a function another source of the program owns): a free
/// function's body becomes a `;` (its declaration stays), a member's out-of-class definition goes. None when the
/// source has no such definition.

/// The definitions of NAMES (decorated or plain, as the map lists them) in a source, each inside
/// `#pragma code_seg(push, ".wplt")` .. `(pop)`: functions an earlier link left past retail's .text end (a copy of
/// another program function, an out-of-line inline member) go after the image instead, where they moved BINK and every
/// Bink function with it (WPL_TAIL). A member defined inside its class is wrapped there. Returns the text and how
/// many were wrapped.
fn wrap_named_definitions(text: &str, names: &[&str]) -> (String, usize) {
    let mut out = text.to_string();
    let mut count = 0;
    for name in names {
        let Some((ident, class)) = spelled(name) else { continue };
        let patterns: Vec<(String, bool)> = match &class {
            Some(c) => vec![(format!(r"\b{}\s*::\s*{}\s*\(", regex::escape(c), regex::escape(&ident)), false), (format!(r"(?:^|[^\w:~.>])({})\s*\(", regex::escape(&ident)), true)],
            None => vec![(format!(r"(?:^|[^\w:~.>])({})\s*\(", regex::escape(&ident)), false)],
        };
        'pattern: for (pattern, inside) in patterns {
            let Ok(re) = regex::Regex::new(&pattern) else { continue };
            let bytes = out.as_bytes().to_vec();
            let depth = depths(&bytes);
            let code = in_code(&bytes);
            for m in re.find_iter(&out) {
                if (depth[m.start()] != 0) != inside || !code[m.end() - 1] {
                    continue;
                }
                let line_start = out[..m.start()].rfind('\n').map_or(0, |p| p + 1);
                if out[line_start..].trim_start().starts_with('#') {
                    continue;
                }
                let mut i = m.end();
                let mut parens = 1;
                while i < bytes.len() && parens > 0 {
                    match bytes[i] {
                        b'(' => parens += 1,
                        b')' => parens -= 1,
                        _ => {}
                    }
                    i += 1;
                }
                let close = i;
                while i < bytes.len() && bytes[i] != b'{' && bytes[i] != b';' && bytes[i] != b'}' {
                    i += 1;
                }
                if i >= bytes.len() || bytes[i] != b'{' || depth[i] != depth[m.start()] || out[close..i].contains('#') {
                    continue;
                }
                let base = depth[i];
                let mut end = i + 1;
                while end < bytes.len() && depth[end + 1] > base {
                    end += 1;
                }
                let end = (end + 1).min(bytes.len());
                let mut start = line_start;
                while start > 0 {
                    let prev_start = out[..start - 1].rfind('\n').map_or(0, |p| p + 1);
                    let prev = out[prev_start..start - 1].trim();
                    if prev.is_empty() || prev.ends_with(';') || prev.ends_with('}') || prev.ends_with('{') || prev.ends_with(':') || prev.ends_with("*/") || prev.starts_with('#') || prev.starts_with("//") {
                        break;
                    }
                    start = prev_start;
                }
                // (a body that does not end its line: the pop goes on a line of its own after it)
                out = format!("{}#pragma code_seg(push, \".wplt\")\n{}\n#pragma code_seg(pop)\n{}", &out[..start], &out[start..end], &out[end..]);
                count += 1;
                break 'pattern;
            }
        }
    }
    (out, count)
}

/// An object of only undefined externals, in this order: the linker resolves imports in the order it meets their
/// symbols, so the import address table (.idata$5, at .rdata's start) comes out in retail's order (WPL_IMPORTS).
fn undefined_object(names: &[String]) -> Vec<u8> {
    let mut data = coff(&[], &[]);
    let rd = |d: &[u8], o: usize| u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]);
    let (table, count) = (rd(&data, 8) as usize, rd(&data, 12));
    let strings_at = table + 18 * count as usize;
    let mut strings = data[strings_at..].to_vec();
    let mut records = Vec::new();
    for name in names {
        let raw = name.as_bytes();
        if raw.len() <= 8 {
            let mut f = raw.to_vec();
            f.resize(8, 0);
            records.extend(f);
        } else {
            records.extend_from_slice(&[0, 0, 0, 0]);
            records.extend_from_slice(&(strings.len() as u32).to_le_bytes());
            strings.extend_from_slice(raw);
            strings.push(0);
        }
        records.extend_from_slice(&0u32.to_le_bytes());
        records.extend_from_slice(&0i16.to_le_bytes());
        records.extend_from_slice(&0u16.to_le_bytes());
        records.push(2);
        records.push(0);
    }
    let n = strings.len() as u32;
    strings[0..4].copy_from_slice(&n.to_le_bytes());
    data[12..16].copy_from_slice(&(count + names.len() as u32).to_le_bytes());
    data.truncate(strings_at);
    data.extend(records);
    data.extend(strings);
    data
}

/// The bytes at .rdata's start that are the linker's own, not retail's .rdata blob: its 0x20-byte debug directory, or
/// with real imports (WPL_IMPORTS) the import address table it builds there (retail's IAT, data directory 12, rounded
/// to 16: 0x4c0 for 0x4b8)
fn rdata_skip(pe: &[u8]) -> i64 {
    if std::env::var("WPL_IMPORTS").is_err() {
        return DEBUG_DIRECTORY;
    }
    let e = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
    let iat = u32::from_le_bytes(pe[e + 24 + 96 + 8 * 12 + 4..e + 24 + 96 + 8 * 12 + 8].try_into().unwrap()) as i64;
    (iat + 0xF) & !0xF
}

/// A .pdata object: retail's entries (8 bytes each: begin address, packed lengths) with an ADDR32 relocation on each
/// begin word against the function's symbol, so the linker knows them as entries of those functions and orders
/// them with the compiled functions' own, as retail's link did (WPL_IMPORTS; docs/PLAN-clean-decomp.md).
fn pdata_object(data: &[u8], targets: &[String], flags: u32) -> Vec<u8> {
    let mut strings: Vec<u8> = vec![0, 0, 0, 0];
    let name_field = |strings: &mut Vec<u8>, name: &str| -> Vec<u8> {
        let raw = name.as_bytes();
        if raw.len() <= 8 {
            let mut f = raw.to_vec();
            f.resize(8, 0);
            return f;
        }
        let offset = strings.len() as u32;
        strings.extend_from_slice(raw);
        strings.push(0);
        let mut f = vec![0, 0, 0, 0];
        f.extend_from_slice(&offset.to_le_bytes());
        f
    };
    // the begin words zeroed: the relocation adds the symbol's address to them
    let mut body = data.to_vec();
    for k in 0..targets.len() {
        body[8 * k..8 * k + 4].copy_from_slice(&[0, 0, 0, 0]);
    }
    let header_size = 20 + 40;
    let relocations_at = header_size + body.len();
    let mut out = Vec::new();
    out.extend_from_slice(&0x1F2u16.to_le_bytes());
    out.extend_from_slice(&1u16.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    let table_at = relocations_at + 10 * targets.len();
    out.extend_from_slice(&(table_at as u32).to_le_bytes());
    out.extend_from_slice(&((targets.len() + 1) as u32).to_le_bytes());
    out.extend_from_slice(&[0, 0, 0, 0]);
    // the section header
    let mut header = b".pdata\0\0".to_vec();
    for v in [0u32, 0, body.len() as u32, header_size as u32, relocations_at as u32, 0] {
        header.extend_from_slice(&v.to_le_bytes());
    }
    header.extend_from_slice(&(targets.len() as u16).to_le_bytes());
    header.extend_from_slice(&0u16.to_le_bytes());
    header.extend_from_slice(&flags.to_le_bytes());
    out.extend(header);
    out.extend(body);
    // relocations: IMAGE_REL_PPC_ADDR32 (2) at each entry's begin word, symbol k (0-based in the table)
    for k in 0..targets.len() {
        out.extend_from_slice(&((8 * k) as u32).to_le_bytes());
        out.extend_from_slice(&(k as u32).to_le_bytes());
        out.extend_from_slice(&2u16.to_le_bytes());
    }
    // symbols: the targets, undefined externals; then @comp.id
    for t in targets {
        out.extend(name_field(&mut strings, t));
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0i16.to_le_bytes());
        out.extend_from_slice(&0x20u16.to_le_bytes());
        out.push(2);
        out.push(0);
    }
    out.extend(name_field(&mut strings, "@comp.id"));
    out.extend_from_slice(&((110u32 << 16) | 6130).to_le_bytes());
    out.extend_from_slice(&(-1i16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.push(3);
    out.push(0);
    let n = strings.len() as u32;
    strings[0..4].copy_from_slice(&n.to_le_bytes());
    out.extend(strings);
    out
}

fn verify_real_at(pe: &[u8], rva: i64, hex: &str) -> bool {
    if rva < 0 {
        return false;
    }
    let at = rva as usize;
    match hex.len() {
        8 => rva % 4 == 0 && at + 4 <= pe.len() && u32::from_str_radix(hex, 16).ok() == Some(u32::from_be_bytes(pe[at..at + 4].try_into().unwrap())),
        16 => rva % 8 == 0 && at + 8 <= pe.len() && u64::from_str_radix(hex, 16).ok() == Some(u64::from_be_bytes(pe[at..at + 8].try_into().unwrap())),
        _ => false,
    }
}

fn verify_string_at(pe: &[u8], rva: i64, sym: &str, bytes: &[u8]) -> Option<i64> {
    if rva < 0 {
        return None;
    }
    let rest = sym.strip_prefix("??_C@_0").or_else(|| sym.strip_prefix("??_C@_1"))?;
    let first = *rest.as_bytes().first()?;
    let len = if first.is_ascii_digit() {
        (first - b'0') as usize + 1
    } else {
        let end = rest.find('@')?;
        if end == 0 || !rest[..end].bytes().all(|c| (b'A'..=b'P').contains(&c)) {
            return None;
        }
        rest[..end].bytes().fold(0usize, |v, c| v * 16 + (c - b'A') as usize)
    };
    let at = rva as usize;
    (len > 0 && len <= bytes.len() && at + len <= pe.len() && pe[at..at + len] == bytes[..len]).then_some(len as i64)
}

fn dat_symbol_rva(sym: &str) -> Option<i64> {
    let base = sym.strip_prefix('?').and_then(|s| s.split('@').next()).unwrap_or(sym);
    let hex = base.strip_prefix("DAT_").or_else(|| base.strip_prefix("PTR_DAT_"))?;
    if hex.len() != 8 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    let va = i64::from_str_radix(hex, 16).ok()?;
    (va >= BASE).then_some(va - BASE)
}

fn inject_splice_rdata(src: &str, text: &str) -> String {
    if src.ends_with("tu/blamlibxbox/real_math.cpp") {
        let proj_re = regex::Regex::new(
            r"(?s)extern[ \t]+const[ \t]+short[ \t]+global_projection3d_mappings\b.*?extern[ \t]+const[ \t]+short[ \t]+global_projection3d_inverse_mappings\b[^;]*;",
        )
        .unwrap();
        if text.contains("// @rdata 0x8203aa90..0x8203ab30") {
            let Some(m) = proj_re.find(text) else {
                fail(&format!("{src}: splice @rdata projection3d anchor did not match"));
            };
            let proj_block = m.as_str().to_string();
            let stripped = format!("{}{}", &text[..m.start()], &text[m.end()..]);
            return stripped
                .replacen("// @rdata 0x8203aa90..0x8203ab30", "// @rdata 0x8203aa90..0x8203ab78", 1)
                .replacen("// @rdata-end", &format!("extern \"C++\" {{\n{proj_block}\n}}\n// @rdata-end"), 1);
        }
    }
    if text.contains("@rdata") {
        return text.to_string();
    }
    let spec: Option<(&str, &str, &str)> = if src.ends_with("tu/networkinglibxbox/logic_matchmaking_desirability.cpp") {
        Some((r"(?m)^[ \t]*(?:extern[ \t]+)?const[ \t]+long[ \t]+logic_matchmaking_desirability_skill_level_bounds\b[^;]*;", "0x82025b54", "0x82025b5c"))
    } else if src.ends_with("tu/networkinglibxbox/life_cycle_manager.cpp") {
        Some((r#"(?m)^[ \t]*extern[ \t]+"C"[ \t]+const[ \t]+long[ \t]+life_cycle_manager_skill_bounds\b[^;]*;"#, "0x820266f4", "0x820266fc"))
    } else if src.ends_with("tu/blamlibxbox/animation_compute_orientations.cpp") {
        Some((r"(?s)static[ \t]+const[ \t]+__vector4[ \t]+DAT_8202a8e0\b.*?static[ \t]+const[ \t]+__vector4[ \t]+DAT_8202a9e0\b[^;]*;", "0x8202a8e0", "0x8202a9f0"))
    } else if src.ends_with("tu/blamlibxbox/game_engine.cpp") {
        Some((r"(?s)static[ \t]+const[ \t]+float[ \t]+k_garbage_collect_item_time\b.*?static[ \t]+const[ \t]+float[ \t]+k_garbage_collect_garbage_timeout\b[^;]*;", "0x82035ccc", "0x82035cf4"))
    } else if src.ends_with("tu/blamlibxbox/sound_manager.cpp") {
        Some((r#"(?s)static[ \t]+const[ \t]+real_decibel[ \t]+k_sound_manager_zero_gain_db\b.*?(?:static|extern(?:[ \t]+"C")?)[ \t]+const[ \t]+real_decibel[ \t]+k_sound_manager_minimum_gain_db\b[^;]*;"#, "0x8203aa54", "0x8203aa5c"))
    } else if src.ends_with("tu/graphicslibxbox/rasterizer_geometry.cpp") {
        Some((r"(?s)(?:__declspec[ \t]*\([ \t]*align[ \t]*\([ \t]*\d+[ \t]*\)[ \t]*\)[ \t]*)?static[ \t]+const[ \t]+unsigned[ \t]+long[ \t]+DAT_82024f14\b.*?static[ \t]+const[ \t]+long[ \t]+DAT_82024f38\b[^;]*;", "0x82024f14", "0x82024f80"))
    } else {
        None
    };
    let Some((pat, lo, hi)) = spec else {
        return text.to_string();
    };
    let re = regex::Regex::new(pat).unwrap();
    let Some(m) = re.find(text) else {
        fail(&format!("{src}: splice @rdata anchor did not match"));
    };
    format!("{}// @rdata {lo}..{hi}\n{}\n// @rdata-end{}", &text[..m.start()], m.as_str(), &text[m.end()..])
}

fn is_fn_local_static_sym(sym: &str) -> bool {
    let b = sym.as_bytes();
    for i in 0..b.len().saturating_sub(4) {
        if b[i] == b'@' && b[i + 1] == b'?' {
            if b[i + 2].is_ascii_digit() && b[i + 3] == b'?' {
                return true;
            }
            let mut j = i + 2;
            while j < b.len() && (b'A'..=b'P').contains(&b[j]) {
                j += 1;
            }
            if j > i + 2 && j + 2 < b.len() && b[j] == b'@' && b[j + 1] == b'?' && b[j + 2] == b'?' {
                return true;
            }
        }
    }
    false
}

fn plain_cpp_data_ident(sym: &str) -> Option<&str> {
    if !sym.starts_with('?') {
        return (!sym.is_empty() && !sym.starts_with('.') && !sym.starts_with('$')).then_some(sym);
    }
    sym.strip_prefix('?')
        .and_then(|r| r.split_once("@@3").or_else(|| r.split_once("@@4")))
        .map(|(n, _)| n)
        .filter(|n| !n.is_empty() && !n.contains('@') && !n.starts_with('?'))
}

fn externalize_data_definition(text: &str, sym: &str) -> Option<String> {
    if is_fn_local_static_sym(sym) || sym.starts_with("??_") {
        return None;
    }
    let (ident, class_opt): (String, Option<String>) = if let Some(rest) = sym.strip_prefix('?') {
        let (lhs, _) = rest.split_once("@@")?;
        if let Some((id, scope)) = lhs.split_once('@') {
            let cls = scope.split('@').next()?.strip_prefix("?$").unwrap_or_else(|| scope.split('@').next().unwrap());
            (id.to_string(), Some(cls.to_string()))
        } else {
            (lhs.to_string(), None)
        }
    } else {
        (sym.to_string(), None)
    };
    if ident.is_empty() {
        return None;
    }
    let bytes = text.as_bytes();
    let depth = depths(bytes);
    let code = in_code(bytes);
    let is_extern_c_block = |at: usize| -> bool {
        if depth[at] != 1 {
            return false;
        }
        let Some(open) = (0..at).rev().find(|&p| bytes[p] == b'{' && depth[p] == 0 && code[p]) else { return false };
        let mut from = open.saturating_sub(80);
        while !text.is_char_boundary(from) {
            from -= 1;
        }
        regex::Regex::new(r#"extern\s+"C"\s*$"#).unwrap().is_match(&text[from..open])
    };
    if let Some(cls) = class_opt {
        let pat = format!(r"\b{}\s*(?:<[^;{{}}]*>\s*)?::\s*{}\b", regex::escape(&cls), regex::escape(&ident));
        let re = regex::Regex::new(&pat).ok()?;
        for m in re.find_iter(text) {
            if depth[m.start()] != 0 || !code[m.start()] {
                continue;
            }
            let d = 0i32;
            let mut semi = m.end();
            while semi < bytes.len() && !(code[semi] && depth[semi] == d && bytes[semi] == b';') {
                if code[semi] && depth[semi] == d && bytes[semi] == b'{' {
                    break;
                }
                semi += 1;
            }
            if semi < bytes.len() && bytes[semi] == b'{' {
                // Might be `= { ... };` initializer: check if `=` preceded `{`
                let between = &text[m.end()..semi];
                if !between.contains('=') {
                    continue;
                }
                while semi < bytes.len() && !(code[semi] && depth[semi] == d && bytes[semi] == b';') {
                    semi += 1;
                }
            }
            if semi >= bytes.len() || bytes[semi] != b';' {
                continue;
            }
            if sym.contains("@@Y") && regex::Regex::new(r"^\s*\(").unwrap().is_match(&text[m.end()..semi]) {
                continue;
            }
            let mut st = m.start();
            while st > 0 {
                let p = st - 1;
                if code[p] && ((depth[p] == 0 && bytes[p] == b';') || (depth[p] == 1 && bytes[p] == b'}')) {
                    break;
                }
                if bytes[p] == b'\n' {
                    let prev_start = text[..p].rfind('\n').map_or(0, |q| q + 1);
                    let prev_trim = text[prev_start..p].trim();
                    if prev_trim.starts_with('#') || prev_trim.starts_with("//") || prev_trim.is_empty() || prev_trim.ends_with("*/") {
                        break;
                    }
                }
                st -= 1;
            }
            return Some(format!("{}{}", &text[..st], &text[semi + 1..]));
        }
        return None;
    }
    let re = regex::Regex::new(&format!(r"\b{}\b", regex::escape(&ident))).ok()?;
    let decl_end_re = regex::Regex::new(&format!(r"\b{}\s*(?:\[[^\]]*\]\s*|\)\s*\([^()]*\)\s*)*$", regex::escape(&ident))).ok()?;
    let fn_call_re = regex::Regex::new(&format!(r"\b{}\s*\(", regex::escape(&ident))).ok()?;
    for m in re.find_iter(text) {
        let d = depth[m.start()];
        if !code[m.start()] || !(d == 0 || is_extern_c_block(m.start())) {
            continue;
        }
        let line_start = text[..m.start()].rfind('\n').map_or(0, |p| p + 1);
        if text[line_start..].trim_start().starts_with('#') {
            continue;
        }
        let mut st = m.start();
        while st > 0 {
            let p = st - 1;
            if code[p] && ((depth[p] == d && bytes[p] == b';') || (depth[p] == d + 1 && bytes[p] == b'}') || (depth[p] < d && bytes[p] == b'{')) {
                break;
            }
            if bytes[p] == b'\n' {
                let prev_start = text[..p].rfind('\n').map_or(0, |q| q + 1);
                let prev_trim = text[prev_start..p].trim();
                if prev_trim.starts_with('#') || prev_trim.starts_with("//") || prev_trim.is_empty() || prev_trim.ends_with("*/") {
                    break;
                }
            }
            st -= 1;
        }
        let mut semi = m.end();
        let mut eq_pos: Option<usize> = None;
        let mut aborted = false;
        while semi < bytes.len() {
            if code[semi] && depth[semi] == d {
                if bytes[semi] == b'=' && eq_pos.is_none() {
                    eq_pos = Some(semi);
                } else if bytes[semi] == b';' {
                    break;
                } else if bytes[semi] == b'{' && eq_pos.is_none() {
                    aborted = true;
                    break;
                }
            }
            semi += 1;
        }
        if aborted || semi >= bytes.len() || bytes[semi] != b';' {
            continue;
        }
        // Ensure there wasn't an earlier `=` before `m.start()` in `[st, m.start())`
        if (st..m.start()).any(|k| code[k] && depth[k] == d && bytes[k] == b'=') {
            continue;
        }
        let is_ctor_init = eq_pos.is_none() && {
            let tail = text[m.end()..semi].trim();
            let prefix = text[st..m.start()].trim();
            tail.starts_with('(')
                && tail.ends_with(')')
                && !prefix.is_empty()
                && !prefix.starts_with("typedef ")
                && !prefix.starts_with("return ")
                && !prefix.starts_with("extern ")
                && prefix.chars().last().is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '*' | '&' | '>'))
                && {
                    let mut pdepth = 0i32;
                    let mut single_group = true;
                    for (idx, b) in tail.bytes().enumerate() {
                        if b == b'(' {
                            pdepth += 1;
                        } else if b == b')' {
                            pdepth -= 1;
                            if pdepth == 0 && idx + 1 != tail.len() {
                                single_group = false;
                                break;
                            }
                        }
                    }
                    single_group && pdepth == 0
                }
        };
        let lhs_end = if is_ctor_init { m.end() } else { eq_pos.unwrap_or(semi) };
        let lhs_raw = &text[st..lhs_end];
        let lhs = lhs_raw.trim();
        if (!is_ctor_init && fn_call_re.is_match(lhs)) || !decl_end_re.is_match(lhs) {
            continue;
        }
        if lhs.starts_with("typedef ") || lhs.starts_with("return ") {
            continue;
        }
        // Skip statements that are ALREADY pure extern declarations (without an initializer)
        if eq_pos.is_none() && !is_ctor_init && (lhs.starts_with("extern ") || lhs.contains(" extern ")) {
            continue;
        }
        let leading_ws_len = lhs_raw.len() - lhs_raw.trim_start().len();
        let leading_ws = &lhs_raw[..leading_ws_len];
        let static_kw = regex::Regex::new(r"\bstatic\s+").unwrap();
        // Keep an external scalar constant's initializer visible to LTCG. The
        // native unit_data object is linked first and supplies the definition
        // at retail's address under /FORCE:MULTIPLE. Retaining the source
        // declaration preserves LTCG's knowledge without changing its linkage.
        let const_scalar = regex::Regex::new(&format!(
            r#"^extern\s+(?:"C"\s+)?const\s+(?:float|double)\s+{}$"#,
            regex::escape(&ident)
        )).unwrap();
        let literal_initializer = regex::Regex::new(
            r"^=\s*[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?[fFlL]?\s*$"
        ).unwrap();
        if eq_pos.is_some() && const_scalar.is_match(lhs) && literal_initializer.is_match(&text[lhs_end..semi]) {
            return Some(text.to_string());
        }
        let new_decl = if lhs.starts_with("extern ") {
            format!("{leading_ws}{lhs};")
        } else if static_kw.is_match(lhs) {
            let stripped = static_kw.replace(lhs, "");
            format!("{leading_ws}extern {};", stripped.trim_start())
        } else {
            format!("{leading_ws}extern {lhs};")
        };
        return Some(format!("{}{}{}", &text[..st], new_decl, &text[semi + 1..]));
    }
    None
}

fn find_static_definition_spans(text: &str, idents: &[String]) -> Option<Vec<(usize, usize)>> {
    find_bss_definition_spans(text, idents, false)
}

fn find_bss_definition_spans(text: &str, idents: &[String], allow_external: bool) -> Option<Vec<(usize, usize)>> {
    let bytes = text.as_bytes();
    let depth = depths(bytes);
    let code = in_code(bytes);
    let is_extern_c_block = |at: usize| -> bool {
        if depth[at] != 1 {
            return false;
        }
        let Some(open) = (0..at).rev().find(|&p| bytes[p] == b'{' && depth[p] == 0 && code[p]) else { return false };
        let mut from = open.saturating_sub(80);
        while !text.is_char_boundary(from) {
            from -= 1;
        }
        regex::Regex::new(r#"extern\s+"C"\s*$"#).unwrap().is_match(&text[from..open])
    };
    let static_kw = regex::Regex::new(r"\bstatic\b").unwrap();
    let extern_kw = regex::Regex::new(r"\bextern\b").unwrap();
    let mut spans: Vec<(usize, usize)> = Vec::new();
    for ident in idents {
        if ident.is_empty() {
            return None;
        }
        let re = regex::Regex::new(&format!(r"\b{}\b", regex::escape(ident))).ok()?;
        let decl_re = regex::Regex::new(&format!(r"\b{}\s*(?:\[[^\]]*\]\s*|\)\s*\([^()]*\)\s*)*(?:,|$)", regex::escape(ident))).ok()?;
        let fn_call_re = regex::Regex::new(&format!(r"\b{}\s*\(", regex::escape(ident))).ok()?;
        let mut found: Option<(usize, usize)> = None;
        for m in re.find_iter(text) {
            let d = depth[m.start()];
            if !code[m.start()] || !(d == 0 || is_extern_c_block(m.start())) {
                continue;
            }
            let line_start = text[..m.start()].rfind('\n').map_or(0, |p| p + 1);
            if text[line_start..].trim_start().starts_with('#') {
                continue;
            }
            let mut st = m.start();
            while st > 0 {
                let p = st - 1;
                if code[p] && ((depth[p] == d && bytes[p] == b';') || (depth[p] == d + 1 && bytes[p] == b'}') || (depth[p] < d && bytes[p] == b'{')) {
                    break;
                }
                if bytes[p] == b'\n' {
                    let prev_start = text[..p].rfind('\n').map_or(0, |q| q + 1);
                    let prev_trim = text[prev_start..p].trim();
                    if prev_trim.starts_with('#') || prev_trim.starts_with("//") || prev_trim.is_empty() || prev_trim.ends_with("*/") {
                        break;
                    }
                }
                st -= 1;
            }
            let mut semi = m.end();
            let mut eq_pos: Option<usize> = None;
            let mut aborted = false;
            while semi < bytes.len() {
                if code[semi] && depth[semi] == d {
                    if bytes[semi] == b'=' && eq_pos.is_none() {
                        eq_pos = Some(semi);
                    } else if bytes[semi] == b';' {
                        break;
                    } else if bytes[semi] == b'{' && eq_pos.is_none() {
                        aborted = true;
                        break;
                    }
                }
                semi += 1;
            }
            if aborted || semi >= bytes.len() || bytes[semi] != b';' {
                continue;
            }
            let decl_start = (st..m.start())
                .rev()
                .find(|&k| code[k] && depth[k] == d && bytes[k] == b',')
                .map_or(st, |k| k + 1);
            if (decl_start..m.start()).any(|k| code[k] && depth[k] == d && bytes[k] == b'=') {
                continue;
            }
            let lhs_end = eq_pos.unwrap_or(semi);
            let decl_lhs = text[decl_start..lhs_end].trim();
            let head_lhs = text[st..m.end()].trim();
            if fn_call_re.is_match(decl_lhs) || !decl_re.is_match(decl_lhs) {
                continue;
            }
            if head_lhs.starts_with("typedef ") || head_lhs.starts_with("return ") {
                continue;
            }
            if (!allow_external && !static_kw.is_match(head_lhs)) || extern_kw.is_match(head_lhs) {
                continue;
            }
            found = Some((st, semi + 1));
            break;
        }
        spans.push(found?);
    }
    spans.sort_by_key(|&(st, end)| (st, end));
    spans.dedup();
    for w in spans.windows(2) {
        if w[0].1 > w[1].0 {
            return None;
        }
    }
    Some(spans)
}

// c1xx's name-table hash (104d3ece), folded to the 1024-bucket scope table.
// Unique increasing buckets preserve declaration offsets in a shared data segment.
fn static_bss_name_bucket(name: &str) -> u32 {
    let mut hash = 0xb170_a1bfu32;
    let mut chunks = name.as_bytes().chunks_exact(4);
    for bytes in &mut chunks {
        hash = hash.wrapping_add(u32::from_le_bytes(bytes.try_into().unwrap())).wrapping_mul(0x401);
        hash ^= hash >> 6;
    }
    for &byte in chunks.remainder() {
        hash = hash.wrapping_add(byte as i8 as i32 as u32).wrapping_mul(0x401);
        hash ^= hash >> 6;
    }
    hash = hash.wrapping_mul(0x0019_660d).wrapping_add(0x3c6e_f35f);
    (hash ^ (hash >> 16)) & 1023
}

fn ordered_static_bss_aliases(idents: &[String], keep_idx: usize) -> Option<String> {
    if idents.len() >= 1024 {
        return None;
    }
    let step = 64usize.min(1024 / (idents.len() + 1));
    let mut aliases = String::new();
    for (index, ident) in idents.iter().enumerate() {
        let bucket = ((index + 1) * step) as u32;
        let name = (0..1_000_000)
            .map(|suffix| format!("__wpl_bss_{keep_idx}_{index}_{suffix}"))
            .find(|name| static_bss_name_bucket(name) == bucket)?;
        aliases.push_str(&format!("#define {ident} {name}\n"));
    }
    Some(aliases)
}

#[cfg(test)]
mod static_bss_tests {
    use super::{externalize_data_definition, ordered_static_bss_aliases, static_bss_name_bucket};

    #[test]
    fn colocated_c_linkage_bss_view_keeps_its_type_and_public_reference() {
        let source = "struct view { char data[72]; };\nextern \"C\" {\nstatic view DAT_82806460[4];\n}\nbool read() { return DAT_82806460[0].data[0] != 0; }\n";
        let external = externalize_data_definition(source, "DAT_82806460").unwrap();
        assert!(external.contains("extern \"C\" {\nextern view DAT_82806460[4];"));
        assert!(!external.contains("static view"));
        assert!(external.contains("bool read() { return DAT_82806460[0].data[0] != 0; }"));
    }

    #[test]
    fn scope_buckets_match_xdk6130_native_coff_order() {
        // Observed order of equally sized statics retained by a pointer table.
        let names = [
            ("__wpl_p15519", 0),
            ("__wpl_p15189", 0),
            ("DAT_82825d7c", 100),
            ("DAT_82825d88", 210),
            ("DAT_82825d48", 293),
            ("DAT_82825548", 298),
            ("DAT_82825d50", 320),
            ("DAT_82825d60", 604),
            ("DAT_82825D78", 638),
            ("DAT_8282553c", 673),
        ];
        for (name, bucket) in names {
            assert_eq!(static_bss_name_bucket(name), bucket, "{name}");
        }
    }

    #[test]
    fn aliases_have_unique_buckets_in_requested_order() {
        let idents = ["first", "middle", "last"].map(str::to_owned);
        let aliases = ordered_static_bss_aliases(&idents, 37).unwrap();
        let mut previous = 0;
        for (line, ident) in aliases.lines().zip(idents) {
            let words: Vec<_> = line.split_whitespace().collect();
            assert_eq!(words[0], "#define");
            assert_eq!(words[1], ident);
            let bucket = static_bss_name_bucket(words[2]);
            assert!(bucket > previous);
            previous = bucket;
        }
    }
}

fn escape_static_bss(text: &str, idents: &[(String, i64)]) -> bool {
    let mut requested = std::env::var("WPL_SHARED_BSS_ESCAPE").unwrap_or_default();
    for line in text.lines().map(str::trim) {
        if let Some(names) = line.strip_prefix("// @bss_escape ") {
            requested.push(','); requested.push_str(names);
        }
    }
    requested.split(',').any(|name| idents.iter().any(|(id, _)| id == name.trim()))
}

fn wrap_static_bss_definitions(text: &str, idents_with_sz: &[(String, i64)], seg_name: &str, pre_pad: i64, keep_idx: usize, force_keep: bool, order_statics: bool) -> Option<String> {
    if idents_with_sz.is_empty() {
        return Some(text.to_string());
    }
    let idents: Vec<String> = idents_with_sz.iter().map(|(id, _)| id.clone()).collect();
    let spans = find_bss_definition_spans(text, &idents, true)?;
    let private_idents: Vec<String> = idents.iter()
        .filter(|id| find_static_definition_spans(text, &[(*id).clone()]).is_some())
        .cloned().collect();
    let public: Vec<_> = idents_with_sz.iter().filter(|(id, _)| !private_idents.contains(id)).collect();
    let prefix_idents = if public.is_empty() { Vec::new() } else {
        if public.len() != 1 || public[0].0 != idents[0] || pre_pad != 0 { return None; }
        shared_bss::prefix_idents(keep_idx, public[0].1)?
    };
    let mut suffix = String::new();
    if pre_pad > 0 || idents_with_sz.len() >= 2 || force_keep {
        let mut keep_elems: Vec<String> = Vec::new();
        // Public prefixes retain their ABI through the native marker. Taking
        // their address here would add a new /LTCG escape and change callees'
        // alias summaries; only the compiler-owned private bytes need rooting.
        for id in private_idents.iter().rev() {
            if !text.contains(&format!("::{id}")) || text.contains(&format!("::{id};")) {
                keep_elems.push(format!("(void *)&{id}"));
            }
        }
        keep_elems.extend(prefix_idents.iter().rev().map(|id| format!("(void *)&{id}")));
        if pre_pad == 8 {
            keep_elems.push("__wpl_p15519".to_string());
            keep_elems.push("__wpl_p15189".to_string());
            suffix.push_str(&format!(
                "#pragma bss_seg(\"{seg_name}\")\nstatic unsigned char __wpl_p15189[4];\nstatic unsigned char __wpl_p15519[4];\n#pragma bss_seg(\".wplb\")\n"
            ));
        } else if pre_pad == 4 {
            keep_elems.push("__wpl_p15519".to_string());
            suffix.push_str(&format!(
                "#pragma bss_seg(\"{seg_name}\")\nstatic unsigned char __wpl_p15519[4];\n#pragma bss_seg(\".wplb\")\n"
            ));
        }
        if !keep_elems.is_empty() {
            let n = keep_elems.len();
            let refs = keep_elems.join(", ");
            suffix.push_str(&format!(
                "#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_pre_bss_{keep_idx}[{n}] = {{ {refs} }};\n#pragma data_seg()\n"
            ));
        }
    }
    let mut out = text.to_string();
    let last_span_idx = spans.len() - 1;
    for (idx, &(st, end)) in spans.iter().enumerate().rev() {
        let lead_nl = if st > 0 && out.as_bytes()[st - 1] != b'\n' { "\n" } else { "" };
        let decl = out[st..end].trim_start_matches(['\r', '\n']);
        let tail = if idx == last_span_idx { suffix.as_str() } else { "" };
        let is_private = private_idents.iter().any(|id| {
            find_static_definition_spans(text, &[id.clone()])
                .is_some_and(|parts| parts.contains(&(st, end)))
        });
        let wrapped = if is_private {
            format!("{lead_nl}#pragma bss_seg(\"{seg_name}\")\n{decl}\n#pragma bss_seg(\".wplb\")\n{tail}")
        } else {
            let external = externalize_data_definition(decl, &public[0].0)?;
            let storage: String = prefix_idents.iter().map(|id| format!("static unsigned char {id};\n")).collect();
            format!("{lead_nl}{external}\n#pragma bss_seg(\"{seg_name}\")\n{storage}#pragma bss_seg(\".wplb\")\n{tail}")
        };
        out.replace_range(st..end, &wrapped);
    }
    if order_statics || !prefix_idents.is_empty() {
        // Public names are part of the cross-TU ABI and cannot be hash-renamed.
        let ordered: Vec<_> = prefix_idents.iter().chain(private_idents.iter()).cloned().collect();
        out.insert_str(0, &ordered_static_bss_aliases(&ordered, keep_idx)?);
    }
    Some(out)
}

fn wrap_static_data_definitions(text: &str, idents: &[String], seg_name: &str, pre_bytes: &[u8], keep_idx: usize) -> Option<String> {
    if idents.is_empty() {
        return Some(text.to_string());
    }
    let spans = find_static_definition_spans(text, idents)?;
    let mut out = text.to_string();
    for (idx, &(st, end)) in spans.iter().enumerate().rev() {
        let lead_nl = if st > 0 && out.as_bytes()[st - 1] != b'\n' { "\n" } else { "" };
        let decl = out[st..end].trim_start_matches(['\r', '\n']);
        let pre_decl = if idx == 0 && !pre_bytes.is_empty() {
            let blist: Vec<String> = pre_bytes.iter().map(|b| b.to_string()).collect();
            format!(
                "static unsigned char __wpl_dpre_{keep_idx}[{}] = {{ {} }};\n",
                pre_bytes.len(),
                blist.join(", ")
            )
        } else {
            String::new()
        };
        let keep_decl = if idx + 1 == spans.len() {
            // Native functions outside CIL can still write these statics.
            let mut refs: Vec<String> = idents.iter().rev().map(|id| format!("(void *)&{id}")).collect();
            if !pre_bytes.is_empty() { refs.push(format!("__wpl_dpre_{keep_idx}")); }
            format!("extern \"C\" void *__wpl_keep_pre_data_{keep_idx}[{}] = {{ {} }};\n", refs.len(), refs.join(", "))
        } else {
            String::new()
        };
        let wrapped = format!("{lead_nl}#pragma data_seg(\"{seg_name}\")\n{pre_decl}{decl}\n#pragma data_seg(\".wplw\")\n{keep_decl}");
        out.replace_range(st..end, &wrapped);
    }
    Some(out)
}

fn static_narrow_data_size(text: &str, ident: &str) -> Option<usize> {
    let spans = find_static_definition_spans(text, &[ident.to_string()])?;
    let &(st, end) = spans.first()?;
    let stmt = text[st..end].trim();
    let lhs = stmt.split('=').next()?.trim_end_matches(';').trim();
    if lhs.contains('*') || lhs.contains('&') || lhs.contains('(') {
        return None;
    }
    let (base_lhs, elem_count) = if let Some((b, arr)) = lhs.split_once('[') {
        let count_str = arr.strip_suffix(']')?.trim();
        let n = if let Some(h) = count_str.strip_prefix("0x").or_else(|| count_str.strip_prefix("0X")) {
            usize::from_str_radix(h, 16).ok()?
        } else {
            count_str.parse::<usize>().ok()?
        };
        (b.trim(), n)
    } else {
        (lhs, 1)
    };
    let ty_words: Vec<&str> = base_lhs
        .strip_suffix(ident)?
        .split_whitespace()
        .filter(|&w| !matches!(w, "static" | "const" | "volatile"))
        .collect();
    let elem_sz: usize = match ty_words.as_slice() {
        ["bool"] | ["char"] | ["unsigned", "char"] | ["signed", "char"] | ["__int8"] | ["unsigned", "__int8"] => 1,
        ["short"]
        | ["unsigned", "short"]
        | ["signed", "short"]
        | ["short", "int"]
        | ["unsigned", "short", "int"]
        | ["signed", "short", "int"]
        | ["wchar_t"]
        | ["__int16"]
        | ["unsigned", "__int16"] => 2,
        ["int"]
        | ["unsigned"]
        | ["unsigned", "int"]
        | ["signed", "int"]
        | ["long"]
        | ["unsigned", "long"]
        | ["signed", "long"]
        | ["long", "int"]
        | ["unsigned", "long", "int"]
        | ["float"]
        | ["__int32"]
        | ["unsigned", "__int32"] => 4,
        _ => return None,
    };
    elem_sz.checked_mul(elem_count).filter(|&n| n > 0)
}

fn unit_datum_narrow_size(text: &str, sym: &str) -> Option<usize> {
    if let Some(rest) = sym.strip_prefix('?') {
        if let Some((_, ty)) = rest
            .split_once("@@3")
            .or_else(|| rest.split_once("@@2"))
            .or_else(|| rest.split_once("@@4"))
        {
            match ty {
                "_NA" | "_NB" | "_NC" | "_ND" | "CA" | "CB" | "DA" | "DB" | "EA" | "EB" => return Some(1),
                "FA" | "FB" | "GA" | "GB" | "_WA" | "_WB" => return Some(2),
                _ => {}
            }
        }
    }
    let ident = plain_cpp_data_ident(sym)?;
    if let Some(sz) = static_narrow_data_size(text, ident) {
        return Some(sz);
    }
    let bytes = text.as_bytes();
    let depth = depths(bytes);
    let code = in_code(bytes);
    let is_extern_c_block = |at: usize| -> bool {
        if depth[at] != 1 {
            return false;
        }
        let Some(open) = (0..at).rev().find(|&p| bytes[p] == b'{' && depth[p] == 0 && code[p]) else { return false };
        let mut from = open.saturating_sub(80);
        while !text.is_char_boundary(from) {
            from -= 1;
        }
        regex::Regex::new(r#"extern\s+"C"\s*$"#).unwrap().is_match(&text[from..open])
    };
    let re = regex::Regex::new(&format!(r"\b{}\b", regex::escape(ident))).ok()?;
    for m in re.find_iter(text) {
        let d = depth[m.start()];
        if !code[m.start()] || !(d == 0 || is_extern_c_block(m.start())) {
            continue;
        }
        let line_start = text[..m.start()].rfind('\n').map_or(0, |p| p + 1);
        if text[line_start..].trim_start().starts_with('#') {
            continue;
        }
        let mut st = m.start();
        while st > 0 {
            let p = st - 1;
            if code[p] && ((depth[p] == d && bytes[p] == b';') || (depth[p] == d + 1 && bytes[p] == b'}') || (depth[p] < d && bytes[p] == b'{')) {
                break;
            }
            if bytes[p] == b'\n' {
                let prev_start = text[..p].rfind('\n').map_or(0, |q| q + 1);
                let prev_trim = text[prev_start..p].trim();
                if prev_trim.starts_with('#') || prev_trim.starts_with("//") || prev_trim.is_empty() || prev_trim.ends_with("*/") {
                    break;
                }
            }
            st -= 1;
        }
        let mut semi = m.end();
        let mut eq_pos: Option<usize> = None;
        while semi < bytes.len() {
            if code[semi] && depth[semi] == d {
                if bytes[semi] == b'=' && eq_pos.is_none() {
                    eq_pos = Some(semi);
                } else if bytes[semi] == b';' || (bytes[semi] == b'{' && eq_pos.is_none()) {
                    break;
                }
            }
            semi += 1;
        }
        let Some(eq) = eq_pos.filter(|_| semi < bytes.len() && bytes[semi] == b';') else { continue };
        if (st..m.start()).any(|k| code[k] && depth[k] == d && bytes[k] == b'=') {
            continue;
        }
        let lhs = text[st..eq].trim();
        if lhs.contains('*') || lhs.contains('&') || lhs.contains('(') {
            continue;
        }
        let (base_lhs, elem_count) = if let Some((b, arr)) = lhs.split_once('[') {
            let count_str = arr.strip_suffix(']')?.trim();
            if count_str.is_empty() {
                continue;
            }
            let n = if let Some(h) = count_str.strip_prefix("0x").or_else(|| count_str.strip_prefix("0X")) {
                usize::from_str_radix(h, 16).ok()?
            } else {
                count_str.parse::<usize>().ok()?
            };
            (b.trim(), n)
        } else {
            (lhs, 1)
        };
        let mut prefix = base_lhs.strip_suffix(ident)?.trim();
        if let Some(after_c) = prefix.strip_prefix("extern") {
            let after_c = after_c.trim_start();
            if let Some(rest) = after_c.strip_prefix("\"C\"") {
                prefix = rest.trim_start();
            } else {
                continue;
            }
        }
        let ty_words: Vec<&str> = prefix
            .split_whitespace()
            .filter(|&w| !matches!(w, "static" | "const" | "volatile"))
            .collect();
        let elem_sz: usize = match ty_words.as_slice() {
            ["bool"] | ["char"] | ["unsigned", "char"] | ["signed", "char"] | ["__int8"] | ["unsigned", "__int8"] => 1,
            ["short"]
            | ["unsigned", "short"]
            | ["signed", "short"]
            | ["short", "int"]
            | ["unsigned", "short", "int"]
            | ["signed", "short", "int"]
            | ["wchar_t"]
            | ["__int16"]
            | ["unsigned", "__int16"] => 2,
            _ => continue,
        };
        return elem_sz.checked_mul(elem_count).filter(|&n| n > 0);
    }
    None
}

#[cfg(test)]
mod static_data_retention_tests {
    use super::{static_narrow_data_size, unit_rdata_keep_source, wrap_static_data_definitions};

    #[test]
    fn roots_each_named_datum_in_a_read_only_window() {
        let block = "static const parameters table = {};\nstatic const words prefix = {{1, 2}};\nstatic const color rgb = {0.1f, 0.2f, 0.12f};\nstatic const words suffix = {};\n";
        let owners = ["table", "prefix", "rgb", "suffix"].map(String::from);
        let keep = unit_rdata_keep_source(block, 0x25088, false, &owners).unwrap();
        assert!(keep.contains("extern \"C\" const void *__wpl_keep_unit_rdata_82025088[4]"));
        assert!(keep.contains("{ (const void *)&table, (const void *)&prefix, (const void *)&rgb, (const void *)&suffix }"));
    }

    #[test]
    fn read_only_window_roots_support_c_and_ignore_empty_blocks() {
        let owners = ["values".to_owned()];
        let keep = unit_rdata_keep_source("static const unsigned long values[3] = {1,2,3};", 0x25460, true, &owners).unwrap();
        assert!(keep.contains("extern const void *__wpl_keep_unit_rdata_82025460[1]"));
        assert!(!keep.contains("extern \"C\""));
        assert!(unit_rdata_keep_source("// no definitions\n", 0x25088, false, &owners).is_none());
        assert!(unit_rdata_keep_source("static const words unowned = {};", 0x25088, false, &owners).is_none());
    }

    #[test]
    fn roots_mutable_statics_after_all_declarations() {
        let input = "static unsigned char first = 1;\nstatic unsigned char second = 1;\n";
        let ids = ["first".to_owned(), "second".to_owned()];
        let output = wrap_static_data_definitions(input, &ids, ".data$g00011", &[], 11).unwrap();
        let keep = output.find("extern \"C\" void *__wpl_keep_pre_data_11[2]").unwrap();
        assert!(output.find("static unsigned char first = 1;").unwrap() < keep);
        assert!(output.find("static unsigned char second = 1;").unwrap() < keep);
        assert!(output.contains("{ (void *)&second, (void *)&first }"));
        assert!(!output.contains("static unsigned char __wpl_dpre_11"));
    }

    #[test]
    fn retains_the_real_two_byte_prefix_in_the_same_table() {
        let input = "static unsigned char first = 1;\nstatic unsigned char second = 1;\n";
        let ids = ["first".to_owned(), "second".to_owned()];
        let output = wrap_static_data_definitions(input, &ids, ".data$g00011", &[255, 254], 11).unwrap();
        let prefix = output.find("static unsigned char __wpl_dpre_11[2] = { 255, 254 };").unwrap();
        assert!(prefix < output.find("static unsigned char first = 1;").unwrap());
        assert!(output.contains("__wpl_keep_pre_data_11[3] = { (void *)&second, (void *)&first, __wpl_dpre_11 }"));
        assert_eq!(output.matches("__wpl_keep_pre_data_11").count(), 1);
    }

    #[test]
    fn measures_narrow_static_scalars_without_inter_symbol_padding() {
        let src = "extern \"C\" {\nstatic unsigned char DAT_8272cd4a = 1;\nstatic unsigned char DAT_8272cd4b = 1;\n}\nstatic short pair[2] = { 1, 2 };\n";
        assert_eq!(static_narrow_data_size(src, "DAT_8272cd4a"), Some(1));
        assert_eq!(static_narrow_data_size(src, "DAT_8272cd4b"), Some(1));
        assert_eq!(static_narrow_data_size(src, "pair"), Some(4));
    }
}

fn unit_rdata_keep_source(block: &str, rva: i64, c: bool, owners: &[String]) -> Option<String> {
    static DECL: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r"(?m)^[ \t]*static[ \t]+const[ \t]+([A-Za-z_]\w*(?:[ \t]+:?[A-Za-z_]\w*)*)[ \t]+([A-Za-z_]\w*)[ \t]*(\[[^\]]*\])?[ \t]*=").unwrap()
    });
    let mut ids = Vec::new();
    for declaration in DECL.captures_iter(block) {
        let id = declaration[2].to_string();
        if owners.contains(&id) && !ids.contains(&id) { ids.push(id); }
    }
    if ids.is_empty() { return None; }
    let linkage = if c { "extern" } else { "extern \"C\"" };
    let refs: Vec<_> = ids.iter().map(|id| format!("(const void *)&{id}")).collect();
    Some(format!("\n#pragma data_seg(\".wplw\")\n{linkage} const void *__wpl_keep_unit_rdata_{:08x}[{}] = {{ {} }};\n", rva + BASE, ids.len(), refs.join(", ")))
}

fn externalize_shared_section_symbols(obj: &[u8], syms_to_ext: &HashSet<String>) -> Vec<u8> {
    if syms_to_ext.is_empty() {
        return obj.to_vec();
    }
    let parsed = lift_rs::tools::shell::coff::read_coff(obj);
    let mut touched_secs: BTreeSet<usize> = BTreeSet::new();
    let mut rewrite_indices: Vec<usize> = Vec::new();
    for (&idx, sym) in &parsed.symbols {
        if sym.section > 0 && syms_to_ext.contains(&sym.name) {
            touched_secs.insert(sym.section as usize);
            rewrite_indices.push(idx);
        }
    }
    if rewrite_indices.is_empty() {
        return obj.to_vec();
    }
    let mut data = obj.to_vec();
    let table = u32::from_le_bytes(data[8..12].try_into().unwrap()) as usize;
    for idx in rewrite_indices {
        let o = table + 18 * idx;
        data[o + 8..o + 12].copy_from_slice(&0u32.to_le_bytes());
        data[o + 12..o + 14].copy_from_slice(&0i16.to_le_bytes());
        data[o + 16] = 2;
    }
    let reparsed = lift_rs::tools::shell::coff::read_coff(&data);
    let optional = u16::from_le_bytes(data[16..18].try_into().unwrap()) as usize;
    for sec_num in touched_secs {
        let still_live = reparsed.symbols.values().any(|s| {
            s.section == sec_num as i16 && !s.name.starts_with('.') && !s.name.starts_with('$')
        });
        if !still_live {
            let o = 20 + optional + 40 * (sec_num - 1);
            data[o..o + 8].copy_from_slice(b".drop\0\0\0");
            let flg = INITIALIZED | ALIGN_4 | 0x0000_0800 | 0x4000_0000u32;
            data[o + 36..o + 40].copy_from_slice(&flg.to_le_bytes());
        }
    }
    data
}

#[derive(Clone, Debug)]
enum RegionKind {
    Gap,
    UnitData(PathBuf, usize),
    UnitSeh(PathBuf, Option<usize>),
    Hole(String),
}

#[derive(Clone, Debug)]
struct RegionPiece {
    idx: usize,
    lo: i64,
    hi: i64,
    kind: RegionKind,
}

fn partition_region(lo: i64, hi: i64, mut items: Vec<(i64, i64, RegionKind)>) -> Result<Vec<RegionPiece>, String> {
    items.sort_by_key(|x| (x.0, x.1));
    let mut out = Vec::new();
    let mut cur = lo;
    let mut idx = 0usize;
    for (ilo, ihi, kind) in items {
        if ilo < lo || ihi > hi || ihi < ilo {
            return Err(format!("item {:#x}..{:#x} outside region {:#x}..{:#x}", ilo + BASE, ihi + BASE, lo + BASE, hi + BASE));
        }
        if ilo < cur {
            return Err(format!("overlapping items at {:#x} < cursor {:#x} in region {:#x}..{:#x}", ilo + BASE, cur + BASE, lo + BASE, hi + BASE));
        }
        if ilo > cur {
            out.push(RegionPiece { idx, lo: cur, hi: ilo, kind: RegionKind::Gap });
            idx += 1;
        }
        if ihi > ilo {
            out.push(RegionPiece { idx, lo: ilo, hi: ihi, kind });
            idx += 1;
            cur = ihi;
        }
    }
    if cur < hi {
        out.push(RegionPiece { idx, lo: cur, hi, kind: RegionKind::Gap });
    }
    Ok(out)
}

/// Retail's debug directory (data directory 6: rva, size) and the CodeView record it names (rva, size).
fn debug_records(pe: &[u8]) -> (i64, i64, i64, i64) {
    let e = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
    let o = e + 24 + 96 + 8 * 6;
    let dbg = u32::from_le_bytes(pe[o..o + 4].try_into().unwrap()) as i64;
    let dbg_size = u32::from_le_bytes(pe[o + 4..o + 8].try_into().unwrap()) as i64;
    let d = dbg as usize;
    let cv_size = u32::from_le_bytes(pe[d + 16..d + 20].try_into().unwrap()) as i64;
    let cv = u32::from_le_bytes(pe[d + 20..d + 24].try_into().unwrap()) as i64;
    (dbg, dbg_size, cv, cv_size)
}
fn drop_definition(text: &str, name: &str) -> Option<String> {
    let (ident, class) = spelled(name)?;
    let head = match &class {
        Some(c) => format!(r"\b{}\s*::\s*{}\s*\(", regex::escape(c), regex::escape(&ident)),
        None => format!(r"(?:^|[^\w:~])({})\s*\(", regex::escape(&ident)),
    };
    let re = regex::Regex::new(&head).ok()?;
    let bytes = text.as_bytes();
    let depth = depths(bytes);
    let code = in_code(bytes);
    for m in re.find_iter(text) {
        if depth[m.start()] != 0 || !code[m.end() - 1] {
            continue;
        }
        // (not inside a preprocessor line: a macro calling NAME, followed by another macro's `do {`, is no
        // definition; dropping it cut that macro's body, arbitration_update_failed in 0x3e8530)
        let line_start = text[..m.start()].rfind('\n').map_or(0, |p| p + 1);
        if text[line_start..].trim_start().starts_with('#') {
            continue;
        }
        // the parameter list, then (a constructor's initializers, `const`) up to the body's brace
        let mut i = m.end();
        let mut parens = 1;
        while i < bytes.len() && parens > 0 {
            match bytes[i] {
                b'(' => parens += 1,
                b')' => parens -= 1,
                _ => {}
            }
            i += 1;
        }
        let close = i;
        while i < bytes.len() && bytes[i] != b'{' && bytes[i] != b';' {
            i += 1;
        }
        if i >= bytes.len() || bytes[i] != b'{' || depth[i] != 0 || text[close..i].contains('#') {
            continue;
        }
        let open = i;
        let mut end = open + 1;
        while end < bytes.len() && depth[end + 1] > 0 {
            end += 1;
        }
        let end = (end + 1).min(bytes.len());
        // the declarator's first line, and the lines above it that continue it (a return type)
        let mut start = text[..m.start()].rfind('\n').map_or(0, |p| p + 1);
        while start > 0 {
            let prev_start = text[..start - 1].rfind('\n').map_or(0, |p| p + 1);
            let prev = text[prev_start..start - 1].trim();
            if prev.is_empty() || prev.ends_with(';') || prev.ends_with('}') || prev.ends_with('{') || prev.ends_with("*/") || prev.starts_with('#') || prev.starts_with("//") {
                break;
            }
            start = prev_start;
        }
        // (a static or inline copy is its source's own: no second definition)
        let header = &text[start..close];
        if regex::Regex::new(r"\b(?:static|inline|__inline|__forceinline)\b").unwrap().is_match(header) {
            continue;
        }
        let replacement = match class {
            Some(_) => String::new(),
            None => format!("{};", text[start..close].trim_end()),
        };
        return Some(format!("{}{}{}", &text[..start], replacement, &text[end..]));
    }
    None
}

/// The RVA a stand-in source is the function of: its file name (sub_/callee_/stub_<hex>), else its one `// @address`.
fn source_rva(path: &str, text: &str) -> Option<i64> {
    let stem = Path::new(path).file_stem()?.to_string_lossy().to_string();
    let by_name = stem.rsplit('_').next().and_then(|h| i64::from_str_radix(h, 16).ok());
    by_name.or_else(|| {
        let d = directives(text);
        if d.len() == 1 { d.into_values().next() } else { None }
    })
}

/// The source's string literals as retail's bytes: each literal in code (adjacent pieces joined) whose bytes and
/// terminator retail's .rdata holds at exactly one 4-aligned address becomes a reference to that address through
/// the replica's accessor. LTCG mints a literal into plain .rdata, in front of the replica, whatever `const_seg`
/// says (6 KB of them moved every replica datum in the whole program). Array initializers, preprocessor lines and
/// `extern "C"` stay. Returns the text and the addresses.
fn redirect_strings(path: &str, text: &str, pe: &[u8], prefer: &HashSet<i64>, rdata_blocks_only: bool) -> (String, Vec<(i64, i64)>) {
    let Some((lo, hi)) = lift_rs::pe::pe_sections(pe).into_iter().find(|s| s.name == ".rdata").map(|s| (s.va, s.va + s.rsize.min(s.vsize))) else {
        return (text.to_string(), Vec::new());
    };
    let rdata_blocks: Vec<(usize, usize, i64, i64)> = {
        static RDATA_BEGIN: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
            regex::Regex::new(r"(?m)^[ \t]*//[ \t]*@rdata[ \t]+0x([0-9a-fA-F]+)\.\.0x([0-9a-fA-F]+)[ \t]*$").unwrap()
        });
        static RDATA_END: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
            regex::Regex::new(r"(?m)^[ \t]*//[ \t]*@rdata-end[ \t]*$").unwrap()
        });
        let begins: Vec<_> = RDATA_BEGIN.captures_iter(text).collect();
        let ends: Vec<_> = RDATA_END.find_iter(text).collect();
        if begins.len() == ends.len() {
            (0..begins.len())
                .filter_map(|k| {
                    let b = begins[k].get(0)?;
                    let e = ends[k];
                    let rlo = i64::from_str_radix(&begins[k][1], 16).ok()? - BASE;
                    let rhi = i64::from_str_radix(&begins[k][2], 16).ok()? - BASE;
                    (b.end() < e.start() && rlo < rhi).then_some((b.end(), e.start(), rlo, rhi))
                })
                .collect()
        } else {
            Vec::new()
        }
    };
    let bytes = text.as_bytes();
    let code = in_code(bytes);
    // literal spans: a quote in code opens one
    let mut pieces: Vec<(usize, usize, bool)> = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' && (i == 0 || code[i - 1] || bytes[i - 1] == b'L') && !code[i] {
            let wide = i > 0 && bytes[i - 1] == b'L' && (i < 2 || !(bytes[i - 2].is_ascii_alphanumeric() || bytes[i - 2] == b'_'));
            let mut j = i + 1;
            while j < bytes.len() && bytes[j] != b'"' {
                if bytes[j] == b'\\' {
                    j += 1;
                }
                j += 1;
            }
            pieces.push((if wide { i - 1 } else { i }, (j + 1).min(bytes.len()), wide));
            i = j + 1;
            continue;
        }
        i += 1;
    }
    // runs of adjacent pieces (whitespace between): one literal
    let mut runs: Vec<(usize, usize, bool, Vec<(usize, usize)>)> = Vec::new();
    for (s, e, w) in pieces {
        if let Some(last) = runs.last_mut() {
            if last.2 == w && text[last.1..s].trim().is_empty() {
                last.1 = e;
                last.3.push((s, e));
                continue;
            }
        }
        runs.push((s, e, w, vec![(s, e)]));
    }
    let decode = |body: &str| -> Option<Vec<u32>> {
        let b = body.as_bytes();
        let mut out = Vec::new();
        let mut k = 0;
        while k < b.len() {
            if b[k] != b'\\' {
                out.push(b[k] as u32);
                k += 1;
                continue;
            }
            k += 1;
            let c = *b.get(k)?;
            k += 1;
            out.push(match c {
                b'n' => 10,
                b't' => 9,
                b'r' => 13,
                b'0'..=b'7' => {
                    let mut v = (c - b'0') as u32;
                    for _ in 0..2 {
                        match b.get(k) {
                            Some(d @ b'0'..=b'7') => {
                                v = v * 8 + (d - b'0') as u32;
                                k += 1;
                            }
                            _ => break,
                        }
                    }
                    v
                }
                b'x' => {
                    let start = k;
                    while k < b.len() && b[k].is_ascii_hexdigit() {
                        k += 1;
                    }
                    u32::from_str_radix(&body[start..k], 16).ok()?
                }
                b'\\' | b'"' | b'\'' | b'?' => c as u32,
                b'a' => 7,
                b'b' => 8,
                b'f' => 12,
                b'v' => 11,
                _ => return None,
            });
        }
        Some(out)
    };
    let mut out = String::new();
    let mut cursor = 0;
    let mut found = Vec::new();
    let mut declarations: Vec<i64> = Vec::new();
    for (s, e, wide, parts) in runs {
        let line_start = text[..s].rfind('\n').map_or(0, |p| p + 1);
        let before = text[line_start..s].trim();
        if before.starts_with('#') || before.ends_with("extern") || before.contains("__declspec") || before.contains("asm") {
            continue;
        }
        // an array initializer copies the bytes: `char name[] = "..."`, `{ "..." }` inside one stays too
        let prior = text[..s].trim_end();
        if prior.ends_with('=') && prior[..prior.len() - 1].trim_end().ends_with(']') {
            continue;
        }
        let mut units = Vec::new();
        let mut ok = true;
        for (ps, pe_) in &parts {
            let body_start = if wide { ps + 2 } else { ps + 1 };
            match decode(&text[body_start..pe_ - 1]) {
                Some(u) => units.extend(u),
                None => ok = false,
            }
        }
        if !ok || units.iter().any(|&u| u > if wide { 0xFFFF } else { 0xFF }) {
            continue;
        }
        units.push(0);
        let wanted: Vec<u8> = if wide { units.iter().flat_map(|&u| (u as u16).to_be_bytes()).collect() } else { units.iter().map(|&u| u as u8).collect() };
        if wanted.len() < 4 {
            continue;
        }
        let mut matches = Vec::new();
        let mut a = (lo + 3) & !3;
        while a + wanted.len() as i64 <= hi {
            if pe[a as usize] == wanted[0] && pe[a as usize..a as usize + wanted.len()] == wanted[..] {
                matches.push(a);
            }
            a += 4;
        }
        let in_block = rdata_blocks.iter().find(|&&(blo, bhi, _, _)| s >= blo && e <= bhi);
        // (of several copies, the one the source's own retail code or @rdata block reaches: xml_parser's wide literals
        // were the later copies, 0x82062198, and an earlier copy at 0x82001fa8 was taken)
        let address = match matches.as_slice() {
            [one] => *one,
            [] => continue,
            many => {
                let mut block_ptrs: HashSet<i64> = HashSet::new();
                if let Some(&(_, _, rlo, rhi)) = in_block {
                    let mut p = rlo.max(0) & !3;
                    while p + 4 <= rhi.min(pe.len() as i64) {
                        block_ptrs.insert(u32::from_be_bytes(pe[p as usize..p as usize + 4].try_into().unwrap()) as i64 - BASE);
                        p += 4;
                    }
                }
                match many.iter().filter(|a| prefer.contains(a) || block_ptrs.contains(a)).collect::<Vec<_>>().as_slice() {
                    [one] => **one,
                    _ => continue,
                }
            }
        };
        found.push((address, wanted.len() as i64));
        if !rdata_blocks_only || in_block.is_some() {
            out.push_str(&text[cursor..s]);
            out.push_str(&format!("(({} *)DAT_{:08x}_wpls)", if wide { "wchar_t" } else { "char" }, address + BASE));
            cursor = e;
            declarations.push(address);
        }
    }
    if declarations.is_empty() {
        return (text.to_string(), found);
    }
    out.push_str(&text[cursor..]);
    let c = path.ends_with(".c");
    declarations.sort();
    declarations.dedup();
    let head: String = declarations
        .iter()
        .map(|a| if c { format!("extern char DAT_{:08x}_wpls[];\n", a + BASE) } else { format!("extern \"C\" char DAT_{:08x}_wpls[];\n", a + BASE) })
        .collect();
    (format!("{head}{out}"), found)
}

/// A named floating constant an @rdata unit marks with a single-address `// @rdata 0xADDR` line whose retail bytes are
/// its value: `stem:name`, ADDR (rva), the value's bits, whether a double, and the start of its unit's block (rva).
type UnitConstant = (String, i64, u64, bool, i64);

/// An @rdata unit's named floating constants read from the replica's datum their `// @rdata 0xADDR` line names, when
/// the link found them misplaced.
///
/// An @rdata unit (a source with a `// @rdata 0xLO..0xHI` block) is linked inside the replica's tail, between the
/// slices around its block (the LIFO order its block's section needs), and c2 takes the modules in reverse link
/// order, so it reaches the unit before the slices above its block. A named constant such a unit defines can then
/// become the datum LTCG keeps for its value, and every literal of that value in the program folds into it, in the
/// unit's own data after the image: a named 0.5f in actor_perception.cpp moved all 617 of the program's 0.5f loads
/// from 0x82022dc0 to 0x831f0054 (0xb2590, 2026-11-08). The source is not wrong: retail had the same constant, and
/// retail's link homed it at 0x82022dc0; the misplacement is this link's object order. Most such constants are not
/// kept (36 of them in 14 units were not, 2026-11-08), and rewriting those changes their code, so only the ones a
/// link found misplaced are rewritten (WPL_UNIT_CONSTANTS, `stem:name ...`, set by the layout re-exec).
///
/// Such a constant reads the replica's own datum at ADDR through a by-value accessor (`wpl_v_<ADDR>`, defined next to
/// the datum, inlined by LTCG): a load of that datum by name, as retail's code loaded its constant, and no copy of the
/// value in the unit. Not one the source takes the address of or binds a reference to (those need storage of their
/// own), nor one inside the unit's block. Where a constant lands is layout, which the link decides, not the source, so
/// this applies in strict mode too (as string literals do). WPL_NO_UNIT_CONSTANTS=1: none, and none looked for.
/// `// @rdata 0xADDR pooled` states in the source what that re-exec finds: the constant is rewritten on the first
/// link and is not a candidate (a constant known to be kept costs one whole link per build otherwise).
/// `// @rdata 0xADDR alias` explicitly names existing bytes by address, including an owned window's interior;
/// its following scalar initializer verifies the value, and its replica accessor adds no second storage object.
///
/// Returns the text, the accessor datums for the replica, and every such constant (the candidates the layout checks).
fn redirect_unit_constants(path: &str, text: &str, pe: &[u8], replica: bool) -> (String, Vec<(String, i64, char, u32)>, Vec<UnitConstant>) {
    use std::sync::LazyLock;
    static RANGE: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"(?m)^[ \t]*//[ \t]*@rdata[ \t]+0x([0-9a-fA-F]+)\.\.0x([0-9a-fA-F]+)[ \t]*$").unwrap());
    static SINGLE: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"^//[ \t]*@rdata[ \t]+0x([0-9a-fA-F]{8})(?:[ \t]+\S.*)?$").unwrap());
    static CONSTANT: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(r"^(?:static\s+)?const\s+(float|double|real)\s+(\w+)\s*=\s*([-+]?[0-9.]+(?:[eE][-+]?[0-9]+)?)[fF]?\s*;\s*(?://.*|/\*.*\*/)?$").unwrap()
    });
    let unchanged = || (text.to_string(), Vec::new(), Vec::new());
    if !replica || std::env::var("WPL_NO_UNIT_CONSTANTS").is_ok() {
        return unchanged();
    }
    let opt_range = RANGE
        .captures(text)
        .and_then(|m| Some((i64::from_str_radix(&m[1], 16).ok()? - BASE, i64::from_str_radix(&m[2], 16).ok()? - BASE)));
    if opt_range.is_none() && !text.contains("@rdata") {
        return unchanged();
    }
    let (lo, hi) = opt_range.unwrap_or((0, 0));
    let Some((rlo, rhi)) = lift_rs::pe::pe_sections(pe).into_iter().find(|s| s.name == ".rdata").map(|s| (s.va, s.va + s.rsize.min(s.vsize))) else {
        return unchanged();
    };
    let dsec = lift_rs::pe::pe_sections(pe).into_iter().find(|s| s.name == ".data").map(|s| (s.va, s.va + s.rsize.min(s.vsize)));
    let selected: HashSet<String> = std::env::var("WPL_UNIT_CONSTANTS").unwrap_or_default().split(' ').filter(|k| !k.is_empty()).map(String::from).collect();
    let stem = Path::new(path).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let c = path.ends_with(".c");
    let mut out = String::with_capacity(text.len());
    let mut datums = Vec::new();
    let mut candidates: Vec<UnitConstant> = Vec::new();
    let mut single_address: Option<(i64, bool, bool)> = None;
    let mut in_block = false;
    let mut changed = false;
    for line in text.lines() {
        let pending = single_address.take();
        let trimmed = line.trim();
        if trimmed.starts_with("//") {
            let directive = trimmed.trim_start_matches('/').trim_start();
            if directive.starts_with("@rdata-end") {
                in_block = false;
            } else if directive.starts_with("@rdata") && directive.contains("..") {
                in_block = true;
            }
            single_address = SINGLE.captures(trimmed).and_then(|m| i64::from_str_radix(&m[1], 16).ok())
                .map(|a| (a - BASE, trimmed.split_whitespace().nth(3) == Some("alias"), trimmed.split_whitespace().nth(3) == Some("pooled")));
        }
        let redirected = match (pending, in_block, CONSTANT.captures(line)) {
            (Some((a, address_alias, pooled)), false, Some(m)) => {
                let double = &m[1] == "double";
                let name = &m[2];
                let size: i64 = if double { 8 } else { 4 };
                let value: f64 = m[3].parse().unwrap_or(f64::NAN);
                let bits = if double { value.to_bits() } else { (value as f32).to_bits() as u64 };
                let at = a as usize;
                let in_data = dsec.is_some_and(|(dlo, dhi)| dlo <= a && a + size <= dhi);
                let in_rdata = rlo <= a && a + size <= rhi && (address_alias || (opt_range.is_some() && !(lo <= a && a < hi)));
                let retail_value = (in_rdata || in_data) && a % size == 0 && {
                    if double {
                        u64::from_be_bytes(pe[at..at + 8].try_into().unwrap()) == bits
                    } else {
                        u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) as u64 == bits
                    }
                };
                // (`&NAME` but not `x && NAME`; `T &r = NAME`; `const float &f() { return NAME; }`)
                let by_reference = || {
                    regex::Regex::new(&format!(r"(?s)(?:^|[^&])&\s*{name}\b|&\s*\w+\s*=\s*{name}\b|const\s+(?:float|double|real)\s*&[^;{{}}]*\{{\s*return\s+{name}\s*;"))
                        .map_or(true, |r| r.is_match(text))
                };
                if retail_value && value.is_finite() && address_alias && in_rdata {
                    // An explicit address alias has no storage of its own. Keep
                    // its replica datum private and address-only, so its address
                    // shares the pool base without becoming a literal's home.
                    let ty = if double { "double" } else { "float" };
                    let accessor = format!("wpl_at_{:08x}", a + BASE);
                    let declaration = if c { format!("extern const void *{accessor}(void);") } else { format!("extern \"C\" const void *{accessor}();") };
                    datums.push((String::new(), a, 'r', size as u32));
                    Some(format!("{declaration}\n#define {name} (*(const {ty} *){accessor}()) /* wpl: address alias */\n"))
                } else if retail_value && value.is_finite() && !by_reference() {
                    let key = format!("{stem}:{name}");
                    // (`pooled`: the source says what the layout re-exec would find, so it is applied at once and
                    // is not a candidate; in .data the constant is rewritten anyway)
                    let apply = in_data || pooled || selected.contains(&key);
                    if !in_data && !pooled {
                        candidates.push((key, a, bits, double, lo));
                    }
                    apply.then(|| {
                        let ty = if double { "double" } else { "float" };
                        let was = trimmed.replace("/*", "/ *").replace("*/", "* /");
                        if in_data {
                            let sym = format!("DAT_{:08x}", a + BASE);
                            let lit = &m[3];
                            let suf = if double { "" } else { "f" };
                            let declaration = if c {
                                format!("extern const {ty} {sym} = {lit}{suf};")
                            } else {
                                format!("extern \"C\" {{ extern const {ty} {sym} = {lit}{suf}; }}")
                            };
                            format!("{declaration}\n#define {name} {sym} /* wpl: was {was} */\n")
                        } else {
                            let accessor = format!("wpl_v_{:08x}", a + BASE);
                            let declaration = if c { format!("extern {ty} {accessor}(void);") } else { format!("extern \"C\" {ty} {accessor}();") };
                            datums.push((String::new(), a, 'v', size as u32));
                            format!("{declaration}\n#define {name} ({accessor}()) /* wpl: was {was} */\n")
                        }
                    })
                } else {
                    if pooled {
                        eprintln!("{path}: `// @rdata {:#010x} pooled` on {name} has no effect (not retail's value at an address of its own in .rdata outside the unit's block, or the source takes its address)", a + BASE);
                    }
                    None
                }
            }
            _ => None,
        };
        match redirected {
            Some(r) => {
                changed = true;
                out.push_str(&r);
            }
            None => {
                out.push_str(line);
                out.push('\n');
            }
        }
    }
    if !changed {
        return (text.to_string(), datums, candidates);
    }
    (out, datums, candidates)
}

/// A source's file-scope floating constants (`const float NAME = 15.0f;`) redirected to retail's datum: the one
/// address the function's retail code loads with that value (the replica defines it there as DAT_<address>, a name ltcg addresses).
/// The real program defined each such constant once and LTCG reached it from every function; the recorded sources
/// each carry their own copy, which a whole-program link would lay out elsewhere. Returns the rewritten text and
/// the (name, rva, kind) datums to define; constants with no single retail address stay as they are (reported).
fn redirect_constants(path: &str, text: &str, pe: &[u8], extents: &HashMap<i64, i64>) -> (String, Vec<(String, i64, char, u32)>) {
    use std::sync::LazyLock;
    static CONSTANT: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(r"^(?:static\s+)?const\s+(float|double|real)\s+(\w+)\s*=\s*([-+]?[0-9.]+(?:[eE][-+]?[0-9]+)?)[fF]?\s*;\s*(?://.*|/\*.*\*/)?$").unwrap()
    });
    // a float aggregate on one line: `static const real_vector3d k_forward3d = { 1.0f, 0.0f, 0.0f };`, nested braces
    // flattened (`global_identity4x3 = { 1.0f, { 1.0f, 0.0f, 0.0f }, ... }`, 0x11eac8)
    static AGGREGATE: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(r"^(?:static\s+)?const\s+(\w+)\s+(\w+)\s*(\[\s*\d*\s*\])?\s*=\s*\{(.*)\}\s*;").unwrap()
    });
    // a name for retail's datum: `extern const float DAT_8202251c;` (one or more on a line)
    static NAMED: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(r#"^\s*extern\s+(?:"C"\s+)?(?:const\s+)?(float|double|real)\s+(DAT_[0-9a-f]{8}(?:\s*,\s*DAT_[0-9a-f]{8})*)\s*;"#).unwrap()
    });
    let rdata = lift_rs::pe::pe_sections(pe).into_iter().find(|s| s.name == ".rdata").map(|s| (s.va, s.va + s.rsize.min(s.vsize)));
    let rva = source_rva(path, text).filter(|r| extents.contains_key(r)).unwrap_or(-1);
    let mut loads = BTreeMap::new();
    if rva >= 0 {
        scan_constants(pe, rva, extents[&rva], &mut loads);
    }
    let c = path.ends_with(".c");
    let mut out = String::new();
    let mut datums = Vec::new();
    let mut in_rdata_block = false;
    for line in text.lines() {
        let trimmed_comment = line.trim_start();
        if trimmed_comment.starts_with("//") {
            let directive = trimmed_comment.trim_start_matches('/').trim_start();
            if directive.starts_with("@rdata ") || directive.starts_with("@rdata\t") {
                in_rdata_block = true;
            } else if directive.starts_with("@rdata-end") {
                in_rdata_block = false;
            }
        }
        if in_rdata_block {
            out.push_str(line);
            out.push('\n');
            continue;
        }
        // the original line, quoted in a comment (its own comments defused)
        let was = line.trim().replace("/*", "/ *").replace("*/", "* /");
        // a named retail constant in .rdata: an internal constant of its retail value, which LTCG merges into the
        // replica's datum there (one datum per value, as in retail); an external one would neither merge nor pool
        // a named constant below the replica stays extern, retail's datum in the blob (WPL_NO_LOW_EXTERN=1 to copy it):
        // an internal copy has no replica datum to merge into there and LTCG pools it after the image (0x101fd0; +44)
        if let Some(m) = NAMED.captures(line).filter(|_| std::env::var("WPL_NO_LOW_EXTERN").is_err()) {
            let reserve: i64 = std::env::var("WPL_RDATA_EXTRA").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
            let below = rdata.map_or(0, |(lo, _)| if reserve > 0 { (lo + reserve + 0xFFF) & !0xFFF } else { lo });
            let all_low = m[2].split(',').map(|n| n.trim()).all(|n| i64::from_str_radix(&n[4..], 16).map_or(false, |a| a - BASE < below));
            if all_low {
                out.push_str(line);
                out.push('\n');
                continue;
            }
        }
        if let Some(m) = NAMED.captures(line) {
            let double = &m[1] == "double";
            let defined: Option<Vec<(String, Option<i64>)>> = m[2]
                .split(',')
                .map(|n| n.trim())
                .map(|n| {
                    let a = i64::from_str_radix(&n[4..], 16).ok()? - BASE;
                    let (lo, hi) = rdata?;
                    let at = a as usize;
                    if a < lo || a + 8 > hi {
                        return None;
                    }
                    if double {
                        let v = f64::from_bits(u64::from_be_bytes(pe[at..at + 8].try_into().ok()?));
                        v.is_finite().then(|| (format!("static const double {n} = {v:e};"), None))
                    } else if text.contains(&format!("&{n}")) {
                        // its address taken (`(const char *)&DAT_8202490c - 0x23f0`, 0xd63f8): no copy merges into
                        // the replica's datum then; the replica's own datum, through its accessor
                        let accessor = format!("wpl_at_{:08x}", a + BASE);
                        let declaration = if c { format!("extern const void *{accessor}(void);") } else { format!("extern \"C\" const void *{accessor}();") };
                        Some((format!("{declaration}\n#define {n} (*(const float *){accessor}())"), Some(a)))
                    } else {
                        let v = f32::from_bits(u32::from_be_bytes(pe[at..at + 4].try_into().ok()?));
                        v.is_finite().then(|| (format!("static const float {n} = {:e}f;", v as f64), None))
                    }
                })
                .collect();
            if let Some(defined) = defined {
                for (_, a) in &defined {
                    if let Some(a) = a {
                        datums.push((String::new(), *a, 'a', 4));
                    }
                }
                let lines: Vec<String> = defined.into_iter().map(|(d, _)| d).collect();
                out.push_str(&format!("{} /* wpl: was {} */\n", lines.join(" "), was));
                continue;
            }
        }
        // (WPL_KEEP_NAMED=1: a named constant stays named, merging into the replica's datum of its value as LTCG merges
        // identical internal constants; a literal plays another part in the pool-base choice than a named datum)
        if let Some(m) = CONSTANT.captures(line).filter(|_| std::env::var("WPL_KEEP_NAMED").is_err()) {
            let kind = if &m[1] == "double" { 'd' } else { 'f' };
            let value: f64 = m[3].parse().unwrap_or(f64::NAN);
            let matches: Vec<i64> = loads
                .iter()
                .filter(|(_, &(_, k))| k == kind)
                .filter(|(&a, _)| {
                    let at = a as usize;
                    if kind == 'f' {
                        u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) == (value as f32).to_bits()
                    } else {
                        u64::from_be_bytes(pe[at..at + 8].try_into().unwrap()) == value.to_bits()
                    }
                })
                .map(|(&a, _)| a)
                .collect();
            if matches.len() == 1 {
                // a literal: LTCG unifies it with the replica's internal datum of that value at the address
                let suffix = if kind == 'd' { "" } else { "f" };
                out.push_str(&format!("#define {} ({}{suffix}) /* wpl: was {} (retail {:#x}) */\n", &m[2], &m[3], was, matches[0] + BASE));
                datums.push((String::new(), matches[0], kind, if kind == 'd' { 8 } else { 4 }));
                continue;
            }
            eprintln!("{path}: {} = {} has {} retail addresses in 0x{rva:x}; placed after the replica", &m[2], &m[3], matches.len());
            out.push_str(&format!("#pragma const_seg(\".wpld\")\n{line}\n"));
            continue;
        } else if let Some(m) = AGGREGATE.captures(line) {
            // the aggregate's bytes (float elements), then the one address the function reaches whose bytes match:
            // the replica defines the bytes there under DAT_<address> and the source refers to that
            let elements: Option<Vec<f32>> = m[4]
                .replace(['{', '}'], "")
                .split(',')
                .map(|e| e.trim())
                .filter(|e| !e.is_empty())
                .map(|e| e.trim_end_matches(['f', 'F']).parse::<f32>().ok())
                .collect();
            if let Some(elements) = elements.filter(|e| !e.is_empty()) {
                let wanted: Vec<u8> = elements.iter().flat_map(|v| v.to_bits().to_be_bytes()).collect();
                let mut matches: Vec<i64> = loads
                    .keys()
                    .copied()
                    .filter(|&a| pe.get(a as usize..a as usize + wanted.len()) == Some(&wanted[..]))
                    .collect();
                // several datums of these bytes (zeros): not the float literals, the aggregates the code copies (0x11eac8)
                if matches.len() > 1 {
                    matches.retain(|a| !matches!(loads[a].1, 'f' | 'd'));
                    // nor a field of one (a load inside another candidate, or inside an aggregate already placed)
                    let n = wanted.len() as i64;
                    let inner: Vec<i64> = matches
                        .iter()
                        .copied()
                        .filter(|&a| {
                            matches.iter().any(|&b| b < a && a < b + n)
                                || datums.iter().any(|(_, b, _, size): &(String, i64, char, u32)| *b <= a && a < b + *size as i64)
                        })
                        .collect();
                    matches.retain(|a| !inner.contains(a));
                }
                if matches.len() == 1 {
                    // the replica's internal datum there, reached through its accessor (which LTCG inlines): as
                    // retail reached real_math's internal globals through its inlined functions, the datum keeps
                    // its values known (folded) and shares a base with its section's other datums (0x11eac8)
                    let accessor = format!("wpl_at_{:08x}", matches[0] + BASE);
                    let reference = if m.get(3).is_some() { format!("((const {} *){accessor}())", &m[1]) } else { format!("(*(const {} *){accessor}())", &m[1]) };
                    out.push_str(&format!(
                        "{}const void *{accessor}({}); /* wpl: was {} */\n#define {} {reference}\n",
                        if c { "extern " } else { "extern \"C\" " },
                        if c { "void" } else { "" },
                        was,
                        &m[2]
                    ));
                    datums.push((String::new(), matches[0], 'a', wanted.len() as u32));
                    continue;
                }
                eprintln!("{path}: {} has {} retail addresses in 0x{rva:x} ({:x?}); placed after the replica", &m[2], matches.len(), &matches);
            } else {
                eprintln!("{path}: {} is not a float aggregate; placed after the replica", &m[2]);
            }
            // with no retail address, out of the replica's way: grouped sections sort after the plain .rdata
            out.push_str(&format!("#pragma const_seg(\".wpld\")\n{line}\n"));
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    (out, datums)
}

/// The constants retail's code at `rva` loads off a `lis` base (directly, or through an `addi` from it):
/// {rva: (size, kind)}, kind f (lfs), d (lfd), w/h/b (integer loads). A straight scan: a register keeps its base
/// until an instruction writes it (a call ends r3, its result).
fn inline_bctr_table_end(pe: &[u8], rva: i64, size: i64, k_start: i64) -> i64 {
    let n_words = size / 4;
    let fn_lo = BASE + rva;
    let fn_hi = fn_lo + size;
    let mut k = k_start;
    while k < n_words {
        let at = (rva + 4 * k) as usize;
        let jva = u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) as i64;
        if (jva & 3) == 0 && fn_lo <= jva && jva < fn_hi {
            k += 1;
        } else {
            break;
        }
    }
    if k - k_start >= 2 { k } else { k_start }
}

/// The addresses `ld rD,d(rB)` reads off a `lis`/`addi` base, as pointer-kind reaches (string literal homing only:
/// scan_constants keeps its own view of what a datum is).
fn scan_doubleword_loads(pe: &[u8], rva: i64, size: i64, out: &mut BTreeMap<i64, (u32, char)>) {
    let mut base: [Option<i64>; 32] = [None; 32];
    for k in 0..size / 4 {
        let at = (rva + 4 * k) as usize;
        let w = u32::from_be_bytes(pe[at..at + 4].try_into().unwrap());
        let (op, rd, ra) = (w >> 26, ((w >> 21) & 31) as usize, ((w >> 16) & 31) as usize);
        let d = (w & 0xFFFF) as u16 as i16 as i64;
        match op {
            15 if ra == 0 => base[rd] = Some((d << 16) & 0xFFFF_FFFF),
            14 if ra != 0 => base[rd] = base[ra].map(|b| (b + d) & 0xFFFF_FFFF),
            58 if w & 3 == 0 => {
                if let Some(b) = base[ra] {
                    let addr = ((b + (d & !3)) & 0xFFFF_FFFF) - BASE;
                    if addr >= 0 && (addr as usize) < pe.len() {
                        out.entry(addr).or_insert((0, 'p'));
                    }
                }
                base[rd] = None;
            }
            // stores, compares, branches and floating arithmetic write no general register
            10 | 11 | 16 | 17 | 19 | 36..=39 | 44..=47 | 49 | 51..=55 | 59 | 62 | 63 => {}
            18 => {
                if w & 1 != 0 {
                    base = [None; 32];
                }
            }
            20..=29 => base[ra] = None,
            31 => {
                base[rd] = None;
                base[ra] = None;
            }
            _ => base[rd] = None,
        }
    }
}

fn scan_constants(pe: &[u8], rva: i64, size: i64, out: &mut BTreeMap<i64, (u32, char)>) {
    let mut base: [Option<i64>; 32] = [None; 32];
    let mut next_k = 0i64;
    while next_k < size / 4 {
        let k = next_k;
        next_k += 1;
        let at = (rva + 4 * k) as usize;
        let w = u32::from_be_bytes(pe[at..at + 4].try_into().unwrap());
        if w == 0x4e800420 {
            next_k = inline_bctr_table_end(pe, rva, size, next_k);
            continue;
        }
        let (op, rd, ra) = (w >> 26, ((w >> 21) & 31) as usize, ((w >> 16) & 31) as usize);
        let d = (w & 0xFFFF) as u16 as i16 as i64;
        match op {
            15 if ra == 0 => base[rd] = Some((d << 16) & 0xFFFF_FFFF),
            14 if ra != 0 => {
                // a pointer off the base (`addi rD,rB,lo`): an aggregate's address, kind p (no size of its own)
                if let Some(b) = base[ra] {
                    let addr = ((b + d) & 0xFFFF_FFFF) - BASE;
                    if addr >= 0 && (addr as usize) < pe.len() {
                        out.entry(addr).or_insert((0, 'p'));
                    }
                }
                base[rd] = base[ra].map(|b| (b + d) & 0xFFFF_FFFF)
            }
            32 | 34 | 40 | 42 | 48 | 50 => {
                if ra != 0 {
                    if let Some(b) = base[ra] {
                        let kind = match op {
                            48 => (4, 'f'),
                            50 => (8, 'd'),
                            32 => (4, 'w'),
                            40 | 42 => (2, 'h'),
                            _ => (1, 'b'),
                        };
                        // a load says what the datum is, over a pointer seen first; an aligned floating load upgrades an integer load too
                        let addr = ((b + d) & 0xFFFF_FFFF) - BASE;
                        if addr >= 0 && (addr as usize) < pe.len() {
                            let e = out.entry(addr).or_insert(kind);
                            let aligned_fp = (kind.1 == 'f' && addr % 4 == 0) || (kind.1 == 'd' && addr % 8 == 0);
                            if e.1 == 'p' || (aligned_fp && matches!(e.1, 'w' | 'h' | 'b')) {
                                *e = kind;
                            }
                        }
                    }
                }
                if op < 48 {
                    base[rd] = None;
                }
            }
            // stores, compares, branches and floating arithmetic write no general register
            10 | 11 | 16 | 17 | 19 | 36..=39 | 44..=47 | 49 | 51..=55 | 59 | 63 => {}
            18 => {
                if w & 1 != 0 {
                    // only the result: a register the code reads after the call without writing it survived it (LTCG
                    // knew the callee: 0x538ea0 keeps r8, a pool base, across 0xaf9f0)
                    for r in [3] {
                        base[r] = None;
                    }
                }
            }
            // rotates and logical immediates write rA
            20..=29 => base[ra] = None,
            31 => {
                let xo = (w >> 1) & 0x3FF;
                match xo {
                    0 | 32 => {}
                    24 | 26 | 28 | 58 | 60 | 124 | 284 | 316 | 412 | 444 | 476 | 536 | 792 | 824 | 922 | 954 | 986 => base[ra] = None,
                    151 | 183 | 215 | 247 | 407 | 439 | 663 | 695 | 727 | 759 | 918 | 983 | 662 | 150 => {}
                    _ => base[rd] = None,
                }
            }
            _ => {
                base[rd] = None;
                base[ra] = None;
            }
        }
    }
}

/// Section cuts at both ends of each floating datum (the `lfs`/`lfd` targets in `constants`) in [low, high) that `skip`
/// does not exclude, except where a cut would fall inside one of `intervals` (a range retail's code reaches off one
/// base, or a datum). Retail's literals are separate objects: a function loading two that share no base gets a `lis`
/// for each (0x32ccc8: 4.2441316f, 0.53051645f, +-0.62831855f at 0x820587f0..0x8205893c), while a replica section
/// holding both lets LTCG pool them under one `addi` base. WPL_LITERAL_CUTS=0: none.
fn literal_cuts(constants: &BTreeMap<i64, (u32, char)>, intervals: &[(i64, i64)], low: i64, high: i64, skip: impl Fn(i64) -> bool) -> Vec<i64> {
    if std::env::var("WPL_LITERAL_CUTS").is_ok_and(|v| v == "0") {
        return Vec::new();
    }
    let blocked = |c: i64| intervals.iter().any(|&(a, b)| a < c && c < b);
    let mut cuts = Vec::new();
    for (&a, &(_, k)) in constants.range(low..high) {
        let size = match k {
            'f' if a % 4 == 0 => 4,
            'd' if a % 8 == 0 => 8,
            _ => continue,
        };
        if skip(a) {
            continue;
        }
        // a section starts at its contents' largest alignment: the literal alone, then the bytes after it up to the
        // next 8- and 16-byte boundaries (filler pieces no larger than their alignment), so no section is padded
        // and nothing moves; a literal one of whose cuts would split a datum or a base range keeps its section
        let end = a + size;
        let mut own = vec![a, end, (end + 7) & !7, (end + 16 - 1) & !15];
        own.dedup();
        own.retain(|&c| low < c && c < high);
        if own.iter().all(|&c| !blocked(c)) {
            cuts.extend(own);
        } else if std::env::var("WPL_LITERAL_CUTS").is_ok_and(|v| v == "debug") {
            let by: Vec<String> = intervals.iter().filter(|&&(x, y)| own.iter().any(|&c| x < c && c < y)).map(|(x, y)| format!("{x:#x}..{y:#x}")).collect();
            eprintln!("literal cuts: {a:#x} kept with its neighbours (inside {})", by.join(" "));
        }
    }
    cuts
}

/// The address ranges retail's code at `rva` reaches off an `addi`-formed base: for each `addi rD,rB,lo` off a `lis`
/// base, [lowest, highest + size) of the datums loaded through rD. Only such a base needs its datums in one section
/// (their displacements are offsets from one symbol); loads straight off a `lis` carry each symbol's own low half,
/// and c2 shares a `lis` between unrelated symbols (0x8206xxxx: .rdata literals and .data), which needs nothing.
fn scan_addi_groups(pe: &[u8], rva: i64, size: i64, out: &mut Vec<(i64, i64)>) {
    // per register: its value and, for an addi-formed base, the index of that addi
    let mut base: [Option<(Option<i64>, i64)>; 32] = [None; 32];
    let mut groups: BTreeMap<i64, (i64, i64)> = BTreeMap::new();
    let mut next_k = 0i64;
    while next_k < size / 4 {
        let k = next_k;
        next_k += 1;
        let at = (rva + 4 * k) as usize;
        let w = u32::from_be_bytes(pe[at..at + 4].try_into().unwrap());
        if w == 0x4e800420 {
            next_k = inline_bctr_table_end(pe, rva, size, next_k);
            continue;
        }
        let (op, rd, ra) = (w >> 26, ((w >> 21) & 31) as usize, ((w >> 16) & 31) as usize);
        let d = (w & 0xFFFF) as u16 as i16 as i64;
        let mut written = vec![rd];
        match op {
            15 if ra == 0 => {
                base[rd] = Some((None, (d << 16) & 0xFFFF_FFFF));
                continue;
            }
            14 if ra != 0 => {
                base[rd] = base[ra].map(|(g, b)| (Some(g.unwrap_or(k)), (b + d) & 0xFFFF_FFFF));
                continue;
            }
            32 | 34 | 40 | 42 | 48 | 50 => {
                if let Some((Some(g), b)) = base.get(ra).copied().flatten().filter(|_| ra != 0) {
                    let a = ((b + d) & 0xFFFF_FFFF) - BASE;
                    let n = match op {
                        50 => 8,
                        40 | 42 => 2,
                        34 => 1,
                        _ => 4,
                    };
                    let e = groups.entry(g).or_insert((a, a + n));
                    e.0 = e.0.min(a);
                    e.1 = e.1.max(a + n);
                }
                if op >= 48 {
                    written.clear();
                }
            }
            10 | 11 | 16 | 17 | 19 | 36..=39 | 44..=47 | 49 | 51..=55 | 59 | 63 => written.clear(),
            18 => written = if w & 1 != 0 { vec![3] } else { Vec::new() },
            20..=29 => written = vec![ra],
            _ => written = vec![rd, ra],
        }
        for r in written {
            base[r] = None;
        }
    }
    out.extend(groups.into_values());
}

/// The address ranges retail's code at `rva` reaches off one base register: for each `lis` (and the `addi`s from
/// it), [lowest, highest + size) of the datums loaded through it. A replica section must not split one: LTCG shares
/// a base only within one section.
fn scan_groups(pe: &[u8], rva: i64, size: i64, out: &mut Vec<(i64, i64)>) {
    // per register: the index of the lis its base comes from, and its value
    let mut base: [Option<(i64, i64)>; 32] = [None; 32];
    let mut groups: BTreeMap<i64, (i64, i64)> = BTreeMap::new();
    let mut next_k = 0i64;
    while next_k < size / 4 {
        let k = next_k;
        next_k += 1;
        let at = (rva + 4 * k) as usize;
        let w = u32::from_be_bytes(pe[at..at + 4].try_into().unwrap());
        if w == 0x4e800420 {
            next_k = inline_bctr_table_end(pe, rva, size, next_k);
            continue;
        }
        let (op, rd, ra) = (w >> 26, ((w >> 21) & 31) as usize, ((w >> 16) & 31) as usize);
        let d = (w & 0xFFFF) as u16 as i16 as i64;
        let mut written = vec![rd];
        match op {
            15 if ra == 0 => {
                base[rd] = Some((k, (d << 16) & 0xFFFF_FFFF));
                continue;
            }
            14 if ra != 0 => {
                base[rd] = base[ra].map(|(g, b)| (g, (b + d) & 0xFFFF_FFFF));
                continue;
            }
            32 | 34 | 40 | 42 | 48 | 50 => {
                if let Some((g, b)) = base.get(ra).copied().flatten().filter(|_| ra != 0) {
                    let a = ((b + d) & 0xFFFF_FFFF) - BASE;
                    let n = match op {
                        50 => 8,
                        40 | 42 => 2,
                        34 => 1,
                        _ => 4,
                    };
                    let e = groups.entry(g).or_insert((a, a + n));
                    e.0 = e.0.min(a);
                    e.1 = e.1.max(a + n);
                }
                if op >= 48 {
                    written.clear();
                }
            }
            10 | 11 | 16 | 17 | 19 | 36..=39 | 44..=47 | 49 | 51..=55 | 59 | 63 => written.clear(),
            18 => {
                // a call ends only its result (as in scan_constants)
                written = if w & 1 != 0 { vec![3] } else { Vec::new() };
            }
            20..=29 => written = vec![ra],
            31 => written = vec![rd, ra],
            _ => written = vec![rd, ra],
        }
        for r in written {
            base[r] = None;
        }
    }
    out.extend(groups.into_values());
}

/// A /GL unit holding retail's .rdata bytes [low, high): each constant as a typed datum at its address, each name
/// the components reference there as an `extern "C"` datum at its address, retail's bytes between them as unsigned
/// char arrays (which no float literal unifies with), all kept alive from .data. LTCG lays /GL data out in
/// definition order but aligns larger arrays and packs later small datums into the holes, so filler that starts off
/// a 16-byte boundary is cut into pieces no larger than its alignment until the boundary. Returns the source and
/// the /ALTERNATENAME pairs for names that are not C identifiers.
fn replica_source(
    pe: &[u8],
    low: i64,
    high: i64,
    constants: &BTreeMap<i64, (u32, char)>,
    names: &BTreeMap<i64, Vec<String>>,
    spans: &BTreeMap<i64, i64>,
    cuts: &[i64],
    extras: &[(u64, bool)],
    strings: &[i64],
    apart: &HashSet<i64>,
    value_accessors: &BTreeMap<i64, bool>,
    address_aliases: &HashSet<i64>,
    scalar_aliases: &[scalar_aliases::Alias],
    suffix: &str,
) -> (String, Vec<(String, String)>) {
    let mut text = String::from("// wpl: retail's .rdata, recreated so LTCG lays its constants out where retail has them\n");
    let mut keep: Vec<String> = Vec::new();
    let mut reads: Vec<String> = Vec::new();
    let mut alternates: Vec<(String, String)> = Vec::new();
    let mut accessors: Vec<String> = Vec::new();
    let alignment = |a: i64| -> i64 { if a % 16 == 0 { 16 } else { a & a.wrapping_neg() } };
    let bytes = |from: i64, to: i64| -> String { pe[from as usize..to as usize].iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(",") };
    // each replica section from a cut to the next: LTCG shares a base only inside one section, and pools a datum only
    // near its section's start, as retail's per-translation-unit contributions to .rdata allowed
    let section_of = |a: i64| cuts.iter().filter(|&&c| c <= a).count();
    let switch = |text: &mut String, current: &mut usize, a: i64| {
        let s = section_of(a);
        if s != *current {
            *current = s;
            text.push_str(&format!("#pragma const_seg(\".rdata$a{s:05}\")\n"));
        }
    };
    let mut current = usize::MAX;
    let fill = |text: &mut String, keep: &mut Vec<String>, current: &mut usize, mut from: i64, to: i64| {
        while from < to {
            let next_cut = cuts.iter().copied().find(|&c| c > from).unwrap_or(i64::MAX).min(to);
            let n = if alignment(from) == 16 { next_cut - from } else { alignment(from).min(next_cut - from) };
            switch(text, current, from);
            text.push_str(&format!("const unsigned char wpl_f_{:08x}[{n}] = {{{}}};\n", from + BASE, bytes(from, from + n)));
            keep.push(format!("(void *)wpl_f_{:08x}", from + BASE));
            from += n;
        }
    };
    // the boundaries: only emitted constant kinds ('f', 'd', 's', 'a') and names, in address order
    // (non-emitted 'p'/'w'/'h'/'b' entries must not truncate an adjacent float/double's 4/8-byte window, e.g. 0x22dbf after 0x22dbc)
    let mut events: BTreeMap<i64, (Option<(u32, char)>, Vec<String>)> = BTreeMap::new();
    for (&a, &c) in constants.range(low..high) {
        if matches!(c.1, 'f' | 'd' | 's' | 'a') {
            events.entry(a).or_default().0 = Some(c);
        }
    }
    for (&a, n) in names.range(low..high) {
        events.entry(a).or_default().1 = n.clone();
    }
    let addresses: Vec<i64> = events.keys().copied().collect();
    let mut cursor = low;
    for (k, &address) in addresses.iter().enumerate() {
        if address < cursor {
            continue;
        }
        let limit = addresses.get(k + 1).copied().unwrap_or(high).min(high).min(cuts.iter().copied().find(|&c| c > address).unwrap_or(i64::MAX));
        let (constant, symbol_names) = &events[&address];
        // the C name this datum is defined under, and alternate names for the rest
        let c_name = symbol_names.first().map(|n| {
            let plain = !n.is_empty() && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !n.starts_with(|c: char| c.is_ascii_digit());
            if plain { n.clone() } else { format!("wpl_n_{:08x}", address + BASE) }
        });
        for n in symbol_names {
            if Some(n) != c_name.as_ref() {
                alternates.push((n.clone(), c_name.clone().unwrap()));
            }
        }
        let at = address as usize;
        let typed = constant.and_then(|(size, kind)| {
            let (linkage, name) = match &c_name {
                Some(n) => ("extern \"C\" ", n.clone()),
                None if apart.contains(&address) => ("extern \"C\" ", format!("wpl_c_{:08x}", address + BASE)),
                None => ("", format!("wpl_c_{:08x}", address + BASE)),
            };
            let line = match kind {
                'f' if address % 4 == 0 => {
                    let v = f32::from_bits(u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()));
                    // its exact value: f32's shortest form can round past FLT_MAX in decimal (3.4028235e38f), which
                    // the compiler rejects as too big (0x106b50)
                    v.is_finite().then(|| format!("{linkage}const float {name} = {:e}f;\n", v as f64))
                }
                'd' if address % 8 == 0 => {
                    let v = f64::from_bits(u64::from_be_bytes(pe[at..at + 8].try_into().unwrap()));
                    v.is_finite().then(|| format!("{linkage}const double {name} = {v:e};\n"))
                }
                _ => None,
            };
            line.map(|l| (l, name, size as i64))
        });
        if let Some((line, name, size)) = typed {
            if address + size > limit {
                continue;
            }
            fill(&mut text, &mut keep, &mut current, cursor, address);
            switch(&mut text, &mut current, address);
            for alias in scalar_aliases.iter().filter(|alias| alias.address == address) {
                scalar_aliases::emit(alias, &format!(".rdata$a{current:05}"), &mut text, &mut accessors);
            }
            text.push_str(&line);
            // read, as the judge's pool units read theirs: a datum only kept by its address is no literal's home
            if apart.contains(&address) && c_name.is_none() {
                // (kept by its address only: no literal's home)
                keep.push(format!("(void *)&{name}"));
            } else {
                reads.push(if size == 8 { format!("    d[{}] = {name};", reads.len()) } else { format!("    f[{}] = {name};", reads.len()) });
            }
            // a unit's constant read from this datum by value (see redirect_constants)
            if let Some(&double) = value_accessors.get(&address).filter(|&&d| (if d { 8 } else { 4 }) == size) {
                let ty = if double { "double" } else { "float" };
                accessors.push(format!("extern \"C\" {ty} wpl_v_{:08x}() {{ return {name}; }}\n", address + BASE));
            }
            cursor = address + size;
        } else if let (Some((_, 's')), None, Some(&n)) = (constant, &c_name, spans.get(&address)) {
            // a source's string literal: its own datum (retail's literal was a symbol of its own) and its accessor
            let bound = high.min(cuts.iter().copied().find(|&c| c > address).unwrap_or(i64::MAX));
            if address + n > bound {
                continue;
            }
            // with its zero padding to the next 4-byte boundary (a 2-byte filler between two literals was laid out
            // 4-aligned and moved the next one, 0x5dd0c8)
            let padded = ((address + n + 3) & !3).min(limit).min(bound);
            let n = if (address + n..padded).all(|a| pe[a as usize] == 0) { padded - address } else { n };
            // (whole words only: an external datum of odd size or place is padded by the linker and moves the rest,
            // 8 bytes at 0x8203d258 in the whole program; such a literal stays inside the filler)
            if address % 4 != 0 || n % 4 != 0 || n < 4 {
                continue;
            }
            fill(&mut text, &mut keep, &mut current, cursor, address);
            switch(&mut text, &mut current, address);
            let name = format!("wpl_s_{:08x}", address + BASE);
            // (external: LTCG pools no external datum, and retail reaches each literal with a lis of its own; c2 auto-aligns
            // >= 64-byte char arrays to 8 bytes, so when retail's literal starts at % 8 == 4, e.g. a 62-byte wchar_t[31]
            // padded to 64 at 0x8204eebc, emit a 4-byte head for the symbol and fill the rest to preserve order)
            let head = if n >= 64 && address % 8 != 0 { 4 } else { n };
            text.push_str(&format!("extern \"C\" const unsigned char {name}[{head}] = {{{}}};\n", bytes(address, address + head)));
            keep.push(format!("(void *){name}"));
            if head < n {
                fill(&mut text, &mut keep, &mut current, address + head, address + n);
            }
            accessors.push(format!("extern \"C\" const void *wpl_at_{:08x}() {{ return {name}; }}\n", address + BASE));
            cursor = address + n;
        } else if let (Some((_, 'a')), None, Some(&n)) = (constant, &c_name, spans.get(&address)) {
            if address_aliases.contains(&address) || scalar_aliases.iter().any(|a| a.address == address) {
                let bound = high.min(cuts.iter().copied().find(|&c| c > address).unwrap_or(i64::MAX));
                if address + n > bound { continue; }
                // c2 can pool even a four-byte byte array as a float. Bundle
                // the following duplicate float when it has no public name;
                // otherwise external linkage keeps this alias out of pooling.
                let adjacent = address + n;
                let bundle = n == 4 && address + 8 <= bound
                    && constants.get(&adjacent) == Some(&(4, 'f'))
                    && apart.contains(&adjacent) && !names.contains_key(&adjacent);
                let n = if bundle { 8 } else { n };
                let linkage = if n == 4 { "extern \"C\" " } else { "" };
                fill(&mut text, &mut keep, &mut current, cursor, address);
                switch(&mut text, &mut current, address);
                for alias in scalar_aliases.iter().filter(|a| a.address == address) {
                    scalar_aliases::emit(alias, &format!(".rdata$a{current:05}"), &mut text, &mut accessors);
                }
                let name = format!("wpl_a_{:08x}", address + BASE);
                text.push_str(&format!("{linkage}const unsigned char {name}[{n}] = {{{}}};\n", bytes(address, address + n)));
                keep.push(format!("(void *){name}"));
                accessors.push(format!("extern \"C\" const void *wpl_at_{:08x}() {{ return {name}; }}\n", address + BASE));
                cursor = address + n;
                continue;
            }
            // a source's aggregate: an internal float datum (its values known to LTCG) and its accessor
            let floats: Option<Vec<String>> = (0..n / 4)
                .map(|k| {
                    let v = f32::from_bits(u32::from_be_bytes(pe[at + 4 * k as usize..at + 4 * k as usize + 4].try_into().unwrap()));
                    v.is_finite().then(|| format!("{:e}f", v as f64))
                })
                .collect();
            // (its fields' own loads inside it are no limit; a section cut is)
            let bound = high.min(cuts.iter().copied().find(|&c| c > address).unwrap_or(i64::MAX));
            let Some(floats) = floats.filter(|_| n % 4 == 0 && address + n <= bound) else { continue };
            fill(&mut text, &mut keep, &mut current, cursor, address);
            switch(&mut text, &mut current, address);
            let name = format!("wpl_a_{:08x}", address + BASE);
            if n == 4 {
                // one float: read, so it stays the home of its value's literals too
                if apart.contains(&address) {
                    // (another datum of its value is the literals' home: external, kept by its address only)
                    text.push_str(&format!("extern \"C\" const float {name} = {};\n", floats[0]));
                    keep.push(format!("(void *)&{name}"));
                } else {
                    text.push_str(&format!("const float {name} = {};\n", floats[0]));
                    reads.push(format!("    f[{}] = {name};", reads.len()));
                }
                accessors.push(format!("extern \"C\" const void *wpl_at_{:08x}() {{ return &{name}; }}\n", address + BASE));
                if value_accessors.get(&address) == Some(&false) {
                    accessors.push(format!("extern \"C\" float wpl_v_{:08x}() {{ return {name}; }}\n", address + BASE));
                }
            } else {
                text.push_str(&format!("const float {name}[{}] = {{{}}};\n", n / 4, floats.join(",")));
                keep.push(format!("(void *){name}"));
                accessors.push(format!("extern \"C\" const void *wpl_at_{:08x}() {{ return {name}; }}\n", address + BASE));
            }
            cursor = address + n;
        } else if let Some(name) = c_name {
            fill(&mut text, &mut keep, &mut current, cursor, address);
            switch(&mut text, &mut current, address);
            // a source's aggregate covers all its bytes (the code's loads of its fields are inside it)
            let n = match spans.get(&address) {
                Some(&span) => span,
                None if alignment(address) == 16 => limit - address,
                None => alignment(address).min(limit - address),
            };
            text.push_str(&format!("extern \"C\" const unsigned char {name}[{n}] = {{{}}};\n", bytes(address, address + n)));
            keep.push(format!("(void *){name}"));
            cursor = address + n;
        }
    }
    fill(&mut text, &mut keep, &mut current, cursor, high);
    text.push_str("#pragma const_seg()\n");
    // homes for the literals the program uses that no replica datum has: else LTCG mints `__real@` copies into
    // the plain .rdata, in front of the replica
    if !extras.is_empty() {
        text.push_str("#pragma const_seg(\".wpld\")\n");
        for &(bits, double) in extras {
            if double {
                let v = f64::from_bits(bits);
                text.push_str(&format!("const double wpl_m_{bits:016x} = {v:e};\n"));
                reads.push(format!("    d[{}] = wpl_m_{bits:016x};", reads.len()));
            } else {
                let v = f32::from_bits(bits as u32);
                text.push_str(&format!("const float wpl_m_{bits:08x} = {:e}f;\n", v as f64));
                reads.push(format!("    f[{}] = wpl_m_{bits:08x};", reads.len()));
            }
        }
        text.push_str("#pragma const_seg()\n");
    }
    // an aggregate a source reaches whose address lies inside another datum here (0x993f0's DAT_8203aaec, a field of
    // the identity matrix at 0x8203aac8): its accessor returns that datum's address plus the offset
    {
        let defined_re = regex::Regex::new(r"(?m)^const (unsigned char|float|double) (wpl_[fca]_([0-9a-f]{8}))(?:\[(\d+)\])?").unwrap();
        let mut emitted: Vec<(i64, i64, String, bool)> = defined_re
            .captures_iter(&text)
            .map(|m| {
                let start = i64::from_str_radix(&m[3], 16).unwrap() - BASE;
                let unit = match &m[1] { "unsigned char" => 1, "float" => 4, _ => 8 };
                let count = m.get(4).map_or(1, |c| c.as_str().parse::<i64>().unwrap());
                (start, unit * count, m[2].to_string(), m.get(4).is_some())
            })
            .collect();
        emitted.sort();
        let wanted: Vec<i64> = constants.range(low..high).filter(|(_, &(_, k))| k == 'a').map(|(&a, _)| a).chain(strings.iter().copied().filter(|a| (low..high).contains(a))).collect();
        for address in wanted {
            if accessors.iter().any(|a| a.contains(&format!("wpl_at_{:08x}(", address + BASE))) {
                continue;
            }
            if let Some((start, _, name, array)) = emitted.iter().rev().find(|(s, n, _, _)| *s <= address && address < s + n) {
                let base = if *array { name.clone() } else { format!("&{name}") };
                accessors.push(format!("extern \"C\" const void *wpl_at_{:08x}() {{ return (const char *){base} + {}; }}\n", address + BASE, address - start));
            }
        }
        // (a unit constant's value inside another datum here: read through that datum's address)
        for (&address, &double) in value_accessors.range(low..high) {
            if accessors.iter().any(|a| a.contains(&format!("wpl_v_{:08x}(", address + BASE))) {
                continue;
            }
            if let Some((start, _, name, array)) = emitted.iter().rev().find(|(s, n, _, _)| *s <= address && address < s + n) {
                let ty = if double { "double" } else { "float" };
                let base = if *array { name.clone() } else { format!("&{name}") };
                accessors.push(format!("extern \"C\" {ty} wpl_v_{:08x}() {{ return *(const {ty} *)((const char *){base} + {}); }}\n", address + BASE, address - start));
            }
        }
    }
    // the accessors, outside retail's .text should one stay out of line
    if !accessors.is_empty() {
        text.push_str(&format!("#pragma code_seg(\".wplt\")\n{}#pragma code_seg()\n", accessors.concat()));
    }
    // (at the end of the image with the sources' own data: in .data it would move retail's zeroed globals)
    text.push_str("#pragma data_seg(\".wplw\")\n");
    if keep.is_empty() {
        keep.push("0".into());
    }
    text.push_str(&format!("extern \"C\" void *wpl_keep{suffix}[{}] = {{\n    {}\n}};\n", keep.len(), keep.join(",\n    ")));
    text.push_str(&format!("#pragma code_seg(\".wplt\")\nextern \"C\" {}void wpl_keep_constants{suffix}(float *f, double *d)\n{{\n{}\n}}\n#pragma code_seg()\n", if std::env::var("WPL_IMPORTS").is_ok() { "" } else { "__declspec(dllexport) " }, reads.join("\n")));
    (text, alternates)
}

/// How often retail's code loads each floating datum (lfs/lfd off a lis base), over every retail function, and
/// whether as a double.
fn retail_float_loads(pe: &[u8], extents: &HashMap<i64, i64>) -> HashMap<i64, (usize, bool)> {
    let mut loads: HashMap<i64, (usize, bool)> = HashMap::new();
    for (&r, &n) in extents.iter() {
        let mut seen: BTreeMap<i64, (u32, char)> = BTreeMap::new();
        scan_constants(pe, r, n, &mut seen);
        for (a, (_, k)) in seen {
            if k == 'f' || k == 'd' {
                let e = loads.entry(a).or_insert((0, k == 'd'));
                e.0 += 1;
            }
        }
    }
    loads
}

/// Each floating value's home in retail: of the datums of that value retail loads, the one it loads most. A native
/// object's literal `__real@<bits>` is a COMDAT the linker folds into one copy: retail's is this home.
fn literal_homes(pe: &[u8], loads: &HashMap<i64, (usize, bool)>, rdata: (i64, i64), below: i64) -> HashMap<(u64, bool), i64> {
    let mut best: HashMap<(u64, bool), (usize, i64)> = HashMap::new();
    for (&a, &(n, double)) in loads {
        if a < rdata.0 || a + 8 > rdata.1 {
            continue;
        }
        let at = a as usize;
        let key = if double { (u64::from_be_bytes(pe[at..at + 8].try_into().unwrap()), true) } else { (u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) as u64, false) };
        // (below > 0: a copy under it, in the native objects' part of .rdata, wins over any above it)
        let n = if below > 0 && a < below { n + (1 << 32) } else { n };
        let e = best.entry(key).or_insert((0, a));
        if n > e.0 || (n == e.0 && a < e.1) {
            *e = (n, a);
        }
    }
    best.into_iter().map(|(k, (_, a))| (k, a)).collect()
}

fn compile_environment(sh: &Shell) -> Env {
    Env::Only(vec![
        ("PATH".into(), "/usr/bin:/bin".into()),
        ("HOME".into(), std::env::var("HOME").unwrap_or_default()),
        ("LANG".into(), "C.UTF-8".into()),
        ("WINEDEBUG".into(), "-all".into()),
        ("WINEDLLOVERRIDES".into(), "winemenubuilder.exe=d".into()),
        ("WINEPREFIX".into(), sh.shard_prefix(0).to_string_lossy().into_owned()),
    ])
}

/// One function of the program: its source, whether that is its own record's (placed at the retail address), the
/// record's symbol.
struct Function {
    source: String,
    record: bool,
    symbol: Option<String>,
}

fn link(sh: &Shell, work: &Path, rsp: &str, arguments: &[String]) -> String {
    let (command, environment) = link_command(sh, work, rsp, arguments);
    wine_run(&command, work, &environment)
}

/// link_sparse_bss's first step writes LTCG's code here (also the speculative link's argument for that step).
const SPARSE_LTCG_OUT: &str = "/LTCGOUT:sparse-ltcg.obj";

/// `first`: the log of the first step when a speculative link already made it (its object and map are in `work`).
/// `folds`: the ICF folds (icf_folds.rs) the native relink makes, checked against retail's bytes (`pe`) after it.
#[allow(clippy::too_many_arguments)]
fn link_sparse_bss(sh: &Shell, work: &Path, arguments: &[String], overlays: &[sparse_bss::Overlay], first: Option<String>, gl_owners: &HashMap<String, PathBuf>, folds: &[icf_folds::Fold], placed_init_dtors: &HashSet<String>, pe: &[u8]) -> String {
    use lift_rs::tools::shell::coff::{externalize, read_coff, remove_numbered, rename_section, section_comdat_info};
    let object_path = |argument: &str| -> Option<PathBuf> {
        if !argument.to_ascii_lowercase().ends_with(".obj") { return None; }
        Some(if let Some(path) = argument.strip_prefix("Z:") { PathBuf::from(path.replace('\\', "/")) }
            else { work.join(argument) })
    };
    let gl: HashSet<_> = arguments.iter().filter_map(|a| object_path(a)).filter(|p| {
        fs::read(p).is_ok_and(|b| b.starts_with(&[0, 0, 255, 255]))
    }).collect();
    let gl_names: HashSet<_> = gl.iter().filter_map(|p| p.file_name().and_then(|n| n.to_str()).map(str::to_string)).collect();
    let output = work.join("sparse-ltcg.obj");
    let first_log = match first {
        Some(log) => log,
        None => {
            let _ = fs::remove_file(&output);
            let mut compile = arguments.to_vec();
            compile.push(SPARSE_LTCG_OUT.into());
            link(sh, work, "link-ltcg.rsp", &compile)
        }
    };
    if first_log.contains(" fatal error ") { return first_log; }
    let object = fs::read(&output).unwrap_or_else(|e| fail(&format!("sparse BSS: LTCG did not produce its native object: {e}")));
    let object = sparse_bss::split_object(&object, overlays).unwrap_or_else(|e| fail(&e));
    // (an ICF fold of a body the link keeps: the first step's map lists it, as /OPT:REF left it; retail's linker
    // folded what /OPT:REF kept. A body nothing references is not linked, so nothing places or folds it)
    let first_map = fs::read_to_string(work.join("wpl.map")).unwrap_or_default();
    let linked_functions: HashSet<&str> = first_map.lines().filter_map(|line| {
        let words: Vec<_> = line.split_whitespace().collect();
        (words.len() >= 5 && words[0].contains(':') && words[3] == "f").then(|| words[1])
    }).collect();
    let (kept, unlinked): (Vec<icf_folds::Fold>, Vec<icf_folds::Fold>) = folds.iter().cloned().partition(|f| linked_functions.contains(f.name.as_str()));
    for f in &unlinked {
        eprintln!("ICF fold: {} ({}) at {:#x}: not linked (nothing references it), not folded", f.name, f.source, f.rva + 0x8200_0000);
    }
    let (object, folded) = icf_folds::fold_object(&object, &kept).unwrap_or_else(|e| fail(&e));
    // External inline function-local static destructors (`??__F<var>@?<scope>??...`) live in `.text$yd`;
    // rename their sections to `.text` so `/ORDER` places them at their retail RVA inside `.text`.
    let object = if !placed_init_dtors.is_empty() {
        let parsed = read_coff(&object);
        let secs: BTreeSet<usize> = parsed
            .symbols
            .values()
            .filter(|s| s.storage == 2 && (s.section > 0 || s.section < -2) && placed_init_dtors.contains(&s.name))
            .map(|s| s.section as u16 as usize)
            .filter(|n| parsed.sections.get(n).is_some_and(|sec| sec.name == ".text$yc" || sec.name == ".text$yd"))
            .collect();
        let mut out = object;
        for sec_n in secs {
            out = rename_section(&out, sec_n, ".text");
        }
        out
    } else {
        object
    };
    let generated = read_coff(&object);
    let generated_definitions: HashSet<_> = generated.symbols.values().filter(|s| {
        s.storage == 2 && generated.sections.contains_key(&(s.section as u16 as usize)) && s.kind & 0x20 != 0
    }).map(|s| s.name.clone()).collect();
    let final_object = work.join("sparse-placed.obj");
    fs::write(&final_object, object).unwrap();

    // LTCG's chosen COMDATs can outrank an earlier native weak definition.
    // Retain those choices when relinking the generated native object last.
    let map = fs::read_to_string(work.join("wpl.map")).unwrap_or_default();
    let gl_winners: HashSet<_> = map.lines().filter_map(|line| {
        let words: Vec<_> = line.split_whitespace().collect();
        (words.len() >= 5 && words[3] == "f" && gl_names.contains(*words.last().unwrap()))
            .then(|| words[1].to_string())
    }).collect();
    let fold_targets: indexmap::IndexMap<String, String> = folded.iter().map(|d| (d.fold.name.clone(), d.fold.placed.clone())).collect();
    let directory = work.join("sparse-native-inputs");
    fs::create_dir_all(&directory).unwrap();
    let mut native = Vec::new();
    for argument in arguments {
        let Some(path) = object_path(argument) else { native.push(argument.clone()); continue; };
        if gl.contains(&path) { continue; }
        let bytes = fs::read(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        let parsed = read_coff(&bytes);
        let targets: indexmap::IndexMap<_, _> = parsed.symbols.values().filter(|s| {
            s.storage == 2 && (s.section > 0 || s.section < -2) && gl_winners.contains(&s.name) && generated_definitions.contains(&s.name)
                && parsed.sections[&(s.section as u16 as usize)].flags & (CODE | COMDAT) == (CODE | COMDAT)
        }).map(|s| (s.name.clone(), s.name.clone())).collect();
        let needs_fold_rebind = !fold_targets.is_empty()
            && parsed.symbols.values().any(|s| s.section == 0 && s.storage == 2 && fold_targets.contains_key(&s.name));
        if targets.is_empty() && !needs_fold_rebind { native.push(argument.clone()); continue; }
        let bytes = if !targets.is_empty() {
            let mut dropped: BTreeSet<_> = parsed.symbols.values().filter(|s| targets.contains_key(&s.name)).map(|s| s.section as u16 as usize).collect();
            let associations = section_comdat_info(&bytes);
            loop {
                let before = dropped.len();
                for (&number, &(selection, parent)) in &associations {
                    if selection == 5 && dropped.contains(&(parent as usize)) { dropped.insert(number); }
                }
                if before == dropped.len() { break; }
            }
            let bytes = externalize(&bytes, &targets).unwrap_or_else(|e| fail(&e));
            let associated: Vec<_> = dropped.into_iter().filter(|n| associations.get(n).is_some_and(|&(selection, _)| selection == 5)).collect();
            remove_numbered(&bytes, &associated)
        } else {
            bytes
        };
        let bytes = if needs_fold_rebind {
            icf_folds::rename_undefined(bytes, &fold_targets).unwrap_or_else(|e| fail(&e))
        } else {
            bytes
        };
        let patched_directory = directory.join(native.len().to_string());
        fs::create_dir_all(&patched_directory).unwrap();
        let patched = patched_directory.join(path.file_name().unwrap());
        fs::write(&patched, bytes).unwrap();
        native.push(windows(&patched));
    }
    native.push(windows(&final_object));
    eprintln!("sparse BSS: {} compiler layouts split into retail contributions; relinking native output", overlays.len());
    let log = link(sh, work, "link.rsp", &native);
    if !log.contains(" fatal error ") {
        let path = work.join("wpl.map");
        let linked = fs::read_to_string(&path).unwrap_or_else(|e| fail(&format!("sparse BSS native map: {e}")));
        // (a COMDAT the LTCG map gives another /GL module, credited to its `// @address` owner: a /GL object of this
        // link, its file name the only one of that name, whose IL names the function)
        let gl_name_count: HashMap<&str, usize> = gl.iter().filter_map(|p| p.file_name().and_then(|n| n.to_str())).fold(HashMap::new(), |mut m, n| {
            *m.entry(n).or_default() += 1;
            m
        });
        let mut owners: HashMap<String, String> = HashMap::new();
        for line in map.lines() {
            let words: Vec<_> = line.split_whitespace().collect();
            if words.len() < 6 || words[3] != "f" || words[4] != "i" || !gl_names.contains(*words.last().unwrap()) {
                continue;
            }
            let Some(path) = gl_owners.get(words[1]).filter(|p| gl.contains(*p)) else { continue };
            let Some(file) = path.file_name().and_then(|n| n.to_str()) else { continue };
            if file == *words.last().unwrap() || gl_name_count.get(file) != Some(&1) {
                continue;
            }
            let name = words[1].as_bytes();
            if fs::read(path).is_ok_and(|b| b.windows(name.len()).any(|w| w == name)) {
                owners.insert(words[1].to_string(), file.to_string());
            }
        }
        let (restored, credited) = sparse_bss::restore_map_owners(&map, &linked, &generated_definitions, &owners).unwrap_or_else(|e| fail(&e));
        for (name, from, owner) in &credited {
            eprintln!("/GL owner: {name}: LTCG compiled {from}'s COMDAT copy, credited to its owner {owner}");
        }
        fs::write(work.join("sparse-ltcg.map"), &map).unwrap();
        fs::write(work.join("sparse-native.map"), &linked).unwrap();
        fs::write(path, restored).unwrap();
        // (each folded body against retail's bytes at its rva, relocated with this image's addresses)
        let rows = icf_folds::check(&folded, &linked, pe).unwrap_or_else(|e| fail(&e));
        for row in &rows {
            let c: Vec<&str> = row.split('\t').collect();
            eprintln!("ICF fold: {} ({}) is {} ({}) at {}: {} bytes, {} relocations, equal to retail's", c[2], c[3], c[4], c[5], c[0], c[1], c[6]);
        }
        let mut tsv = String::from("rva\tsize\tfolded_symbol\tfolded_source\tkept_symbol\tkept_source\trelocations\n");
        tsv.extend(rows.iter().map(|r| format!("{r}\n")));
        fs::write(work.join("icf-folds.tsv"), tsv).unwrap();
    }
    log
}

/// The linker's command line and environment for a link in `work` (its response file `rsp` written there).
fn link_command(sh: &Shell, work: &Path, rsp: &str, arguments: &[String]) -> (Vec<String>, Env) {
    fs::write(work.join(rsp), arguments.iter().map(|a| format!("{a}\n")).collect::<String>()).unwrap();
    let environment = Env::Extend(vec![
        ("WINEPREFIX".into(), sh.shard_prefix(0).to_string_lossy().into_owned()),
        ("WINEDEBUG".into(), "-all".into()),
    ]);
    warm_wine(&environment);
    // the patched linker (fastlink: same output, many times faster under Wine) unless WPL_STOCK_LINK=1
    let fast = if std::env::var("WPL_STOCK_LINK").is_ok() { None } else { lift_rs::tools::shell::fastlink::linker(&sh.xdk, &sh.root.join("local/xdk-fastlink")) };
    let linker = fast.unwrap_or_else(|| sh.xdk.join("link.exe"));
    (vec!["wine".to_string(), linker.to_string_lossy().into_owned(), format!("@{rsp}")], environment)
}

// The speculative final link. The final link's arguments and the files wpl writes for it (the blobs, the replica,
// order.txt, ...) come from the probe's results, and for a small change to the program those are the same as an
// earlier run's. So while the probe runs, the final link already runs with the arguments and generated files of the
// last run that linked the same objects (local/wpl/spec/<key>: the probe's object list), in work/spec. When this run
// has written its own, the speculative link is kept only if it is the same link: the same arguments, every generated
// file byte-identical, every other file it names (this run's objects, the libraries) unchanged since it started.
// Otherwise it is discarded and the final link runs as before; the output is the same either way. Off with
// WPL_NO_SPEC=1, and in cold builds (LTCG_NO_CACHE=1: nothing from an earlier run).

/// Speculation on (WPL_NO_SPEC unset, not a cold build).
fn spec_enabled() -> bool {
    std::env::var("WPL_NO_SPEC").is_err() && std::env::var("LTCG_NO_CACHE").map_or(true, |v| v != "1")
}

/// The file a link argument names, if any: (`/ORDER:@` or "", its path; a relative name is in `work`).
fn argument_file(a: &str, work: &Path) -> Option<(&'static str, PathBuf)> {
    if let Some(r) = a.strip_prefix("/ORDER:@") {
        return Some(("/ORDER:@", work.join(r)));
    }
    if a.starts_with('/') {
        return None;
    }
    match a.strip_prefix("Z:") {
        Some(r) => Some(("", PathBuf::from(r.replace('\\', "/")))),
        None => Some(("", work.join(a))),
    }
}

/// The final link's arguments in a form that does not depend on the run: a file wpl wrote in `work` after the probe
/// (`{GEN}name`), and the work and tree directories (`{WORK}`, `{ROOT}`); with the generated files (name, path) and
/// every other file named. None when two generated files share a name.
fn spec_form(arguments: &[String], work: &Path, root: &Path, probed: &HashSet<PathBuf>) -> Option<(Vec<String>, Vec<(String, PathBuf)>, Vec<PathBuf>)> {
    let (w, r) = (windows(work), windows(root));
    let (mut form, mut generated, mut in_place) = (Vec::new(), Vec::new(), Vec::new());
    let mut names = HashSet::new();
    for a in arguments {
        match argument_file(a, work) {
            Some((prefix, p)) if p.starts_with(work) && !probed.contains(&p) => {
                let name = p.file_name()?.to_string_lossy().into_owned();
                if !names.insert(name.clone()) {
                    return None;
                }
                form.push(format!("{prefix}{{GEN}}{name}"));
                generated.push((name, p));
            }
            f => {
                in_place.extend(f.map(|(_, p)| p));
                form.push(a.replace(&w, "{WORK}").replace(&r, "{ROOT}"));
            }
        }
    }
    Some((form, generated, in_place))
}

/// The cache entry for a probe's objects, placed function symbols, and spliced data layout.
fn spec_key(
    probe_objects: &[String],
    placed: &[(i64, String)],
    rdata_ranges: &HashMap<String, (i64, i64)>,
    data_syms: &HashMap<String, i64>,
    work: &Path,
    root: &Path,
) -> String {
    let (w, r) = (windows(work), windows(root));
    let mut list: Vec<String> = probe_objects.iter().map(|o| o.replace(&w, "{WORK}").replace(&r, "{ROOT}")).collect();
    list.push("---placed---".into());
    for (rva, sym) in placed {
        list.push(format!("{rva:x}\t{sym}"));
    }
    list.push("---rdata---".into());
    let mut rr: Vec<(i64, i64)> = rdata_ranges.values().copied().collect();
    rr.sort_unstable();
    for (lo, hi) in rr {
        list.push(format!("{lo:x}-{hi:x}"));
    }
    list.push("---data---".into());
    let mut ds: Vec<(&str, i64)> = data_syms.iter().map(|(k, &v)| (k.as_str(), v)).collect();
    ds.sort_unstable();
    for (k, v) in ds {
        list.push(format!("{v:x}\t{k}"));
    }
    for env_k in ["WPL_OBJECTS_FIRST", "WPL_OBJECTS_LAST", "WPL_SLICE_DATA"] {
        if let Ok(val) = std::env::var(env_k) {
            list.push(format!("{env_k}={val}"));
        }
    }
    if std::env::var("WPL_IMPORTS").is_ok() {
        list.push("WPL_IMPORTS=1".into());
    }
    let text = list.join("\n");
    // (what the key is made of, kept beside the entry by spec_remember: two runs that should share an entry and do
    // not can be compared)
    if spec_enabled() {
        let _ = fs::write(work.join("spec-key.txt"), &text);
    }
    lift_rs::tools::shell::sha256::sha256_hex(text.as_bytes())
}

/// Each file's size, modification time and SHA-256 (None: one is missing).
fn spec_stamps(paths: &[PathBuf]) -> Option<Vec<(PathBuf, u64, std::time::SystemTime, String)>> {
    paths
        .par_iter()
        .map(|p| {
            let m = fs::metadata(p).ok()?;
            let bytes = fs::read(p).ok()?;
            Some((p.clone(), m.len(), m.modified().ok()?, lift_rs::tools::shell::sha256::sha256_hex(&bytes)))
        })
        .collect()
}

/// A directory's files, then the directory, each removed by name (a cache entry: `files/` and its own files).
fn spec_remove(dir: &Path) {
    for d in [dir.join("files"), dir.to_path_buf()] {
        for e in fs::read_dir(&d).into_iter().flatten().flatten() {
            if e.file_type().is_ok_and(|t| t.is_file()) {
                let _ = fs::remove_file(e.path());
            }
        }
        let _ = fs::remove_dir(&d);
    }
}

struct Speculation {
    dir: PathBuf,
    form: Vec<String>,
    stamps: Vec<(PathBuf, u64, std::time::SystemTime, String)>,
    run: std::thread::JoinHandle<String>,
    started: std::time::Instant,
}

/// The speculative final link, started from the cache entry `key`, if there is one. `sparse`: this run's final link
/// is link_sparse_bss's first step (the same arguments and /LTCGOUT), so that is the link speculated.
fn speculate(sh: &Shell, work: &Path, root: &Path, key: &str, sparse: bool) -> Option<Speculation> {
    let entry = root.join("local/wpl/spec").join(key);
    let form: Vec<String> = fs::read_to_string(entry.join("arguments.txt")).ok()?.lines().map(String::from).collect();
    let dir = work.join("spec");
    fs::create_dir_all(&dir).ok()?;
    for e in fs::read_dir(&dir).ok()?.flatten() {
        if e.file_type().is_ok_and(|t| t.is_file()) {
            let _ = fs::remove_file(e.path());
        }
    }
    let (w, r) = (windows(work), windows(root));
    let (mut arguments, mut in_place) = (Vec::new(), Vec::new());
    for f in &form {
        if let Some(i) = f.find("{GEN}") {
            let name = &f[i + "{GEN}".len()..];
            fs::copy(entry.join("files").join(name), dir.join(name)).ok()?;
            arguments.push(format!("{}{name}", &f[..i]));
        } else {
            let a = f.replace("{WORK}", &w).replace("{ROOT}", &r);
            match argument_file(&a, work) {
                // (a relative name is a generated file: it would resolve in work/spec)
                Some(_) if !a.starts_with("Z:") => return None,
                Some((_, p)) => in_place.push(p),
                None => {}
            }
            arguments.push(a);
        }
    }
    let stamps = spec_stamps(&in_place)?;
    let (command, environment) = if sparse {
        let mut compile = arguments.clone();
        compile.push(SPARSE_LTCG_OUT.into());
        link_command(sh, &dir, "link-ltcg.rsp", &compile)
    } else {
        link_command(sh, &dir, "link.rsp", &arguments)
    };
    let at = dir.clone();
    let run = std::thread::spawn(move || wine_run(&command, &at, &environment));
    Some(Speculation { dir, form, stamps, run, started: std::time::Instant::now() })
}

/// Whether the speculative link is the link `arguments` describe (Err: why not).
fn spec_check(s: &Speculation, work: &Path, root: &Path, arguments: &[String], probed: &HashSet<PathBuf>) -> Result<(), String> {
    let (form, generated, in_place) = spec_form(arguments, work, root, probed).ok_or("two generated files share a name")?;
    if form != s.form {
        let differ = form.iter().zip(&s.form).filter(|(a, b)| a != b).count() + form.len().abs_diff(s.form.len());
        return Err(format!("{differ} of {} arguments differ", form.len()));
    }
    if let Some((name, _)) = generated.iter().find(|(name, p)| fs::read(p).ok() != fs::read(s.dir.join(name)).ok()) {
        return Err(format!("{name} differs"));
    }
    if spec_stamps(&in_place).as_ref() != Some(&s.stamps) {
        return Err("an input changed since it started".into());
    }
    Ok(())
}

/// The finished speculative link's outputs moved into `work`, its response file written there as link() writes it,
/// and its log as a link in `work` prints it (None: it made no image).
fn spec_adopt(dir: &Path, log: &str, work: &Path, arguments: &[String]) -> Option<String> {
    if !dir.join("wpl.pe").exists() {
        return None;
    }
    fs::write(work.join("link.rsp"), arguments.iter().map(|a| format!("{a}\n")).collect::<String>()).unwrap();
    for f in ["wpl.pe", "wpl.map", "wpl.xdb", "wpl.lib", "wpl.exp"] {
        if dir.join(f).exists() {
            fs::rename(dir.join(f), work.join(f)).unwrap();
        }
    }
    Some(log.replace(&format!("{}\\", windows(dir)), &format!("{}\\", windows(work))))
}

/// The finished speculative first step of a sparse-BSS link moved into `work`: LTCG's native object and its map (and
/// whatever else that link wrote), its response file as link() writes it, and its log (None: it made no object).
fn spec_adopt_sparse(dir: &Path, log: &str, work: &Path, arguments: &[String]) -> Option<String> {
    if !dir.join("sparse-ltcg.obj").exists() || !dir.join("wpl.map").exists() {
        return None;
    }
    let rsp: String = arguments.iter().map(|a| format!("{a}\n")).chain(std::iter::once(format!("{SPARSE_LTCG_OUT}\n"))).collect();
    fs::write(work.join("link-ltcg.rsp"), rsp).unwrap();
    for f in ["sparse-ltcg.obj", "wpl.pe", "wpl.map", "wpl.xdb", "wpl.lib", "wpl.exp"] {
        if dir.join(f).exists() {
            fs::rename(dir.join(f), work.join(f)).unwrap();
        }
    }
    Some(log.replace(&format!("{}\\", windows(dir)), &format!("{}\\", windows(work))))
}

/// This run's final link, kept for the next run of the same objects (the newest 32 entries are kept).
fn spec_remember(work: &Path, root: &Path, key: &str, arguments: &[String], probed: &HashSet<PathBuf>) {
    let Some((form, generated, _)) = spec_form(arguments, work, root, probed) else { return };
    let base = root.join("local/wpl/spec");
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
    let fresh = base.join(format!(".new-{}-{nanos}", std::process::id()));
    if fs::create_dir_all(fresh.join("files")).is_err() {
        return;
    }
    let written = generated.iter().all(|(name, p)| fs::copy(p, fresh.join("files").join(name)).is_ok())
        && fs::write(fresh.join("arguments.txt"), form.iter().map(|a| format!("{a}\n")).collect::<String>()).is_ok();
    let _ = fs::rename(work.join("spec-key.txt"), fresh.join("key.txt"));
    let entry = base.join(key);
    let old = base.join(format!(".old-{}-{nanos}", std::process::id()));
    if !written || (entry.exists() && fs::rename(&entry, &old).is_err()) || fs::rename(&fresh, &entry).is_err() {
        spec_remove(&fresh);
    }
    spec_remove(&old);
    let mut entries: Vec<(std::time::SystemTime, PathBuf)> = fs::read_dir(&base)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()) && !e.file_name().to_string_lossy().starts_with('.') && e.file_name() != "rdata")
        .filter_map(|e| Some((e.metadata().ok()?.modified().ok()?, e.path())))
        .collect();
    entries.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, d) in entries.iter().skip(32) {
        spec_remove(d);
    }
}

/// The classes a source defines at file scope with member functions defined inside them: (name, body with
/// whitespace collapsed). LTCG keeps one body of an inline member for the whole program, so a class two sources
/// define differently (84 sources' own `c_flags`, an unsigned char or an unsigned long) gets one source's code in all.
fn inline_classes(text: &str) -> Vec<(String, String)> {
    use std::sync::LazyLock;
    static HEAD: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"\b(?:class|struct)\s+(\w+)\s*(?::[^{;()]*)?\{").unwrap());
    static MEMBER: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"\)\s*(?:const\s*)?\{").unwrap());
    let bytes = text.as_bytes();
    let depth = depths(bytes);
    let code = in_code(bytes);
    let mut out = Vec::new();
    for m in HEAD.captures_iter(text) {
        let whole = m.get(0).unwrap();
        let open = whole.end() - 1;
        if depth[whole.start()] != 0 || !code[whole.start()] {
            continue;
        }
        let mut end = open + 1;
        while end < bytes.len() && depth[end + 1] > 0 {
            end += 1;
        }
        let body = &text[open..(end + 1).min(text.len())];
        // (and every member it only declares defined in this source, Class::name: a member defined in another source
        // would no longer link once the class is renamed, c_load_screen_message's constructor)
        static DECLARED: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"(~?\w+)\s*\([^;{}()]*\)\s*(?:const\s*)?(=\s*0\s*)?;").unwrap());
        let class = &m[1];
        // (a pure virtual member needs no definition; a call inside an inline body looks like a declaration and keeps
        // the class's name: conservative)
        let all_here = DECLARED.captures_iter(body).all(|d| d.get(2).is_some() || text.contains(&format!("{class}::{}", &d[1])));
        if MEMBER.is_match(body) && all_here {
            out.push((m[1].to_string(), body.split_whitespace().collect::<Vec<_>>().join(" ")));
        }
    }
    out
}

/// work/layout.env: the layout a re-exec passes on (what it measured), for `--seed` to start a later run with.
fn save_layout(work: &Path, overrides: &[(String, String)]) {
    let mut values: BTreeMap<String, String> = ["WPL_DEDUP", "WPL_PRIVATE", "WPL_RDATA_EXTRA", "WPL_PDATA_EXTRA", "WPL_SIZES", "WPL_NOPREFIX", "WPL_RESIZED", "WPL_TAIL"]
        .iter()
        .filter_map(|k| std::env::var(k).ok().map(|v| (k.to_string(), v)))
        .collect();
    values.extend(overrides.iter().cloned());
    let _ = fs::write(work.join("layout.env"), values.iter().map(|(k, v)| format!("{k}={v}\n")).collect::<String>());
}

fn main() {
    const USAGE: &str = "usage: wpl [--work DIR] [--no-replica] [--clean] [--out TSV] [--seed DIR] [--support PATH ...] [--data-source PATH ...] [--source RVA=PATH ...] (--all | --all-records | --stubs-only | RVA...)";
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!("{USAGE}");
        return;
    }
    let (mut work, mut out, mut replica, mut all) = (None::<PathBuf>, None::<PathBuf>, true, false);
    // (--stubs-only: no function from source, every byte retail's: the full-image build's baseline, which must give back
    // retail's image; docs/PLAN-clean-decomp.md)
    let mut stubs_only = false;
    let mut overrides: Vec<(i64, String)> = Vec::new();
    let mut supports: Vec<String> = Vec::new();
    let mut data_sources: Vec<String> = Vec::new();
    let mut clean = false;
    let mut i = 0;
    while i < args.len() {
        let need_val = |flag: &str, idx: usize, v: &[String]| {
            if idx + 1 >= v.len() {
                eprintln!("wpl: {flag} requires an argument\n{USAGE}");
                std::process::exit(2);
            }
        };
        match args[i].as_str() {
            "--work" => {
                need_val("--work", i, &args);
                work = Some(PathBuf::from(args.remove(i + 1)));
                args.remove(i);
            }
            "--out" => {
                need_val("--out", i, &args);
                out = Some(PathBuf::from(args.remove(i + 1)));
                args.remove(i);
            }
            "--no-replica" => {
                replica = false;
                args.remove(i);
            }
            "--clean" => {
                clean = true;
                args.remove(i);
            }
            "--support" => {
                // PATH: a source with no function of retail's (a definition only to be inlined, an explicit
                // instantiation: c_flags_no_init<..>::test, end_match_write_stats 0x3eaca0) compiled into the program, its
                // out-of-line code outside retail's layout
                need_val("--support", i, &args);
                let v = args.remove(i + 1);
                args.remove(i);
                supports.push(v);
            }
            "--data-source" => {
                // PATH: a data-only translation unit (`from the records data`) owning placed retail data without
                // function records; compiled via unit_raw -> unit_data and placed at its retail data RVAs
                need_val("--data-source", i, &args);
                let v = args.remove(i + 1);
                args.remove(i);
                data_sources.push(v);
            }
            "--source" => {
                // RVA=PATH: that function's source is PATH (a draft) instead of its record's, to raw-check a draft
                need_val("--source", i, &args);
                let v = args.remove(i + 1);
                args.remove(i);
                if let Some((r, p)) = v.split_once('=') {
                    overrides.push((i64::from_str_radix(r.trim_start_matches("0x"), 16).unwrap_or_else(|_| fail(&format!("bad --source {v}"))), p.to_string()));
                }
            }
            "--seed" => {
                // a previous work folder's layout (layout.env: what its re-execs measured), so the first link is right
                need_val("--seed", i, &args);
                let dir = PathBuf::from(args.remove(i + 1));
                args.remove(i);
                for line in fs::read_to_string(dir.join("layout.env")).unwrap_or_default().lines() {
                    if let Some((k, v)) = line.split_once('=') {
                        // (WPL_SEED_SKIP=K,..: keys left out, WPL_RESIZED to measure the sizes again: it only grows along a
                        // chain of seeds, and a record fixed since stays out)
                        let skip = std::env::var("WPL_SEED_SKIP").unwrap_or_default();
                        if std::env::var(k).is_err() && !skip.split(',').any(|s| s == k) {
                            std::env::set_var(k, v);
                        }
                    }
                }
            }
            "--all-records" => {
                // (an env var, so re-execs keep it)
                std::env::set_var("WPL_ALL_RECORDS", "1");
                all = true;
                args.remove(i);
            }
            "--stubs-only" => {
                stubs_only = true;
                args.remove(i);
            }
            "--all" => {
                all = true;
                args.remove(i);
            }
            s if s.starts_with('-') => {
                eprintln!("wpl: unknown flag: {s}\n{USAGE}");
                std::process::exit(2);
            }
            _ => i += 1,
        }
    }
    if args.is_empty() && !all && overrides.is_empty() && data_sources.is_empty() && !stubs_only {
        eprintln!("{USAGE}");
        std::process::exit(2);
    }
    let sh = Shell::discover();
    let root = sh.root.clone();
    let work = work.unwrap_or_else(|| root.join("local/wpl"));
    fs::create_dir_all(work.join("srcs")).unwrap();
    let work = fs::canonicalize(&work).unwrap();
    lift_rs::tools::shell::use_private_tmpdir(&work);
    let image = sh.reference();
    let pe = &image.pe;
    let mut extents = sh.extents();
    // plain-compile records whose callees are all unknown to LTCG (set by the retry)
    let unknown_callees: HashSet<i64> = std::env::var("WPL_UNKNOWN_CALLEES").unwrap_or_default().split(',').filter_map(|r| i64::from_str_radix(r.trim().trim_start_matches("0x"), 16).ok()).collect();
    let names = sh.names();
    let ltcg = Ltcg::open(&root).unwrap_or_else(|e| fail(&format!("{e:?}")));

    // the records, by RVA and by source
    // (bfb.json `records`: the table with one record a line, or the older directory of one file a record)
    let records: BTreeMap<i64, Value> = lift_rs::tools::shell::read_record_values(&sh.records_dir())
        .into_iter()
        .filter_map(|v| {
            let rva = v["rva"].as_str().and_then(|r| i64::from_str_radix(r.trim_start_matches("0x"), 16).ok())?;
            Some((rva, v))
        })
        .collect();
    if records.is_empty() {
        fail(&format!("no records at {} (bfb.json `records`)", sh.records_dir().display()));
    }
    let by_source: HashMap<String, i64> = records.iter().filter_map(|(&r, v)| v["source"].as_str().map(|s| (s.to_string(), r))).collect();
    let seeds: Vec<i64> = if all {
        // (--all-records, WPL_ALL_RECORDS: the plain-compile records too, every recorded function in one program)
        records.iter().filter(|(_, v)| v["comparison"] == "ltcg_component" || std::env::var("WPL_ALL_RECORDS").is_ok()).map(|(&r, _)| r).collect()
    } else {
        args.iter().map(|a| i64::from_str_radix(a.trim_start_matches("0x"), 16).unwrap_or_else(|_| fail(&format!("bad rva {a}")))).collect()
    };

    // the program: the seeds and their components' functions, transitively
    let mut functions: BTreeMap<i64, Function> = BTreeMap::new();
    let mut queue: Vec<i64> = seeds.clone();
    // (WPL_PULL_RECORDS, the earlier model, given up 2026-10-13 for units only: a draft with no record of its own brings the records of its recorded direct callees, retail's call
    // targets in it, with their components, as a record brings the callees its component verified: LTCG then knows
    // them as retail's did, where they were retail's bytes; biped_dead_resurrect_update 0x386eb8 keeps a value in r8
    // across 0xb38f0)
    if std::env::var("WPL_STRICT").is_ok() && std::env::var("WPL_PULL_RECORDS").is_ok() {
        let mut brought = 0usize;
        for r in overrides.iter().map(|(r, _)| *r).filter(|r| !records.contains_key(r)) {
            for k in 0..extents.get(&r).copied().unwrap_or(0) / 4 {
                let a = (r + 4 * k) as usize;
                let w = u32::from_be_bytes(pe[a..a + 4].try_into().unwrap());
                if w >> 26 != 18 || w & 2 != 0 {
                    continue;
                }
                let d = (w & 0x03ff_fffc) as i64;
                let t = a as i64 + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d };
                if records.contains_key(&t) && !queue.contains(&t) {
                    queue.push(t);
                    brought += 1;
                }
            }
        }
        if brought > 0 {
            eprintln!("{brought} recorded callees of the drafts brought with their components");
        }
    }
    let mut standins: Vec<String> = Vec::new();
    while let Some(rva) = queue.pop() {
        let Some(record) = records.get(&rva) else { continue };
        let own = record["source"].as_str().unwrap_or_default().to_string();
        functions.entry(rva).or_insert_with(|| Function { source: own.clone(), record: true, symbol: record["symbol"].as_str().map(String::from) });
        // a funclet (an exception handler's code, 0x58a4cc) is emitted with its parent: the parent comes too; a
        // parent with no record of its own comes from the funclet's source, which defines it (0x581004)
        if let Some(parent) = record["funclet_of"].as_str().and_then(|p| i64::from_str_radix(p.trim_start_matches("0x"), 16).ok()) {
            if !records.contains_key(&parent) {
                functions.entry(parent).or_insert_with(|| Function { source: own.clone(), record: true, symbol: Some(format!("FUN_{:08x}", parent + BASE)) });
            } else if !functions.contains_key(&parent) {
                queue.push(parent);
            }
        }
        // (strict: the seeds alone, no record's component: every function no unit defines is retail's bytes,
        // which LTCG cannot see, and what a caller knows of a callee comes from the units only)
        if std::env::var("WPL_STRICT").is_ok() && std::env::var("WPL_PULL_RECORDS").is_err() {
            continue;
        }
        let members: Vec<String> = match record["component"].as_array() {
            Some(c) => c.iter().filter_map(|m| m["source"].as_str().map(String::from)).collect(),
            None => vec![own.clone()],
        };
        for s in members {
            let f = by_source.get(&s).copied().or_else(|| fs::read_to_string(root.join(&s)).ok().and_then(|t| source_rva(&s, &t)));
            let Some(f) = f else {
                standins.push(s);
                continue;
            };
            if records.contains_key(&f) {
                if functions.get(&f).map_or(true, |x| !x.record) {
                    functions.insert(f, Function { source: records[&f]["source"].as_str().unwrap().to_string(), record: true, symbol: records[&f]["symbol"].as_str().map(String::from) });
                    queue.push(f);
                }
            } else {
                functions.entry(f).or_insert(Function { source: s, record: false, symbol: None });
            }
        }
    }
    // a draft in place of a record's source (--source): the function counts as placed, its record's callees stay
    // (drafts: /GL, see known_gl)
    let mut replaced: HashMap<String, i64> = HashMap::new();
    let mut canon_cache: HashMap<&str, String> = HashMap::new();
    let mut dir_cache: HashMap<String, Vec<(String, i64)>> = HashMap::new();
    for (r, p) in &overrides {
        let path = canon_cache
            .entry(p.as_str())
            .or_insert_with(|| fs::canonicalize(p).unwrap_or_else(|e| fail(&format!("{p}: {e}"))).to_string_lossy().into_owned())
            .clone();
        match functions.get_mut(r) {
            Some(f) => {
                replaced.insert(path.clone(), *r);
                f.source = path
            }
            // (an unrecorded function: placed from the draft; its callees are what the other seeds bring, the rest retail)
            None => {
                // (its record's symbol, else the draft's own `// @address` name for it, else FUN_x: a member defined under its
                // decorated name was "absent", 0x4eb2a8)
                replaced.entry(path.clone()).or_insert(*r);
                let dirs = dir_cache.entry(path.clone()).or_insert_with(|| fs::read_to_string(&path).ok().map(|t| directive_list(&t)).unwrap_or_default());
                let own = dirs.iter().find(|(_, a)| a == r).map(|(n, _)| n.clone());
                let symbol = records.get(r).and_then(|v| v["symbol"].as_str().map(String::from)).or(own).unwrap_or_else(|| format!("FUN_{:08x}", r + BASE));
                functions.insert(*r, Function { source: path, record: true, symbol: Some(symbol) });
            }
        }
    }
    // (WPL_LIB_FUNCS=FILE, "rva<TAB>symbol" a line: functions the XDK libraries define, placed at their retail
    // addresses from the libraries on the link line (WPL_LINK_LIBS); their source is empty. docs/PLAN-clean-decomp.md)
    if let Ok(p) = std::env::var("WPL_LIB_FUNCS") {
        let dir = work.join("libfuncs");
        fs::create_dir_all(&dir).unwrap();
        for l in fs::read_to_string(p).unwrap_or_default().lines() {
            let Some((r, s)) = l.split_once('\t') else { continue };
            let Ok(r) = i64::from_str_radix(r.trim().trim_start_matches("0x"), 16) else { continue };
            let path = dir.join(format!("lib_{r:x}.c"));
            fs::write(&path, format!("/* {s}: defined by an XDK library */\n")).unwrap();
            functions.insert(r, Function { source: path.to_string_lossy().into_owned(), record: true, symbol: Some(s.trim().to_string()) });
        }
    }
    // (WPL_EXCLUDE: rvas left to retail's bytes, out of the program: to isolate a function the linker fails on)
    for r in std::env::var("WPL_EXCLUDE").unwrap_or_default().split(',').filter_map(|r| i64::from_str_radix(r.trim().trim_start_matches("0x"), 16).ok()) {
        functions.remove(&r);
    }
    // (WPL_RESIZED, set by the layout re-exec: placed functions an earlier link found at another size than retail's
    // with a placed function right after, which they moved: left to retail's bytes so their neighbours keep their
    // addresses, and reported "resized". 0x105678 linked 16 bytes long and moved 0x105700 and every function after it)
    let mut resized: Vec<(i64, String)> = Vec::new();
    for r in std::env::var("WPL_RESIZED").unwrap_or_default().split(',').filter_map(|r| i64::from_str_radix(r.trim().trim_start_matches("0x"), 16).ok()) {
        if let Some(f) = functions.remove(&r).filter(|f| f.record) {
            resized.push((r, f.symbol.unwrap_or_default()));
        }
    }
    let record_count = functions.values().filter(|f| f.record).count();
    // a parent's funclets come with it: its code includes them (0x205cc0 and 0x205dac)
    let funclet_records: Vec<(i64, i64)> = records
        .iter()
        .filter_map(|(&r, v)| v["funclet_of"].as_str().and_then(|p| i64::from_str_radix(p.trim_start_matches("0x"), 16).ok()).map(|p| (r, p)))
        .filter(|(r, p)| !functions.contains_key(r) && functions.get(p).is_some_and(|f| f.record))
        .collect();
    for (r, _) in funclet_records {
        functions.insert(r, Function { source: records[&r]["source"].as_str().unwrap_or_default().to_string(), record: true, symbol: records[&r]["symbol"].as_str().map(String::from) });
    }
    // funclet -> parent: not placed on its own (it has no symbol); its bytes follow its parent's
    let funclets: BTreeMap<i64, i64> = functions
        .iter()
        .filter(|(_, f)| f.record)
        .filter_map(|(&r, _)| records.get(&r).and_then(|v| v["funclet_of"].as_str()).and_then(|p| i64::from_str_radix(p.trim_start_matches("0x"), 16).ok()).map(|p| (r, p)))
        .filter(|(_, p)| functions.get(p).is_some_and(|f| f.record))
        .collect();
    // the sources with no function of retail's (a component's, or --support): in the program as stand-ins, keyed by
    // negative numbers, so their definitions resolve and LTCG inlines them; their out-of-line code goes to .wplt
    {
        // (a component list can name a source since replaced, src/a/sub_a5a00.c: only files that exist)
        // (a component's, only with WPL_COMPONENT_SUPPORT=1: taken in by default, real_math_globals.cpp and a weapons
        // source changed shared classes and the whole program lost a symbol, FUN_820dd230)
        // (a component's when it says `// @support`, or all with WPL_COMPONENT_SUPPORT=1)
        let all = std::env::var("WPL_COMPONENT_SUPPORT").is_ok();
        let mut extra: Vec<String> = standins.iter().filter(|s| fs::read_to_string(root.join(s)).is_ok_and(|t| all || t.lines().any(|l| l.trim() == "// @support"))).cloned().collect();
        for p in &supports {
            extra.push(fs::canonicalize(p).unwrap_or_else(|e| fail(&format!("{p}: {e}"))).to_string_lossy().into_owned());
        }
        extra.sort();
        extra.dedup();
        for (k, s) in extra.into_iter().enumerate() {
            functions.insert(-1 - k as i64, Function { source: s, record: false, symbol: None });
        }
    }
    let data_only_sources: HashSet<String> = {
        let mut out: Vec<String> = data_sources
            .iter()
            .map(|p| fs::canonicalize(p).unwrap_or_else(|e| fail(&format!("{p}: {e}"))).to_string_lossy().into_owned())
            .collect();
        out.sort();
        out.dedup();
        let mut set = HashSet::new();
        for (k, s) in out.into_iter().enumerate() {
            set.insert(s.clone());
            functions.insert(-1_000_000 - k as i64, Function { source: s, record: false, symbol: None });
        }
        set
    };
    eprintln!("{} seeds; program: {} functions, {} from their records, {} stand-ins", seeds.len(), functions.len(), record_count, functions.len() - record_count);
    if !standins.is_empty() {
        eprintln!("sources with no function (support sources, outside retail's layout): {standins:?}");
    }

    // scaffolding: each transformation a source needed to link and match here, by source (wpl.tsv's last column). The
    // real final build has none of them; WPL_STRICT=1 applies none (the retail data and layout stay: they go only
    // when everything is matched)
    let strict = std::env::var("WPL_STRICT").is_ok();
    let splice_data = strict && replica && std::env::var("WPL_IMPORTS").is_ok() && std::env::var("WPL_NO_SPLICE_DATA").is_err();
    let (mut data_names, data_direct_starts, data_owner_stems, owners_of_sym, owner_data_rva): (
        HashMap<String, i64>,
        BTreeMap<i64, HashSet<String>>,
        HashSet<String>,
        HashMap<String, HashSet<String>>,
        HashMap<(String, String), i64>,
    ) = {
        let mut votes: HashMap<String, HashMap<i64, i64>> = HashMap::new();
        let mut direct: HashMap<String, HashMap<i64, i64>> = HashMap::new();
        let mut direct_starts: BTreeMap<i64, HashSet<String>> = BTreeMap::new();
        let mut owner_stems: HashSet<String> = HashSet::new();
        let mut sym_owners: HashMap<String, HashSet<String>> = HashMap::new();
        let mut owner_votes: HashMap<(String, String), HashMap<i64, i64>> = HashMap::new();
        let mut owner_direct: HashMap<(String, String), HashMap<i64, i64>> = HashMap::new();
        for l in fs::read_to_string(root.join("metadata/matching/data-owners.tsv")).unwrap_or_default().lines().skip(1) {
            let c: Vec<&str> = l.split('\t').collect();
            let (Some(va), Some(v), Some(sym), Some(off)) = (c.first(), c.get(2), c.get(4), c.get(5)) else { continue };
            let (Ok(va), Ok(v), Ok(off)) = (i64::from_str_radix(va.trim_start_matches("0x"), 16), v.parse::<i64>(), off.parse::<i64>()) else { continue };
            if *sym == "-" || sym.is_empty() {
                continue;
            }
            *votes.entry(sym.to_string()).or_default().entry(va - off - BASE).or_default() += v;
            let ostem_opt = c.get(6).map(|o| {
                let tail = o.rsplit_once(':').map(|(_, t)| t).unwrap_or(o);
                tail.strip_suffix(".obj").unwrap_or(tail).to_string()
            }).filter(|s| !s.is_empty() && s != "-");
            if let Some(ref ostem) = ostem_opt {
                owner_stems.insert(ostem.clone());
                sym_owners.entry(sym.to_string()).or_default().insert(ostem.clone());
                *owner_votes.entry((ostem.clone(), sym.to_string())).or_default().entry(va - off - BASE).or_default() += v;
                if let Some(n) = plain_cpp_data_ident(sym) {
                    if n != *sym {
                        sym_owners.entry(n.to_string()).or_default().insert(ostem.clone());
                        *owner_votes.entry((ostem.clone(), n.to_string())).or_default().entry(va - off - BASE).or_default() += v;
                    }
                }
            }
            if off == 0 {
                *direct.entry(sym.to_string()).or_default().entry(va - BASE).or_default() += v;
                let entry = direct_starts.entry(va - BASE).or_default();
                if let Some(ostem) = ostem_opt {
                    *owner_direct.entry((ostem.clone(), sym.to_string())).or_default().entry(va - BASE).or_default() += v;
                    if let Some(n) = plain_cpp_data_ident(sym) {
                        if n != *sym {
                            *owner_direct.entry((ostem.clone(), n.to_string())).or_default().entry(va - BASE).or_default() += v;
                        }
                    }
                    entry.insert(ostem);
                }
            }
        }
        for (s, m) in direct {
            votes.insert(s, m);
        }
        for (k, m) in owner_direct {
            owner_votes.insert(k, m);
        }
        let decorated: HashMap<String, i64> = votes
            .into_iter()
            .filter_map(|(s, m)| {
                let best = *m.values().max()?;
                let mut tops = m.iter().filter(|(_, v)| **v == best);
                let (a, _) = tops.next()?;
                tops.next().is_none().then_some((s, *a))
            })
            .collect();
        let owner_resolved: HashMap<(String, String), i64> = owner_votes
            .into_iter()
            .filter_map(|(k, m)| {
                let best = *m.values().max()?;
                let mut tops = m.iter().filter(|(_, v)| **v == best);
                let (a, _) = tops.next()?;
                tops.next().is_none().then_some((k, *a))
            })
            .collect();
        let mut plain: HashMap<String, Option<i64>> = HashMap::new();
        for (s, &a) in &decorated {
            if let Some(n) = s.strip_prefix('?').and_then(|r| r.split_once("@@3")).map(|(n, _)| n).filter(|n| !n.contains('@') && !n.starts_with('?')) {
                let e = plain.entry(n.to_string()).or_insert(Some(a));
                if *e != Some(a) {
                    *e = None;
                }
            }
        }
        let mut all = decorated.clone();
        for (n, a) in plain {
            if let (Some(a), false) = (a, decorated.contains_key(&n)) {
                all.insert(n, a);
            }
        }
        (all, direct_starts, owner_stems, sym_owners, owner_resolved)
    };
    let mut scaffold: HashMap<String, BTreeSet<&'static str>> = HashMap::new();
    // prepare the sources as ltcg prepares a component's, with the constants redirected
    let mut texts: Vec<(i64, String, std::sync::Arc<String>)> = Vec::new();
    let mut redirected: Vec<(String, i64, char, u32)> = Vec::new();
    let mut string_addresses: Vec<(i64, i64)> = Vec::new();
    let mut unique_sources: Vec<String> = Vec::new();
    let mut rvas_by_source: HashMap<String, Vec<i64>> = HashMap::new();
    for (&rva, f) in &functions {
        let entry = rvas_by_source.entry(f.source.clone());
        if matches!(entry, std::collections::hash_map::Entry::Vacant(_)) {
            unique_sources.push(f.source.clone());
        }
        entry.or_default().push(rva);
    }
    let no_strings = std::env::var("WPL_NO_STRINGS").is_ok();
    struct PreparedSource {
        has_ltcg_dir: bool,
        rewritten: String,
        found: Vec<(String, i64, char, u32)>,
        strings: Vec<(i64, i64)>,
        dirs: Vec<(String, i64)>,
        unit_constants: Vec<UnitConstant>,
        scalar_aliases: Vec<scalar_aliases::Alias>,
        file_local: Vec<(String, String, i64)>,
    }
    let prepared_sources: HashMap<String, PreparedSource> = unique_sources
        .par_iter()
        .map(|src| {
            let text = fs::read_to_string(root.join(src)).unwrap_or_else(|e| fail(&format!("{src}: {e}")));
            let text = if splice_data { inject_splice_rdata(src, &text) } else { text };
            let has_ltcg_dir = text.contains("@ltcg-");
            // (the names it makes carry a hash of the path: the tree-relative path, so they are the same in every run's
            // directory. From an absolute path they changed each run, and with them two generated rdata sources and
            // their objects, so the speculative final link never matched)
            let stable = Path::new(src).strip_prefix(&root).map(|p| p.to_string_lossy().into_owned()).unwrap_or_else(|_| src.clone());
            let (text, scalar_aliases) = scalar_aliases::redirect(&stable, &text, pe, replica)
                .unwrap_or_else(|e| fail(&format!("{src}: {e}")));
            let (text, mut unit_found) = if replica {
                let section = lift_rs::pe::pe_sections(pe).into_iter().find(|s| s.name == ".rdata").unwrap();
                array_aliases::redirect(&text, pe, (section.va, section.va + section.rsize.min(section.vsize)), src.ends_with(".c"))
                    .unwrap_or_else(|e| fail(&format!("{src}: {e}")))
            } else { (text, Vec::new()) };
            let (text, scalar_found, unit_constants) = redirect_unit_constants(src, &text, pe, replica);
            unit_found.extend(scalar_found);
            let (rewritten, mut found) = if strict { (text, Vec::new()) } else { redirect_constants(src, &text, pe, &extents) };
            found.extend(unit_found);
            // (string literals at retail's copy of their bytes even in strict: where a literal lands is layout, which the
            // final link decides, not the source; a source names a string by its literal)
            let reached: HashSet<i64> = {
                let mut seen: BTreeMap<i64, (u32, char)> = BTreeMap::new();
                for g in &rvas_by_source[src] {
                    if let Some(&n) = extents.get(g) {
                        scan_constants(pe, *g, n, &mut seen);
                    }
                }
                seen.into_keys().collect()
            };
            // (strict: the literals stay as written; their retail addresses only tell the replica where each literal's own
            // datum is, and the link names LTCG's literal there, see literal_names)
            let (rewritten, strings) = match (no_strings, strict) {
                (true, _) => (rewritten, Vec::new()),
                (false, _) => redirect_strings(src, &rewritten, pe, &reached, strict),
            };
            // (strict: a placed file-local function under a name of its own, externalize_statics)
            let (rewritten, file_local) = if strict { externalize_statics(&rewritten, &rvas_by_source[src]) } else { (rewritten, Vec::new()) };
            for (old, new, rva) in &file_local {
                eprintln!("file-local function: {src}: {old} at {:#x} placed as {new}", rva + BASE);
            }
            let dirs: Vec<(String, i64)> = directive_list(&rewritten);
            (src.clone(), PreparedSource { has_ltcg_dir, rewritten, found, strings, dirs, unit_constants, scalar_aliases, file_local })
        })
        .collect();
    // (the file-local functions' link names, `<name>_wpl<rva>`, with the names their units give them: what wpl writes
    // for the tools after it (link.tsv, placed-alternates.tsv, ...) carries the unit's name, restore_file_local)
    let file_local_names: Vec<(String, String)> = {
        let mut v: Vec<(String, String)> = prepared_sources.values().flat_map(|p| p.file_local.iter().map(|(old, new, _)| (new.clone(), old.clone()))).collect();
        v.sort();
        v
    };
    // every @rdata unit's named constants a link may find misplaced (redirect_unit_constants)
    let mut unit_constants: Vec<UnitConstant> = Vec::new();
    let mut scalar_aliases: Vec<scalar_aliases::Alias> = Vec::new();
    for src in &unique_sources {
        let prep = &prepared_sources[src];
        if !prep.found.is_empty() {
            scaffold.entry(src.clone()).or_default().insert("constants");
        }
        if !prep.strings.is_empty() && !strict {
            scaffold.entry(src.clone()).or_default().insert("strings");
        }
        if prep.has_ltcg_dir {
            scaffold.entry(src.clone()).or_default().insert("ltcg-directive");
        }
        string_addresses.extend(prep.strings.iter().copied());
        redirected.extend(prep.found.iter().cloned());
        unit_constants.extend(prep.unit_constants.iter().cloned());
        scalar_aliases.extend(prep.scalar_aliases.iter().cloned());
    }
    // (one copy of a source's text, shared by all its functions: a copy for each function was 2.7 GB of the 3.2 GB
    // this process held, 17,945 functions in 1,095 units; lane MEM1, 2026-11-12)
    let mut shared_texts: HashMap<String, std::sync::Arc<String>> = HashMap::new();
    for (&rva, f) in &functions {
        let text = shared_texts.entry(f.source.clone()).or_insert_with(|| std::sync::Arc::new(prepared_sources[&f.source].rewritten.clone())).clone();
        texts.push((rva, f.source.clone(), text));
    }
    drop(shared_texts);
    let unique_texts: Vec<String> = unique_sources.iter().map(|s| prepared_sources[s].rewritten.clone()).collect();
    let rasterizer_curve_identifier = if splice_data {
        unique_sources.iter().find(|s| s.ends_with("tu/graphicslibxbox/rasterizer_main.cpp"))
            .map(|s| function_identifier_at(&prepared_sources[s].rewritten, 0x454350)
                .unwrap_or_else(|e| fail(&format!("{s}: {e}"))))
    } else {
        None
    };
    let rockall_data_identifiers = if splice_data {
        unique_sources.iter().find(|s| s.ends_with("tu/blamlibxbox/rockall_heap.cpp")
            && rvas_by_source[*s].iter().any(|r| functions.get(r).is_some_and(|f| f.record)))
            .map(|s| [0x72c4e4, 0x72c4f8, 0x72c6f8].iter()
                .map(|&rva| static_data_identifier_at(&prepared_sources[s].rewritten, rva)
                    .unwrap_or_else(|e| fail(&format!("{s}: {e}"))))
                .collect::<Vec<_>>())
    } else {
        None
    };
    // a record's other name: its source's `// @address` name. The source may define that (the decorated name, with an
    // /alternatename for the record's FUN_x, which /EXPORT does not follow: 0x120980) or the record's (0x211ea8);
    // the probe map says which
    // (strict: with no directive, retail's own name for it, local/debugnames/retail-names.tsv, when the source spells
    // its identifier: a unit defines its functions under their real names, as Bungie's source did)
    let retail_name_at: HashMap<i64, String> = if strict {
        fs::read_to_string(root.join("local/debugnames/retail-names.tsv"))
            .unwrap_or_default()
            .lines()
            .skip(1)
            .filter_map(|l| {
                let c: Vec<&str> = l.split('\t').collect();
                Some((i64::from_str_radix(c.first()?.trim_start_matches("0x"), 16).ok()?, c.get(6).filter(|n| !n.is_empty())?.to_string()))
            })
            .collect()
    } else {
        HashMap::new()
    };
    let mut address_names: HashMap<i64, String> = HashMap::new();
    for (rva, s, text) in &texts {
        // (strict: a directive that only repeats the default FUN_ name, as tumerge writes for every member, names
        // nothing: the real name applies, so a unit may rename its functions)
        let default = format!("FUN_{:08x}", rva + BASE);
        let directive = prepared_sources[s].dirs.iter().find(|(n, a)| a == rva && !(strict && *n == default)).map(|(n, _)| n.clone());
        // (the identifier: `?name@...`, a constructor's or destructor's class in `??0class@...`, or a C name)
        let spelled = |n: &str| -> String {
            let n = n.strip_prefix('?').map_or(n, |r| r.strip_prefix('?').map_or(r, |o| o.get(1..).unwrap_or("")));
            n.split('@').next().unwrap_or("").to_string()
        };
        let real = || retail_name_at.get(rva).filter(|n| { let i = spelled(n); !i.is_empty() && text.contains(&i) }).cloned();
        if let Some(n) = directive.or_else(real) {
            if functions[rva].record {
                address_names.insert(*rva, n);
            }
        }
    }
    // strict: the calls metadata/matching/opaque-calls.tsv keeps opaque, checked against the program before anything
    // is compiled (none, and nothing changes, when there is no table; opaque_calls.rs)
    let mut opaque_calls: Option<lift_rs::tools::ltcg::opaque_calls::Plan> = if strict {
        let mut names: HashMap<i64, Vec<String>> = HashMap::new();
        for (&r, f) in functions.iter().filter(|(&r, _)| r >= 0) {
            let v = names.entry(r).or_default();
            v.extend(f.symbol.iter().cloned());
            v.extend(address_names.get(&r).cloned());
        }
        let program = lift_rs::tools::ltcg::opaque_calls::Program {
            root: &root,
            pe,
            extents: &extents,
            sources: functions.iter().filter(|(&r, _)| r >= 0).map(|(&r, f)| (r, f.source.clone())).collect(),
            names,
        };
        lift_rs::tools::ltcg::opaque_calls::Plan::load(&program).unwrap_or_else(|e| fail(&e))
    } else {
        None
    };
    let mut keep = source::inlinable(&unique_texts);
    let mut w1_exempt: HashSet<String> = HashSet::new();
    // strict: a compiled function stays out of line (__declspec(noinline), see below) only where retail's code says
    // its callers called it: the program's other callers are retail's bytes here, which LTCG cannot see, and with
    // only a few callers in view it inlined what retail called from hundreds (c_bitstream's writers into 0x43bbe8).
    // A function some source uses in a body while none of that source's functions branch to it in retail was
    // inlined there by retail's LTCG: it is left to LTCG (kept inlinable), as in the real build
    if strict {
        let mut targets: HashMap<&str, HashSet<i64>> = HashMap::new();
        for (r, s, _) in &texts {
            let set = targets.entry(s.as_str()).or_default();
            for k in 0..extents.get(r).copied().unwrap_or(0) / 4 {
                let a = (r + 4 * k) as usize;
                let w = u32::from_be_bytes(pe[a..a + 4].try_into().unwrap());
                if w >> 26 == 18 && w & 2 == 0 {
                    let d = (w & 0x03ff_fffc) as i64;
                    set.insert(a as i64 + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d });
                }
            }
        }
        // The evidence is the whole retail image, the same whatever the build holds (a unit's verdict must not change
        // when another unit is accepted): a function retail's code branches to anywhere stays out of line, one it
        // never branches to is left to LTCG. (WPL_INLINE_RULE=sources: the compiled sources' own retail code only, as
        // first done; it let one unit's inlined call make another unit's out-of-line callers inline it)
        let called_anywhere: Option<HashSet<i64>> = (std::env::var("WPL_INLINE_RULE").as_deref() != Ok("sources")).then(|| {
            let mut called = HashSet::new();
            for s in image.sections.iter().filter(|s| s.flags & 0x20 != 0) {
                for a in (s.va..s.va + s.rsize.min(s.vsize)).step_by(4) {
                    let w = u32::from_be_bytes(pe[a as usize..a as usize + 4].try_into().unwrap());
                    if w >> 26 == 18 && w & 2 == 0 {
                        let d = (w & 0x03ff_fffc) as i64;
                        called.insert(a + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d });
                    }
                }
            }
            called
        });
        // (only sources with retail code of their own are evidence: a support source has none)
        let mut bodies: HashMap<&str, (&str, Vec<bool>)> = HashMap::new();
        if called_anywhere.is_none() {
            for (_, s, t) in texts.iter().filter(|(_, s, _)| targets.get(s.as_str()).is_some_and(|t| !t.is_empty())) {
                bodies.entry(s.as_str()).or_insert_with(|| (t.as_str(), in_body(t.as_bytes())));
            }
        }
        // walls1 (WALLS1_NOINLINE mixed, on with both): records retail inlined somewhere in the compiled program. A
        // compiled function's source body calls the record's name (directly, or through a helper of its source that
        // its retail code does not branch to, up to three levels) while its retail code does not branch to the record.
        // Such a record stays unmarked where only the const or qualified rule would newly mark it (an old mark stays):
        // a per-function noinline cannot give retail's mix of inlined and called sites (hkString::Rep::create, called
        // and inlined within hkString.cpp; c_rockall_heap::deallocate, called from 0x3b6e28 and inlined in
        // network_message_queue.cpp)
        let w1_mode = std::env::var("WALLS1_NOINLINE").unwrap_or_else(|_| "both".into());
        let mut w1_mixed: HashSet<i64> = HashSet::new();
        if w1_mode == "both" || w1_mode.split(',').any(|m| m == "mixed") {
            let ident_of = |n: &str| -> String {
                let n = n.strip_prefix('?').map_or(n, |r| r.strip_prefix('?').map_or(r, |o| o.get(1..).unwrap_or("")));
                // (w1d: a template's constructor, `??0?$hkPointerMapBase@K@@`, spells its class: 0x60dd40 calls clear)
                let i = n.split('@').next().unwrap_or("");
                i.strip_prefix("?$").unwrap_or(i).to_string()
            };
            let record_idents = |y: i64, f: &Function| -> Vec<String> {
                let mut names = vec![format!("FUN_{:08x}", y + BASE)];
                names.extend(f.symbol.clone());
                names.extend(address_names.get(&y).cloned());
                let mut v: Vec<String> = names.iter().map(|n| ident_of(n)).filter(|i| !i.is_empty() && i.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')).collect();
                v.sort();
                v.dedup();
                v
            };
            let mut by_ident: HashMap<String, Vec<i64>> = HashMap::new();
            for (&y, f) in functions.iter().filter(|(_, f)| f.record) {
                for i in record_idents(y, f) {
                    by_ident.entry(i).or_default().push(y);
                }
            }
            // (w1d: a member is inlined into a caller only by a source that knows its class: the class's name is in
            // that source's text. A bare name match let every `x.set(` of 84 units (c_synchronized_long::set ...)
            // make c_gui_queued_error::set 0x494598 "inlined somewhere", so post_error_with_custom_message inlined it)
            let mut classes: HashMap<i64, Vec<String>> = HashMap::new();
            for (&y, f) in functions.iter().filter(|(_, f)| f.record) {
                let mut names: Vec<String> = f.symbol.iter().cloned().collect();
                names.extend(address_names.get(&y).cloned());
                for n in &names {
                    let Some(r) = n.strip_prefix('?') else { continue };
                    let c = match r.strip_prefix('?') {
                        Some(o) if o.starts_with('0') || o.starts_with('1') => { let c = o[1..].split('@').next().unwrap_or(""); c.strip_prefix("?$").unwrap_or(c).to_string() },
                        Some(_) => continue,
                        None => {
                            let s = r.split('@').nth(1).unwrap_or("");
                            s.strip_prefix("?$").unwrap_or(s).to_string()
                        }
                    };
                    if !c.is_empty() && c.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        let v = classes.entry(y).or_default();
                        if !v.contains(&c) {
                            v.push(c);
                        }
                    }
                }
            }
            let w1_sources: HashMap<&str, (HashSet<String>, HashMap<String, Vec<String>>)> = unique_sources
                .par_iter()
                .map(|s| (s.as_str(), w1_source_calls(&prepared_sources[s].rewritten)))
                .collect();
            for (r, s, t) in &texts {
                let Some(fr) = functions.get(r).filter(|f| f.record) else { continue };
                let (words_in_src, def_called) = &w1_sources[s.as_str()];
                let own = record_idents(*r, fr);
                let mut called: HashSet<String> = HashSet::new();
                for i in &own {
                    if let Some(cs) = def_called.get(i) {
                        called.extend(cs.iter().cloned());
                    }
                }
                if called.is_empty() {
                    continue;
                }
                let mut branched: HashSet<i64> = HashSet::new();
                for k in 0..extents.get(r).copied().unwrap_or(0) / 4 {
                    let a = (r + 4 * k) as usize;
                    let w = u32::from_be_bytes(pe[a..a + 4].try_into().unwrap());
                    if w >> 26 == 18 && w & 2 == 0 {
                        let d = (w & 0x03ff_fffc) as i64;
                        branched.insert(a as i64 + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d });
                    }
                }
                let mut seen: HashSet<String> = called.iter().cloned().chain(own.iter().cloned()).collect();
                let mut frontier: Vec<String> = called.iter().cloned().collect();
                for _ in 0..3 {
                    let mut next = Vec::new();
                    for i in frontier {
                        if by_ident.get(&i).is_some_and(|ys| ys.iter().any(|y| branched.contains(y))) {
                            continue;
                        }
                        if let Some(cs) = def_called.get(&i) {
                            for c in cs {
                                if seen.insert(c.clone()) {
                                    called.insert(c.clone());
                                    next.push(c.clone());
                                }
                            }
                        }
                    }
                    frontier = next;
                }
                let ascii = t.is_ascii();
                for i in &called {
                    for &y in by_ident.get(i).into_iter().flatten() {
                        if y != *r && !branched.contains(&y) {
                            let known = match classes.get(&y) {
                                None => true,
                                Some(cs) => cs.iter().any(|c| {
                                    if ascii {
                                        words_in_src.contains(c)
                                    } else {
                                        regex::Regex::new(&format!(r"\b{}\b", regex::escape(c))).unwrap().is_match(t)
                                    }
                                }),
                            };
                            if known {
                                w1_mixed.insert(y);
                            }
                        }
                    }
                }
            }
            eprintln!("walls1: {} compiled functions inlined by retail somewhere in the compiled program (by their source bodies)", w1_mixed.len());
        }
        let mut inlinable = 0usize;
        let walls1_qual = { let v = std::env::var("WALLS1_NOINLINE").unwrap_or_else(|_| "both".into()); v == "both" || v.split(',').any(|m| m == "qual") };
        if walls1_qual && (w1_mode == "both" || w1_mode.split(',').any(|m| m == "mixed")) {
            let mut dtor_by_class: HashMap<String, Vec<i64>> = HashMap::new();
            for (&y, f) in functions.iter().filter(|(_, f)| f.record) {
                let mut syms: Vec<&str> = Vec::new();
                if let Some(s) = f.symbol.as_deref() {
                    syms.push(s);
                }
                if let Some(s) = address_names.get(&y).map(String::as_str) {
                    syms.push(s);
                }
                if let Some(ps) = prepared_sources.get(&f.source) {
                    for (dn, da) in &ps.dirs {
                        if *da == y {
                            syms.push(dn.as_str());
                        }
                    }
                }
                for sym in syms {
                    if let Some(rest) = sym.strip_prefix("??1") {
                        let raw_cls = rest.split('@').next().unwrap_or("");
                        let cls = raw_cls.strip_prefix("?$").unwrap_or(raw_cls);
                        if !cls.is_empty() && cls.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                            let list = dtor_by_class.entry(cls.to_string()).or_default();
                            if !list.contains(&y) {
                                list.push(y);
                            }
                        }
                    }
                }
            }
            if !dtor_by_class.is_empty() {
                let mut del_dtors: BTreeSet<(i64, String)> = BTreeSet::new();
                let mut consider_del = |sym: &str, rva: i64| {
                    let Some(rest) = sym.strip_prefix("??_G").or_else(|| sym.strip_prefix("??_E")) else { return };
                    let raw_cls = rest.split('@').next().unwrap_or("");
                    let cls = raw_cls.strip_prefix("?$").unwrap_or(raw_cls);
                    if dtor_by_class.contains_key(cls) {
                        del_dtors.insert((rva, cls.to_string()));
                    }
                };
                for (sym, &rva) in &names {
                    consider_del(sym, rva);
                }
                for (&rva, sym) in &address_names {
                    consider_del(sym, rva);
                }
                for (&rva, f) in &functions {
                    if let Some(sym) = f.symbol.as_deref() {
                        consider_del(sym, rva);
                    }
                }
                let mut dtor_kept = 0usize;
                for (del_rva, cls) in del_dtors {
                    let sz = extents.get(&del_rva).copied().unwrap_or(0);
                    if sz <= 0 || (del_rva as usize).saturating_add(sz as usize) > pe.len() {
                        continue;
                    }
                    let mut branched: HashSet<i64> = HashSet::new();
                    for k in 0..(sz / 4) {
                        let a = (del_rva + 4 * k) as usize;
                        let w = u32::from_be_bytes(pe[a..a + 4].try_into().unwrap());
                        if w >> 26 == 18 && w & 2 == 0 {
                            let d = (w & 0x03ff_fffc) as i64;
                            branched.insert(a as i64 + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d });
                        }
                    }
                    for &dtor_rva in &dtor_by_class[&cls] {
                        if dtor_rva != del_rva && !branched.contains(&dtor_rva) && keep.insert(format!("{cls}::~{cls}")) {
                            dtor_kept += 1;
                        }
                    }
                }
                if dtor_kept > 0 {
                    eprintln!("walls1: {dtor_kept} compiled destructors inlined by retail deleting destructors");
                }
            }
        }
        for (&y, f) in functions.iter().filter(|(_, f)| f.record) {
            let mut names = vec![format!("FUN_{:08x}", y + BASE)];
            names.extend(f.symbol.clone());
            names.extend(address_names.get(&y).cloned());
            // (the identifier a definition spells: a member's name, a constructor's class)
            let idents: BTreeSet<String> = names
                .iter()
                .map(|n| {
                    let n = n.strip_prefix('?').map_or(n.as_str(), |r| r.strip_prefix('?').map_or(r, |o| o.get(1..).unwrap_or("")));
                    n.split('@').next().unwrap_or("").to_string()
                })
                .filter(|i| !i.is_empty() && i.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
                .collect();
            let inlined = match &called_anywhere {
                Some(called) => !called.contains(&y),
                None => idents.iter().any(|i| {
                    let call = regex::Regex::new(&format!(r"\b{}\s*\(", regex::escape(i))).unwrap();
                    bodies.iter().any(|(s, (t, body))| call.find_iter(t).any(|m| body[m.start()]) && !targets.get(s).is_some_and(|set| set.contains(&y)))
                }),
            };
            if inlined && walls1_qual {
                // (walls1: a member's name is kept for its own class only, `C::name`, plus `~name` for unqualified
                // definitions: a never-called virtual c_bink_allocation::deallocate kept c_rockall_heap::deallocate
                // inlinable, which retail calls from 0x3b6e28)
                for n in &names {
                    let (ident, scope) = match n.strip_prefix('?') {
                        Some(r) => match r.strip_prefix('?') {
                            Some(o) => {
                                let cls = o.get(1..).unwrap_or("").split('@').next().unwrap_or("").to_string();
                                (cls.clone(), cls)
                            }
                            None => {
                                let mut parts = r.split('@');
                                let i = parts.next().unwrap_or("").to_string();
                                let s = parts.next().unwrap_or("");
                                (i, s.strip_prefix("?$").unwrap_or(s).to_string())
                            }
                        },
                        None => (n.split('@').next().unwrap_or("").to_string(), String::new()),
                    };
                    if ident.is_empty() || !ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        continue;
                    }
                    if !scope.is_empty() && scope.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        keep.insert(format!("{scope}::{ident}"));
                        keep.insert(format!("~{ident}"));
                    } else {
                        keep.insert(ident);
                    }
                }
                inlinable += 1;
                if std::env::var("WPL_SHOW_INLINED").is_ok() {
                    eprintln!("  inlined by retail somewhere: {:#x} {:?}", y, names);
                }
            } else if inlined {
                keep.extend(idents);
                inlinable += 1;
                if std::env::var("WPL_SHOW_INLINED").is_ok() {
                    eprintln!("  inlined by retail somewhere: {:#x} {:?}", y, names);
                }
            } else if w1_mixed.contains(&y) {
                // (walls1: called by retail and inlined by it in a compiled function: exempt from the new marks)
                for n in &names {
                    let (ident, scope) = match n.strip_prefix('?') {
                        Some(r) => match r.strip_prefix('?') {
                            Some(o) => {
                                let cls = o.get(1..).unwrap_or("").split('@').next().unwrap_or("").to_string();
                                (cls.clone(), cls)
                            }
                            None => {
                                let mut parts = r.split('@');
                                let i = parts.next().unwrap_or("").to_string();
                                let s = parts.next().unwrap_or("");
                                (i, s.strip_prefix("?$").unwrap_or(s).to_string())
                            }
                        },
                        None => (n.split('@').next().unwrap_or("").to_string(), String::new()),
                    };
                    if ident.is_empty() || !ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        continue;
                    }
                    if !scope.is_empty() && scope.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        w1_exempt.insert(format!("{scope}::{ident}"));
                        w1_exempt.insert(format!("~{ident}"));
                    } else {
                        w1_exempt.insert(ident);
                    }
                }
                if std::env::var("WPL_SHOW_INLINED").is_ok() {
                    eprintln!("  walls1 mixed (called and inlined by retail): {:#x} {:?}", y, names);
                }
            }
        }
        eprintln!("inlining: {inlinable} compiled functions left to LTCG (retail never calls them out of line), the rest kept out of line");
    }
    // (each source exports only its own @ltcg-export names: another source may use the same identifier)
    let mut identifiers: HashSet<String> = ltcg.project.named_identifiers().unwrap_or_else(|e| fail(&format!("{e:?}"))).clone();
    // (strict: and the real names a unit defines its functions under, retail-names.tsv)
    if strict {
        for n in address_names.values() {
            let n = n.strip_prefix('?').map_or(n.as_str(), |r| r.strip_prefix('?').map_or(r, |o| o.get(1..).unwrap_or("")));
            let i = n.split('@').next().unwrap_or("");
            if !i.is_empty() && i.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                identifiers.insert(i.to_string());
            }
        }
    }
    let mut directive_map: HashMap<String, i64> = HashMap::new();
    for s in &unique_sources {
        for (n, a) in &prepared_sources[s].dirs {
            if let Some(id) = lift_rs::tools::ltcg::project::identifier(n) {
                identifiers.insert(id.to_string());
            }
            directive_map.insert(n.clone(), *a);
        }
    }
    // the sources' callee directives, at each caller (what that caller knew of a callee, which differs by caller:
    // 51 sources mark 0x9b308 opaque, the rest rely on what LTCG knows of it). The caller calls the callee through
    // an alias name the linker resolves to it (/ALTERNATENAME from the probe), which LTCG knows nothing of: the
    // standard convention and memory clobbered (@ltcg-opaque, @ltcg-opaque-regs); @ltcg-burn-regs declares the
    // alias noalias, a call that writes no memory. The callee's own code stays as it is (ltcg applies
    // @ltcg-clobber-mem to its own target only: not here)
    let directive_re = regex::Regex::new(r"(?m)^\s*//\s*@ltcg-(opaque|opaque-regs|burn-regs)\s+([^\n]+)$").unwrap();
    let ident = regex::Regex::new(r"^[A-Za-z_]\w*$").unwrap();
    let mut aliased_count = 0usize;
    // (WPL_TAIL, set by the layout re-exec: `stem:name` of the functions an earlier link left past retail's .text end)
    let tail_env = std::env::var("WPL_TAIL").unwrap_or_default();
    let mut tail: HashMap<&str, Vec<&str>> = HashMap::new();
    for e in tail_env.split(' ').filter(|e| !e.is_empty()) {
        if let Some((stem, n)) = e.split_once(':') {
            tail.entry(stem).or_default().push(n);
        }
    }
    let mut tail_wrapped = 0usize;
    // source -> the sources it shares a verified LTCG component with
    let mut co_members: HashMap<String, HashSet<String>> = HashMap::new();
    for v in records.values().filter(|v| v["comparison"] == "ltcg_component") {
        let members: Vec<String> = v["component"].as_array().into_iter().flatten().filter_map(|m| m["source"].as_str().map(String::from)).collect();
        for m in &members {
            co_members.entry(m.clone()).or_default().extend(members.iter().cloned());
        }
    }
    // a callee some caller marks @ltcg-opaque, compiled native (only with WPL_NATIVE_OPAQUE=1, when its own record is a
    // plain compile, as ltcg compiles it): native, every caller loses what it knew of it (0xade58: 3 of its 25
    // callers mark it, and 0x9a080 then kept a value in r31 across it). By default its opaque callers reach it
    // through their alias, and a plain record whose own code needs its callees unknown gets that from the retry
    // (0xa8730 under 0x502d80)
    let opaque_re = regex::Regex::new(r"(?m)^\s*//\s*@ltcg-opaque\s+([^\n]+)$").unwrap();
    let mut native_callees: HashSet<String> = HashSet::new();
    for t in &unique_texts {
        for m in opaque_re.captures_iter(t) {
            native_callees.extend(m[1].split_whitespace().filter(|n| ident.is_match(n)).map(String::from));
        }
    }
    native_callees.retain(|n| {
        let owner = functions.iter().find(|(r, f)| f.symbol.as_deref() == Some(n.as_str()) || format!("FUN_{:08x}", **r + BASE) == *n);
        let Some((owner_rva, owner_fn)) = owner else { return false };
        if !records.get(owner_rva).is_some_and(|v| v["comparison"] == "anchored_relocation") {
            return false;
        }
        // no caller of the program knew it: a record whose verified component compiled it /GL and that does not mark
        // it opaque (0x9a080 knows 0xade58; a mere mention is no evidence, 0x2a1a98); WPL_NATIVE_OPAQUE=1: always
        std::env::var("WPL_NATIVE_OPAQUE").is_ok()
            || texts.iter().all(|(q, s, _)| {
                // (its component compiled it /GL: listed there, and no member of that component marks it opaque, as
                // ltcg applies a member's directive to the whole component: one of 0x445560's marks 0x80608)
                let members: Vec<&str> = records.get(q).and_then(|v| v["component"].as_array()).into_iter().flatten().filter_map(|m| m["source"].as_str()).collect();
                let knew = members.contains(&owner_fn.source.as_str())
                    && !members.iter().any(|m| {
                        fs::read_to_string(root.join(m)).is_ok_and(|t| opaque_re.captures_iter(&t).any(|c| c[1].split_whitespace().any(|x| x == n)))
                    });
                *s == owner_fn.source || !knew
            })
    });
    let mut directive_native: HashSet<PathBuf> = HashSet::new();
    let mut copies: Vec<PathBuf> = Vec::new();
    let mut copy_of: HashMap<i64, PathBuf> = HashMap::new();
    let mut taken: HashSet<String> = HashSet::new();
    let mut copied: HashMap<String, PathBuf> = HashMap::new();
    let mut kept: HashSet<String> = HashSet::new();
    // identifier -> (function, its source, a name of it) for every program function: what a source may carry a copy of
    // the names the first probe found defined twice (WPL_DEDUP, set by its re-exec): only those are deduplicated
    let dedup: HashSet<String> = std::env::var("WPL_DEDUP").unwrap_or_default().split(' ').filter(|n| !n.is_empty()).map(String::from).collect();
    // (rva and class per line, from the probe's re-exec)
    let private: HashSet<(i64, String)> = std::env::var("WPL_PRIVATE").ok().and_then(|p| fs::read_to_string(p).ok()).unwrap_or_default().lines().filter_map(|l| { let (r, n) = l.split_once('\t')?; Some((i64::from_str_radix(r, 16).ok()?, n.to_string())) }).collect();
    let word_re = regex::Regex::new(r"~?[A-Za-z_]\w*").unwrap();
    let mut owned_names: HashMap<String, Vec<(i64, String, String)>> = HashMap::new();
    for (g, gf) in &functions {
        let mut names = vec![format!("FUN_{:08x}", g + BASE)];
        names.extend(gf.symbol.clone());
        names.extend(address_names.get(g).cloned());
        names.sort();
        names.dedup();
        for n in names {
            if let Some((ident, _)) = spelled(&n) {
                owned_names.entry(ident).or_default().push((*g, gf.source.clone(), n));
            }
        }
    }
    // a record left to retail's bytes (WPL_RESIZED) owns its names still: a source carrying a copy drops it, so calls
    // reach retail's (a leftover copy linked after .text's end and moved BINK and .data: FUN_822e2f50 in 0x2e1c60's)
    const RETAIL: &str = "<retail>";
    for (r, symbol) in &resized {
        let text = records.get(r).and_then(|v| v["source"].as_str()).and_then(|s| fs::read_to_string(root.join(s)).ok()).unwrap_or_default();
        let mut names = vec![format!("FUN_{:08x}", r + BASE), symbol.clone()];
        names.extend(directive_list(&text).into_iter().filter(|(_, a)| a == r).map(|(n, _)| n));
        names.sort();
        names.dedup();
        for n in names {
            if let Some((ident, _)) = spelled(&n) {
                owned_names.entry(ident).or_default().push((*r, RETAIL.to_string(), n));
            }
        }
    }
    let strict_marked: HashMap<String, String> = if strict {
        unique_sources
            .par_iter()
            .map(|s| {
                let text = &prepared_sources[s].rewritten;
                let marked = source::noinline_w1(text, &keep, &identifiers, &w1_exempt).unwrap_or_else(|e| fail(&format!("{s}: {e:?}")));
                (s.clone(), marked)
            })
            .collect()
    } else {
        HashMap::new()
    };
    static RDATA_BEGIN: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r"(?m)^[ \t]*//[ \t]*@rdata[ \t]+0x([0-9a-fA-F]+)\.\.0x([0-9a-fA-F]+)[ \t]*$").unwrap()
    });
    static RDATA_END: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r"(?m)^[ \t]*//[ \t]*@rdata-end[ \t]*$").unwrap()
    });
    let mut raw_unit_rdata: HashMap<String, (i64, i64)> = HashMap::new();
    let mut unit_rdata_owner_idents: HashMap<String, Vec<String>> = HashMap::new();
    let mut owned_array_views: HashMap<String, Vec<(i64, String)>> = HashMap::new();
    let mut multi_unit_rdata: HashMap<String, Vec<(i64, i64)>> = HashMap::new();
    if replica {
        let slice_srcs: Vec<Option<PathBuf>> = std::env::var("WPL_SLICE_SOURCES")
            .unwrap_or_default()
            .split(',')
            .filter(|p| !p.is_empty())
            .map(|p| fs::canonicalize(p).ok())
            .collect();
        for s in &unique_sources {
            let s_canon = fs::canonicalize(root.join(s.as_str())).ok();
            if s_canon.is_some() && slice_srcs.contains(&s_canon) {
                continue;
            }
            let t = &prepared_sources[s].rewritten;
            let begins: Vec<_> = RDATA_BEGIN.captures_iter(t).collect();
            let ends: Vec<_> = RDATA_END.find_iter(t).collect();
            if begins.is_empty() && ends.is_empty() {
                continue;
            }
            if begins.len() != ends.len() {
                fail(&format!("{s}: mismatched // @rdata 0xLO..0xHI and // @rdata-end directives"));
            }
            let align_req = if splice_data { 4 } else { 16 };
            let mut blocks: Vec<(i64, i64)> = Vec::new();
            for i in 0..begins.len() {
                let b_span = begins[i].get(0).unwrap();
                let e_span = ends[i];
                if b_span.end() >= e_span.start() || (i + 1 < begins.len() && e_span.end() > begins[i + 1].get(0).unwrap().start()) {
                    fail(&format!("{s}: invalid // @rdata 0xLO..0xHI .. // @rdata-end block nesting"));
                }
                let va_lo = i64::from_str_radix(&begins[i][1], 16).unwrap_or_else(|_| fail(&format!("{s}: bad @rdata start")));
                let va_hi = i64::from_str_radix(&begins[i][2], 16).unwrap_or_else(|_| fail(&format!("{s}: bad @rdata end")));
                let (rlo, rhi) = (va_lo - BASE, va_hi - BASE);
                if rlo % align_req != 0 || rhi % align_req != 0 || rhi <= rlo {
                    fail(&format!("{s}: // @rdata {va_lo:#x}..{va_hi:#x} must be non-empty and {align_req}-byte aligned"));
                }
                blocks.push((rlo, rhi));
            }
            if blocks.len() == 1 {
                raw_unit_rdata.insert(s.clone(), blocks[0]);
            } else {
                for w in blocks.windows(2) {
                    if w[1].0 < w[0].1 {
                        fail(&format!("{s}: multiple // @rdata blocks must be non-overlapping and in ascending address order"));
                    }
                }
                multi_unit_rdata.insert(s.clone(), blocks);
            }
        }
    }
    #[derive(Default)]
    struct SpliceHoles {
        rk_idx: Option<usize>,
        rs_idx: Option<usize>,
        rmath_idx: Option<usize>,
        dmgown_idx: Option<usize>,
        tp_vx_qos_idx: Option<usize>,
        tp_vx_qos_is_abss: bool,
        vx_idx: Option<usize>,
        vx_is_abss: bool,
        ww_idx: Option<usize>,
        ww_is_abss: bool,
        ed_idx: Option<usize>,
        ed_is_abss: bool,
        sf_e8_idx: Option<usize>,
        sf_e8_is_abss: bool,
        sf_e13_idx: Option<usize>,
        sf_e13_is_abss: bool,
        sf_e13_b_idx: Option<usize>,
        sf_e13_b_is_abss: bool,
        sf_i13_idx: Option<usize>,
        sf_i13_is_abss: bool,
        rm_idx: Option<usize>,
        rm_plain_hi: i64,
        auto_bss_holes: HashMap<String, Vec<(usize, bool, i64, Vec<(String, i64)>, usize, bool, bool)>>,
        shared_bss_source_order: Vec<Vec<String>>,
        shared_bss_composed: bool,
        sparse_bss_source_order: Vec<Vec<String>>,
        shared_bss_gaps: BTreeMap<String, (usize, bool)>,
        shared_bss_public_prefixes: BTreeMap<String, usize>,
        sparse_bss_padding: HashMap<String, Vec<(usize, usize, bool, Vec<(i64, i64)>, Vec<String>)>>,
        sparse_overlays: Vec<sparse_bss::Overlay>,
        auto_data_holes: HashMap<String, (usize, i64, i64, Vec<String>)>,
    }
    let min_align_flag = |rva: i64, max_flag: u32| -> u32 {
        let natural = if rva % 16 == 0 {
            0x0050_0000
        } else if rva % 8 == 0 {
            0x0040_0000
        } else if rva % 4 == 0 {
            0x0030_0000
        } else if rva % 2 == 0 {
            0x0020_0000
        } else {
            0x0010_0000
        };
        let cap = if max_flag == 0 { 0x0030_0000 } else { max_flag.min(0x0050_0000) };
        natural.min(cap)
    };
    let mut splice_holes = SpliceHoles::default();
    let mut placed_data_syms: HashMap<String, i64> = HashMap::new();
    // identical-data folds: (retail rva, length, folded symbol, its source, kept symbol, its source)
    let mut data_folds: Vec<(i64, usize, String, String, String, String)> = Vec::new();
    // (placed read-only datums without relocations, by retail address: length, bytes, symbol, source)
    let mut ro_parts: HashMap<i64, (usize, Vec<u8>, String, String)> = HashMap::new();
    let mut placed_data_syms_by_source: HashMap<String, Vec<String>> = HashMap::new();
    let mut public_bss_symbols: HashMap<String, Vec<(String, String, i64)>> = HashMap::new();
    let mut bss_views: BTreeMap<String, Vec<(String, i64, String)>> = BTreeMap::new();
    let mut private_statics_by_source: HashMap<String, (PathBuf, Vec<private_statics::Placement>)> = HashMap::new();
    let mut unit_data_objs: Vec<PathBuf> = Vec::new();
    let mut unit_seh_objs: Vec<PathBuf> = Vec::new();
    let mut unit_init_objs: Vec<PathBuf> = Vec::new();
    let mut unit_inits_placed: Vec<(i64, String, i64)> = Vec::new();
    let mut unit_init_sources: HashSet<String> = HashSet::new();
    let mut native_seh_funclets: BTreeMap<i64, String> = BTreeMap::new();
    let mut unit_seh_drop_by_source: HashMap<String, Vec<String>> = HashMap::new();
    let mut unit_seh_strings: Vec<(String, i64, i64)> = Vec::new();
    let mut unit_rel_absolutes: Vec<(String, i64)> = Vec::new();
    let mut qdata_partition: Vec<RegionPiece> = Vec::new();
    let mut rdata_x_partition: Vec<RegionPiece> = Vec::new();
    let mut data_partition: Vec<RegionPiece> = Vec::new();
    let mut abss_partition: Vec<RegionPiece> = Vec::new();
    let mut bss_partition: Vec<RegionPiece> = Vec::new();
    // (retail's .tls, the thread-local template: a source's own `__declspec(thread)` datum at its retail offset, the
    // template cut around it as .tls$gNNNNN pieces, so every other thread-local name keeps its SECREL offset)
    let mut tls_partition: Vec<RegionPiece> = Vec::new();
    let mut tls_sources: HashSet<String> = HashSet::new();
    if splice_data {
        let rdata_sec = image.sections.iter().find(|x| x.name == ".rdata").unwrap();
        let (dbg, _dbg_size, cv, cv_size) = debug_records(pe);
        let qdata_lo = rdata_sec.va + rdata_skip(pe);
        let qdata_hi = dbg;
        let rdata_x_lo = cv + cv_size;
        let rdata_x_hi = rdata_sec.va + rdata_sec.rsize.min(rdata_sec.vsize);
        let data_sec = image.sections.iter().find(|x| x.name == ".data").unwrap();
        let data_lo = data_sec.va;
        let data_hi = (data_sec.va + data_sec.rsize.min(data_sec.vsize)).min(0x7c8880);
        let bss_lo = data_hi;
        let bss_hi = data_sec.va + data_sec.vsize;
        // (the thread-local template: its initialized bytes only, vsize; retail's raw size pads it to the file alignment)
        let tls_sec = image.sections.iter().find(|x| x.name == ".tls");
        let (tls_lo, tls_hi) = tls_sec.map_or((0, 0), |t| (t.va, t.va + t.rsize.min(t.vsize)));
        let tls_flags = tls_sec.map_or(0xC000_0040, |t| t.flags);
        // (the names retail has in the template: a unit's datum may not grow over the next one)
        // (every source's // @address lines and the ownership table: the names the template's other users reach)
        let tls_named_starts: BTreeSet<i64> =
            data_names.values().chain(directive_map.values()).copied().filter(|&a| tls_lo <= a && a < tls_hi).collect();
        let is_data_dir_rva = |da: i64| (da >= qdata_lo && da < rdata_x_hi) || (da >= data_lo && da < bss_hi);
        let is_tls_rva = |da: i64| tls_lo <= da && da < tls_hi;
        // (a source defining a thread-local datum at a template address: `__declspec(thread)` without `extern`)
        let tls_def_re = regex::Regex::new(r"(?m)^[ \t]*(?:static[ \t]+)?__declspec\(thread\)[^;=(]*\b([A-Za-z_]\w*)[ \t]*(?:\[[^\]]*\][ \t]*)*(?:=[^;]*)?;").unwrap();

        let c_seh = ltcg.project.import_stubs().unwrap_or_default().get("__C_specific_handler").map(|a| (a + BASE) as u32);
        let mut seh_by_source: HashMap<String, Vec<(i64, Option<(i64, i64)>)>> = HashMap::new();
        for (&rva, f) in &functions {
            if !f.record || !extents.contains_key(&rva) || f.symbol.is_none() || funclets.contains_key(&rva) {
                continue;
            }
            if let Some(handler_va) = c_seh.filter(|_| rva >= 8) {
                let w0 = u32::from_be_bytes(pe[(rva - 8) as usize..(rva - 4) as usize].try_into().unwrap());
                let w1 = u32::from_be_bytes(pe[(rva - 4) as usize..rva as usize].try_into().unwrap()) as i64 - BASE;
                if w0 == handler_va && rdata_x_lo <= w1 && w1 + 4 <= rdata_x_hi {
                    let cnt = u32::from_be_bytes(pe[w1 as usize..(w1 + 4) as usize].try_into().unwrap()) as i64;
                    if (1..=64).contains(&cnt) && w1 + 4 + 16 * cnt <= rdata_x_hi {
                        seh_by_source.entry(f.source.clone()).or_default().push((rva, Some((w1, 4 + 16 * cnt))));
                        continue;
                    }
                }
            }
            if rva == 0x298158 && f.source.ends_with("tu/blamlibxbox/director.cpp") {
                seh_by_source.entry(f.source.clone()).or_default().push((rva, None));
            }
        }
        for list in seh_by_source.values_mut() {
            list.sort_by_key(|x| x.0);
        }

        let has_rec = |suffix: &str| -> Option<String> {
            unique_sources
                .iter()
                .find(|s| s.ends_with(suffix) && rvas_by_source[*s].iter().any(|r| functions.get(r).is_some_and(|f| f.record)))
                .cloned()
        };
        let rk_src = has_rec("tu/blamlibxbox/rockall_heap.cpp");
        let rs_src = has_rec("tu/graphicslibxbox/rasterizer_states.cpp");
        let rmath_src = has_rec("tu/blamlibxbox/real_math.cpp");
        let dmgown_src = has_rec("tu/objectslibxbox/damage_owner.cpp");
        let tp_src = has_rec("tu/networkinglibxbox/transport.cpp");
        let vx_src = has_rec("tu/networkinglibxbox/voice_xenon.cpp");
        let ww_src = has_rec("tu/blamlibxbox/watch_window.cpp");
        let ed_src = has_rec("tu/blamlibxbox/editor_director.cpp").filter(|s| {
            // Explicit source layouts use the generic address-driven BSS pass.
            !prepared_sources[s].rewritten.lines().any(|line| line.trim().starts_with("// @sparse_bss "))
        });
        let rm_src = has_rec("tu/graphicslibxbox/rasterizer_main.cpp");
        let mbs_src = has_rec("tu/blamlibxbox/mixing_board_slider.cpp");
        let bip_src = has_rec("tu/objectslibxbox/bipeds.cpp");

        let dat_def_re = regex::Regex::new(r"(?m)^[^/\n]*\b(?:PTR_)?DAT_8[0-9a-fA-F]{7}\b[^;()]*;").unwrap();
        let _dat_ident_re = regex::Regex::new(r"\b(?:PTR_)?DAT_8[0-9a-fA-F]{7}\b").unwrap();
        let unit_raw_src_dir = work.join("unit_raw_srcs");
        let unit_raw_dir = work.join("unit_raw");
        fs::create_dir_all(&unit_raw_src_dir).unwrap();
        fs::create_dir_all(&unit_raw_dir).unwrap();
        let mut raw_src_by_source: HashMap<String, PathBuf> = HashMap::new();
        let mut raw_to_compile: Vec<PathBuf> = Vec::new();
        let mut raw_taken: HashSet<String> = HashSet::new();
        let mut owner_idents_by_stem: HashMap<String, Vec<String>> = HashMap::new();
        for ((owner, name), _) in &owner_data_rva {
            if let Some(id) = plain_cpp_data_ident(name) {
                let v = owner_idents_by_stem.entry(owner.clone()).or_default();
                if !v.iter().any(|x| x == id) {
                    v.push(id.to_string());
                }
            }
        }
        for s in &unique_sources {
            if !rvas_by_source[s].iter().any(|r| functions.get(r).is_some_and(|f| f.record)) && !data_only_sources.contains(s) {
                continue;
            }
            let stem = Path::new(s).file_stem().unwrap().to_string_lossy().to_string();
            let t = &prepared_sources[s].rewritten;
            let is_hole = [&rk_src, &rs_src, &rmath_src, &dmgown_src, &tp_src, &vx_src, &ww_src, &ed_src, &rm_src, &mbs_src, &bip_src]
                .iter()
                .any(|h| h.as_deref() == Some(s.as_str()));
            let want = data_owner_stems.contains(&stem)
                || raw_unit_rdata.contains_key(s)
                || multi_unit_rdata.contains_key(s)
                || seh_by_source.contains_key(s)
                || is_hole
                || t.contains("<xtl.h>")
                || dat_def_re.is_match(t)
                || prepared_sources[s].dirs.iter().any(|(dn, da)| {
                    dn.starts_with("??__E") || dn.starts_with("??__F") || (is_data_dir_rva(*da))
                })
                || tls_def_re.captures_iter(t).any(|c| prepared_sources[s].dirs.iter().any(|(dn, da)| is_tls_rva(*da) && plain_cpp_data_ident(dn).unwrap_or(dn) == &c[1]));
            if !want {
                continue;
            }
            let mut fname = Path::new(s).file_name().unwrap().to_string_lossy().to_string();
            if !raw_taken.insert(fname.clone()) {
                fname = format!("{}_{fname}", rvas_by_source[s][0]);
                raw_taken.insert(fname.clone());
            }
            let mut raw_text = RDATA_BEGIN.replace_all(t, regex::NoExpand("#pragma const_seg(\".rdata$u\")")).into_owned();
            raw_text = RDATA_END.replace_all(&raw_text, regex::NoExpand("#pragma const_seg()")).into_owned();
            let mut cand_idents: Vec<String> = owner_idents_by_stem.get(&stem).cloned().unwrap_or_default();
            for (dn, da) in &prepared_sources[s].dirs {
                if is_data_dir_rva(*da) {
                    if let Some(id) = plain_cpp_data_ident(dn) {
                        if !cand_idents.iter().any(|x| x == id) {
                            cand_idents.push(id.to_string());
                        }
                    }
                }
            }
            if !cand_idents.is_empty() {
                let present: Vec<String> = cand_idents
                    .iter()
                    .filter(|id| {
                        raw_text.contains(id.as_str())
                            && (!raw_text.contains(&format!("::{id}")) || raw_text.contains(&format!("::{id};")))
                            && find_static_definition_spans(&raw_text, &[(*id).clone()]).is_some()
                    })
                    .cloned()
                    .collect();
                if !present.is_empty() {
                    unit_rdata_owner_idents.insert(s.clone(), present.clone());
                    let refs: Vec<String> = present.iter().map(|id| format!("(void *)&{id}")).collect();
                    raw_text.push_str(&format!(
                        "\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_raw_keep[] = {{ {} }};\n#pragma data_seg()\n",
                        refs.join(", ")
                    ));
                }
            }
            let src_path = unit_raw_src_dir.join(&fname);
            if fs::read_to_string(&src_path).ok().as_deref() != Some(raw_text.as_str()) {
                fs::write(&src_path, &raw_text).unwrap();
            }
            raw_to_compile.push(src_path.clone());
            raw_src_by_source.insert(s.clone(), src_path);
        }
        let mut raw_compiled: indexmap::IndexMap<PathBuf, PathBuf> = indexmap::IndexMap::new();
        if !raw_to_compile.is_empty() {
            let opaque_all: HashSet<PathBuf> = raw_to_compile.iter().cloned().collect();
            match ltcg.compile_sources_opaque(&raw_to_compile, &unit_raw_dir, &opaque_all) {
                Ok(c) => raw_compiled = c,
                Err(e) => {
                    eprintln!("unit_raw batch compile failed ({e:?}); bisecting");
                    let mut pending = vec![raw_to_compile.clone()];
                    while let Some(set) = pending.pop() {
                        let op: HashSet<PathBuf> = set.iter().cloned().collect();
                        match ltcg.compile_sources_opaque(&set, &unit_raw_dir, &op) {
                            Ok(c) => raw_compiled.extend(c),
                            Err(e) if set.len() == 1 => eprintln!("unit_raw compile failed: {} ({e:?})", set[0].display()),
                            Err(_) => {
                                let half = set.len() / 2;
                                pending.push(set[half..].to_vec());
                                pending.push(set[..half].to_vec());
                            }
                        }
                    }
                }
            }
        }
        let mut raw_obj_by_source: HashMap<String, PathBuf> = HashMap::new();
        for (s, sp) in &raw_src_by_source {
            if let Some(op) = raw_compiled.get(sp) {
                if op.exists() {
                    raw_obj_by_source.insert(s.clone(), op.clone());
                }
            }
        }

        // Update @rdata end offsets from cl.exe's actual compiled .rdata$u byte size
        for (s, (rlo, rhi)) in &mut raw_unit_rdata {
            if let Some(op) = raw_obj_by_source.get(s) {
                let parsed = lift_rs::tools::shell::coff::read_coff(&fs::read(op).unwrap());
                let sz: i64 = parsed.sections.values().filter(|sec| sec.name == ".rdata$u").map(|sec| sec.size as i64).sum();
                if sz > 0 {
                    *rhi = *rlo + sz;
                }
                let requested: Vec<_> = redirected.iter().filter(|(_, _, k, _)| matches!(*k, 'r' | 'R')).map(|(_, a, _, n)| (*a, *n)).collect();
                let views = array_aliases::owner_views(&fs::read(op).unwrap(), (*rlo, *rhi), &requested, pe)
                    .unwrap_or_else(|e| fail(&format!("{s}: {e}")));
                if !views.is_empty() { owned_array_views.insert(s.clone(), views); }
            }
        }

        let mut qdata_items: Vec<(i64, i64, RegionKind)> = Vec::new();
        let mut rdata_x_items: Vec<(i64, i64, RegionKind)> = Vec::new();
        let mut data_items: Vec<(i64, i64, RegionKind)> = Vec::new();
        let mut bss_all_items: Vec<(i64, i64, RegionKind)> = Vec::new();
        let mut tls_items: Vec<(i64, i64, RegionKind)> = Vec::new();

        // Build unit_seh objects
        let unit_seh_dir = work.join("unit_seh");
        fs::create_dir_all(&unit_seh_dir).unwrap();
        let mut seh_sources_sorted: Vec<String> = seh_by_source.keys().cloned().collect();
        seh_sources_sorted.sort();
        for s in &seh_sources_sorted {
            let Some(raw_op) = raw_obj_by_source.get(s) else { continue };
            let raw_bytes = fs::read(raw_op).unwrap();
            let parsed = lift_rs::tools::shell::coff::read_coff(&raw_bytes);
            let comdat_info = lift_rs::tools::shell::coff::section_comdat_info(&raw_bytes);
            let ostem = raw_op.file_stem().unwrap().to_string_lossy().to_string();
            let seh_op = unit_seh_dir.join(format!("{ostem}.obj"));
            let mut all_keep: BTreeSet<usize> = BTreeSet::new();
            let mut native_parents = Vec::new();
            for &(func_rva, scope_opt) in &seh_by_source[s] {
                let mut cands: HashSet<String> = HashSet::new();
                cands.insert(format!("FUN_{:08x}", func_rva + BASE));
                if let Some(sym) = functions.get(&func_rva).and_then(|f| f.symbol.as_ref()) {
                    cands.insert(sym.clone());
                }
                if let Some(an) = address_names.get(&func_rva) {
                    cands.insert(an.clone());
                }
                for (dn, da) in &prepared_sources[s].dirs {
                    if *da == func_rva {
                        cands.insert(dn.clone());
                    }
                }
                let found = parsed.symbols.values().find(|sym| {
                    sym.section > 0
                        && sym.kind & 0x20 != 0
                        && (cands.contains(&sym.name)
                            || spelled(&sym.name).is_some_and(|(id, cl)| {
                                cl.is_none() && cands.iter().any(|c| spelled(c).is_some_and(|(cid, ccl)| ccl.is_none() && cid == id))
                            }))
                });
                let Some(found_sym) = found else {
                    fail(&format!("{s}: unit_seh target {:#x} not found in {}", func_rva + BASE, raw_op.display()));
                };
                unit_seh_drop_by_source.entry(s.clone()).or_default().push(found_sym.name.clone());
                native_parents.push((func_rva, found_sym.section as usize, found_sym.value));
                let mut fkeep: BTreeSet<usize> = BTreeSet::new();
                fkeep.insert(found_sym.section as usize);
                loop {
                    let mut added = false;
                    for (&sec_n, &(_, assoc)) in &comdat_info {
                        if assoc > 0 && fkeep.contains(&(assoc as usize)) && !fkeep.contains(&sec_n) {
                            fkeep.insert(sec_n);
                            added = true;
                        }
                    }
                    if !added {
                        break;
                    }
                }
                if let Some((scope_rva, retail_scope_sz)) = scope_opt {
                    let xsec_opt = fkeep.iter().copied().find(|n| parsed.sections.get(n).is_some_and(|sec| sec.name == ".xdata"));
                    if let Some(xsec) = xsec_opt {
                        let xsz = parsed.sections[&xsec].size as i64;
                        rdata_x_items.push((scope_rva, scope_rva + xsz, RegionKind::UnitSeh(seh_op.clone(), Some(xsec))));
                    } else {
                        rdata_x_items.push((scope_rva, scope_rva + retail_scope_sz, RegionKind::UnitSeh(seh_op.clone(), None)));
                    }
                }
                all_keep.extend(fkeep);
            }
            let mut ext_indices: BTreeSet<usize> = BTreeSet::new();
            let mut extra_keep: BTreeSet<usize> = BTreeSet::new();
            for &ksec in &all_keep {
                let sec = &parsed.sections[&ksec];
                for &(_, sidx, rtyp) in &sec.relocations {
                    if rtyp == 0x12 {
                        continue;
                    }
                    let Some(rsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
                    if rsym.section <= 0 || all_keep.contains(&(rsym.section as usize)) {
                        continue;
                    }
                    if let Some(blocks) = multi_unit_rdata.get(s).filter(|_| {
                        !rsym.name.starts_with('.')
                            && !rsym.name.starts_with('$')
                            && parsed.sections.get(&(rsym.section as usize)).is_some_and(|rsec| rsec.name == ".rdata$u")
                    }) {
                        let off = rsym.value as i64;
                        let mut cur_off = 0i64;
                        let mut mapped_rva = None;
                        for &(blo, bhi) in blocks {
                            let bsz = bhi - blo;
                            if off >= cur_off && off < cur_off + bsz {
                                mapped_rva = Some(blo + (off - cur_off));
                                break;
                            }
                            cur_off += bsz;
                        }
                        if let Some(target_rva) = mapped_rva {
                            unit_rel_absolutes.push((rsym.name.clone(), target_rva + BASE));
                            ext_indices.insert(sidx as usize);
                        } else {
                            extra_keep.insert(rsym.section as usize);
                        }
                    } else if !rsym.name.starts_with('.') && !rsym.name.starts_with('$') && rsym.value == 0 {
                        if rsym.name.starts_with("??_C@") {
                            let rsec = &parsed.sections[&(rsym.section as usize)];
                            let home_opt = data_names
                                .get(&rsym.name)
                                .copied()
                                .and_then(|a| verify_string_at(pe, a, &rsym.name, &rsec.data).map(|l| (a, l)))
                                .or_else(|| {
                                    prepared_sources[s]
                                        .strings
                                        .iter()
                                        .find_map(|&(a, _)| verify_string_at(pe, a, &rsym.name, &rsec.data).map(|l| (a, l)))
                                });
                            if let Some((home, len)) = home_opt {
                                data_names.entry(rsym.name.clone()).or_insert(home);
                                unit_seh_strings.push((rsym.name.clone(), home, len));
                                string_addresses.push((home, len));
                                ext_indices.insert(sidx as usize);
                            } else {
                                extra_keep.insert(rsym.section as usize);
                            }
                        } else {
                            ext_indices.insert(sidx as usize);
                        }
                    } else {
                        extra_keep.insert(rsym.section as usize);
                    }
                }
            }
            let mut seh_bytes = raw_bytes;
            let table = u32::from_le_bytes(seh_bytes[8..12].try_into().unwrap()) as usize;
            if let Some(&comp_k) = parsed.symbols.iter().find(|(_, sym)| sym.name == "@comp.id").map(|(k, _)| k) {
                let o = table + 18 * comp_k;
                seh_bytes[o + 8..o + 12].copy_from_slice(&((110u32 << 16) | 6130).to_le_bytes());
            }
            for idx in ext_indices {
                let o = table + 18 * idx;
                seh_bytes[o + 8..o + 12].copy_from_slice(&0u32.to_le_bytes());
                seh_bytes[o + 12..o + 14].copy_from_slice(&0i16.to_le_bytes());
                seh_bytes[o + 16] = 2;
            }
            for &esec in &extra_keep {
                let sname = parsed.sections[&esec].name.as_str();
                let new_nm = match sname {
                    ".rdata" => Some(".wpld"),
                    ".data" => Some(".wplw"),
                    ".bss" => Some(".wplb"),
                    _ => None,
                };
                if let Some(nn) = new_nm {
                    seh_bytes = lift_rs::tools::shell::coff::rename_section(&seh_bytes, esec, nn);
                }
            }
            let to_remove: Vec<usize> = (1..=parsed.sections.len())
                .filter(|n| !all_keep.contains(n) && !extra_keep.contains(n))
                .collect();
            seh_bytes = lift_rs::tools::shell::coff::remove_numbered(&seh_bytes, &to_remove);
            let declared: Vec<_> = rvas_by_source[s].iter().filter_map(|rva| {
                let f = &functions[rva];
                if !f.record || funclets.contains_key(rva) { return None; }
                Some((*rva, f.symbol.clone()?, *extents.get(rva)?))
            }).collect();
            let (seh_bytes, named) = native_seh::name_funclets(&seh_bytes, &native_parents, &declared)
                .unwrap_or_else(|e| fail(&format!("{s}: {e}")));
            native_seh_funclets.extend(named);
            fs::write(&seh_op, &seh_bytes).unwrap();
            unit_seh_objs.push(seh_op);
        }

        // Helper to measure individual compiled symbol byte sizes in unit_raw
        let raw_symbol_sizes = |s_opt: &Option<String>| -> (HashMap<String, i64>, i64, i64) {
            let Some(op) = s_opt.as_ref().and_then(|s| raw_obj_by_source.get(s)) else {
                return (HashMap::new(), 0, 0);
            };
            let parsed = lift_rs::tools::shell::coff::read_coff(&fs::read(op).unwrap());
            let mut by_sym = HashMap::new();
            let mut non_comdat_data = 0i64;
            let mut non_comdat_bss = 0i64;
            for (&sec_n, sec) in &parsed.sections {
                if !matches!(sec.name.as_str(), ".data" | ".bss" | ".rdata") {
                    continue;
                }
                if sec.flags & COMDAT == 0 {
                    if sec.name == ".data" {
                        non_comdat_data += sec.size as i64;
                    } else if sec.name == ".bss" {
                        non_comdat_bss += sec.size as i64;
                    }
                }
                let mut vals: Vec<u32> = parsed
                    .symbols
                    .values()
                    .filter(|sym| sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$'))
                    .map(|sym| sym.value)
                    .collect();
                vals.sort();
                vals.dedup();
                for sym in parsed.symbols.values().filter(|sym| sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$')) {
                    if let Ok(pos) = vals.binary_search(&sym.value) {
                        let end = vals.get(pos + 1).copied().unwrap_or(sec.size);
                        by_sym.insert(sym.name.clone(), (end - sym.value) as i64);
                    }
                }
            }
            (by_sym, non_comdat_data, non_comdat_bss)
        };
        let lookup_sz = |map: &HashMap<String, i64>, substr: &str, fallback: i64| -> i64 {
            map.iter().find(|(k, _)| *k == substr || k.starts_with(&format!("?{substr}@")) || k.contains(substr)).map(|(_, &v)| v).unwrap_or(fallback)
        };

        let mut placed_ranges: Vec<(i64, i64)> = raw_unit_rdata.values().copied().collect();
        if rk_src.is_some() {
            let (_, rk_data_sz, _) = raw_symbol_sizes(&rk_src);
            let rk_hi = 0x72c4e0 + 4 + if rk_data_sz > 0 { rk_data_sz } else { 804 };
            data_items.push((0x72c4e0, rk_hi, RegionKind::Hole("rk".into())));
            placed_ranges.push((0x72c4e0, rk_hi));
        }
        if rs_src.is_some() {
            let (rs_map, _, _) = raw_symbol_sizes(&rs_src);
            let rs_sz = lookup_sz(&rs_map, "rasterizer_states_decal_2_depth_bias", 4)
                + lookup_sz(&rs_map, "rasterizer_states_mode_5_slope_scale_bias", 4)
                + lookup_sz(&rs_map, "rasterizer_states_mode_7_depth_bias", 4);
            let rs_hi = 0x73a1bc + rs_sz;
            data_items.push((0x73a1b8, rs_hi, RegionKind::Hole("rs".into())));
            placed_ranges.push((0x73a1b8, rs_hi));
        }
        if rmath_src.is_some() {
            // The hole holds only the global_* pointer block; other unit .data (e.g. the late-.data
            // null rectangle at 0x7c5d34) is placed by its own owner row and must not widen it.
            let (rmath_map, rmath_data_sz, _) = raw_symbol_sizes(&rmath_src);
            let rmath_block: i64 = rmath_map.iter()
                .filter(|(sym, _)| sym.starts_with("?global_") && !sym.contains("projection3d"))
                .map(|(_, &sz)| sz)
                .sum();
            let rmath_sz = if rmath_block > 0 { rmath_block } else if rmath_data_sz > 0 { rmath_data_sz } else { 80 };
            let rmath_hi = 0x74b6f0 + rmath_sz;
            data_items.push((0x74b6f0, rmath_hi, RegionKind::Hole("rmath".into())));
            placed_ranges.push((0x74b6f0, rmath_hi));
        }
        let mut dmgown_has_hole = false;
        if dmgown_src.is_some() {
            let (dmgown_map, _, _) = raw_symbol_sizes(&dmgown_src);
            let dmgown_sz = lookup_sz(&dmgown_map, "global_damage_owner_unknown", 0);
            if dmgown_sz > 0 {
                dmgown_has_hole = true;
                let dmgown_hi = 0x73cc2c + dmgown_sz;
                data_items.push((0x73cc28, dmgown_hi, RegionKind::Hole("dmgown".into())));
                placed_ranges.push((0x73cc28, dmgown_hi));
            }
        }
        if rm_src.is_some() {
            let (rm_map, _, _) = raw_symbol_sizes(&rm_src);
            let scope = format!("?1??{}@@", rasterizer_curve_identifier.as_deref().unwrap());
            let c0 = lookup_sz(&rm_map, &format!("?curve0@{scope}"), 32);
            let c3 = lookup_sz(&rm_map, &format!("?curve3@{scope}"), 24);
            let s1 = lookup_sz(&rm_map, &format!("?$S1@{scope}"), 4);
            splice_holes.rm_plain_hi = 0x119a4b0 + c0 + c3;
            let rm_s1_hi = 0x119a568 + s1;
            bss_all_items.push((0x119a568, rm_s1_hi, RegionKind::Hole("rm".into())));
            placed_ranges.push((0x119a4b0, splice_holes.rm_plain_hi));
            placed_ranges.push((0x119a568, rm_s1_hi));
        }
        if mbs_src.is_some() {
            let (mbs_map, _, _) = raw_symbol_sizes(&mbs_src);
            let e8_sz = lookup_sz(&mbs_map, "?s_inv_real_one@?1??export_real@?$t_short_fixed@$07", 4)
                + lookup_sz(&mbs_map, "??_B?1??export_real@?$t_short_fixed@$07", 4);
            let i13_sz = lookup_sz(&mbs_map, "?s_real_one@?1??import_real@?$t_short_fixed@$0N", 4)
                + lookup_sz(&mbs_map, "??_B?1??import_real@?$t_short_fixed@$0N", 4);
            let e8_hi = 0x7c8880 + e8_sz;
            let i13_hi = 0x7c8894 + i13_sz;
            bss_all_items.push((0x7c8880, e8_hi, RegionKind::Hole("sf_e8".into())));
            bss_all_items.push((0x7c8894, i13_hi, RegionKind::Hole("sf_i13".into())));
            placed_ranges.push((0x7c8880, e8_hi));
            placed_ranges.push((0x7c8894, i13_hi));
        }
        if bip_src.is_some() {
            let (bip_map, _, _) = raw_symbol_sizes(&bip_src);
            let e13_sz = lookup_sz(&bip_map, "?s_inv_real_one@?1??export_real@?$t_short_fixed@$0N", 4);
            let e13_hi = 0x7c8888 + e13_sz;
            bss_all_items.push((0x7c8888, e13_hi, RegionKind::Hole("sf_e13".into())));
            placed_ranges.push((0x7c8888, e13_hi));
            let e13_b_sz = lookup_sz(&bip_map, "??_B?1??export_real@?$t_short_fixed@$0N", 4);
            let e13_b_hi = 0x7c88a4 + e13_b_sz;
            bss_all_items.push((0x7c88a4, e13_b_hi, RegionKind::Hole("sf_e13_b".into())));
            placed_ranges.push((0x7c88a4, e13_b_hi));
        }
        if let Some(ref tp_s) = tp_src {
            let (tp_map, _, _) = raw_symbol_sizes(&tp_src);
            let startup_sz = lookup_sz(&tp_map, "transport_startup_state", 136);
            let qos_sz = lookup_sz(&tp_map, "transport_qos_globals", 8);
            if 0x809df0 + startup_sz > 0x809e78 {
                fail(&format!("{tp_s}: transport_startup_state compiled to {startup_sz} bytes, overrunning 0x82809e78"));
            }
            if 0x80a2b8 + qos_sz > 0x80a2c0 {
                fail(&format!("{tp_s}: transport_qos_globals compiled to {qos_sz} bytes, overrunning 0x8280a2c0"));
            }
            if let Some(ref vx_s) = vx_src {
                let (vx_map, _, _) = raw_symbol_sizes(&vx_src);
                let voice_sz = lookup_sz(&vx_map, "g_voice_interface_globals", 956);
                if 0x809e78 + voice_sz > 0x80a234 {
                    fail(&format!("{vx_s}: g_voice_interface_globals compiled to {voice_sz} bytes, overrunning 0x8280a234"));
                }
            }
            let qos_hi = 0x80a2b8 + qos_sz;
            bss_all_items.push((0x809de8, qos_hi, RegionKind::Hole("tp_vx_qos".into())));
            placed_ranges.push((0x809de8, qos_hi));
        } else if vx_src.is_some() {
            let (vx_map, _, _) = raw_symbol_sizes(&vx_src);
            let voice_sz = lookup_sz(&vx_map, "g_voice_interface_globals", 956);
            let vx_hi = 0x809e78 + voice_sz;
            bss_all_items.push((0x809e78, vx_hi, RegionKind::Hole("vx".into())));
            placed_ranges.push((0x809e78, vx_hi));
        }
        if ww_src.is_some() {
            let (_, _, ww_bss_sz) = raw_symbol_sizes(&ww_src);
            let ww_hi = 0x8c4050 + if ww_bss_sz > 0 { ww_bss_sz } else { 520 };
            bss_all_items.push((0x8c4048, ww_hi, RegionKind::Hole("ww".into())));
            placed_ranges.push((0x8c4048, ww_hi));
        }
        if ed_src.is_some() {
            let (_, _, ed_bss_sz) = raw_symbol_sizes(&ed_src);
            let ed_hi = 0x8c4268 + if ed_bss_sz > 0 { ed_bss_sz } else { 48 };
            bss_all_items.push((0x8c4260, ed_hi, RegionKind::Hole("ed".into())));
            placed_ranges.push((0x8c4260, ed_hi));
        }

        let mut raw_sources_sorted: Vec<String> = raw_obj_by_source.keys().cloned().collect();
        raw_sources_sorted.sort_by_key(|s| {
            let stem = Path::new(s).file_stem().unwrap().to_string_lossy().to_string();
            (!data_owner_stems.contains(&stem), s.clone())
        });
        let mut non_static_defined_ranges: Vec<(i64, i64)> = Vec::new();
        for s in &raw_sources_sorted {
            let raw_op = &raw_obj_by_source[s];
            let stem = Path::new(s).file_stem().unwrap().to_string_lossy().to_string();
            let parsed = lift_rs::tools::shell::coff::read_coff(&fs::read(raw_op).unwrap());
            for (&sec_n, sec) in &parsed.sections {
                if !matches!(sec.name.as_str(), ".data" | ".bss") || sec.size == 0 {
                    continue;
                }
                let mut by_val: BTreeMap<u32, Vec<&lift_rs::tools::shell::coff::CoffSymbol>> = BTreeMap::new();
                for sym in parsed.symbols.values() {
                    if sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$') {
                        by_val.entry(sym.value).or_default().push(sym);
                    }
                }
                let distinct_vals: Vec<u32> = by_val.keys().copied().collect();
                for (vi, &val) in distinct_vals.iter().enumerate() {
                    let start_off = val as usize;
                    let end_off = distinct_vals.get(vi + 1).copied().unwrap_or(sec.size) as usize;
                    if end_off <= start_off {
                        continue;
                    }
                    let slice_len = (end_off - start_off) as i64;
                    for sym in &by_val[&val] {
                        if sym.storage == 3 || sym.name.starts_with("__real@") || (sym.name.starts_with("??_") && !sym.name.starts_with("??_B")) {
                            continue;
                        }
                        let rva_opt = if owners_of_sym.get(&sym.name).is_some_and(|stems| stems.contains(&stem)) {
                            data_names.get(&sym.name).copied()
                        } else {
                            dat_symbol_rva(&sym.name)
                        };
                        if let Some(rva) = rva_opt {
                            if rva >= data_lo && rva < bss_hi {
                                non_static_defined_ranges.push((rva, rva + slice_len));
                                break;
                            }
                        }
                    }
                }
            }
        }

        let mut shared_config = if std::env::var("WPL_SHARED_BSS_GAPS").is_ok_and(|v| v == "1") { String::new() } else { std::env::var("WPL_SHARED_BSS").unwrap_or_default() };
        let mut shared_zero_gaps = std::env::var("WPL_SHARED_BSS_ZERO_GAPS").is_ok_and(|v| v == "1");
        for prepared in prepared_sources.values() {
            for line in prepared.rewritten.lines().map(str::trim) {
                if let Some(range) = line.strip_prefix("// @shared_bss ") {
                    if !shared_config.is_empty() { shared_config.push(','); }
                    shared_config.push_str(range);
                }
                shared_zero_gaps |= line == "// @shared_bss_zero_gaps";
            }
        }
        let shared_ranges = shared_bss::ranges(&shared_config)
            .unwrap_or_else(|e| fail(&e));
        splice_holes.shared_bss_composed = shared_ranges.len()
            < shared_config.split(',').filter(|range| !range.trim().is_empty()).count();

        let mut sparse_config = std::env::var("WPL_SHARED_BSS").unwrap_or_default();
        if !std::env::var("WPL_SHARED_BSS_GAPS").is_ok_and(|v| v == "1") { sparse_config.clear(); }
        let mut source_sparse_ranges = BTreeMap::new();
        for (source, prepared) in &prepared_sources {
            let mut config = String::new();
            for line in prepared.rewritten.lines().map(str::trim) {
                if let Some(range) = line.strip_prefix("// @sparse_bss ") {
                    if !config.is_empty() { config.push(','); }
                    config.push_str(range);
                }
            }
            if !config.is_empty() {
                if prepared.rewritten.lines().any(|line| line.trim().starts_with("// @sparse_bss_padding ")) {
                    // Named padding preserves a shared pool's source identities
                    // and module ordering. Keep its established layout instead
                    // of hash-renaming it as a source-local native overlay.
                    if !sparse_config.is_empty() { sparse_config.push(','); }
                    sparse_config.push_str(&config);
                } else {
                    source_sparse_ranges.insert(source.clone(), shared_bss::ranges(&config).unwrap_or_else(|e| fail(&e)));
                }
            }
        }
        let sparse_ranges = sparse_bss::ranges(&sparse_config).unwrap_or_else(|e| fail(&e));

        let mut auto_bss_syms_by_source: HashMap<String, HashSet<String>> = HashMap::new();
        let mut auto_bss_idents_by_source: HashMap<String, (i64, Vec<(String, i64)>, bool)> = HashMap::new();
        let mut auto_bss_sources: HashMap<String, String> = HashMap::new();
        let mut auto_bss_ranges: HashMap<String, (i64, i64)> = HashMap::new();
        let mut auto_bss_spans: HashMap<String, Vec<(i64, i64, String)>> = HashMap::new();
        let mut source_bss_spans: HashMap<String, Vec<(i64, i64, String)>> = HashMap::new();
        let mut auto_data_syms_by_source: HashMap<String, HashSet<String>> = HashMap::new();
        let mut auto_data_idents_by_source: HashMap<String, (i64, i64, Vec<String>)> = HashMap::new();
        for s in &raw_sources_sorted {
            let is_legacy_hole = [&rk_src, &rs_src, &rmath_src, &tp_src, &vx_src, &ww_src, &ed_src, &rm_src, &mbs_src, &bip_src]
                .iter()
                .any(|h| h.as_deref() == Some(s.as_str()));
            if is_legacy_hole {
                continue;
            }
            let raw_op = &raw_obj_by_source[s];
            let stem = Path::new(s).file_stem().unwrap().to_string_lossy().to_string();
            let parsed = lift_rs::tools::shell::coff::read_coff(&fs::read(raw_op).unwrap());
            let init_cores: HashSet<String> = parsed
                .symbols
                .values()
                .filter(|sym| sym.section > 0 && sym.kind & 0x20 != 0)
                .filter_map(|sym| unit_init::parse_init_symbol(&sym.name).filter(|&(_, is_f)| !is_f).map(|(c, _)| c.to_string()))
                .collect();
            let mut matched: Vec<(i64, i64, String, Vec<String>)> = Vec::new();
            for (&sec_n, sec) in &parsed.sections {
                if sec.name != ".bss" || sec.flags & COMDAT != 0 || sec.size == 0 {
                    continue;
                }
                let mut by_val: BTreeMap<u32, Vec<&lift_rs::tools::shell::coff::CoffSymbol>> = BTreeMap::new();
                for sym in parsed.symbols.values() {
                    if sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$') {
                        by_val.entry(sym.value).or_default().push(sym);
                    }
                }
                let distinct_vals: Vec<u32> = by_val.keys().copied().collect();
                for (vi, &val) in distinct_vals.iter().enumerate() {
                    let start_off = val as usize;
                    let end_off = distinct_vals.get(vi + 1).copied().unwrap_or(sec.size) as usize;
                    if end_off <= start_off {
                        continue;
                    }
                    let slice_len = (end_off - start_off) as i64;
                    let syms_here = &by_val[&val];
                    let mut found_here: Option<(i64, String)> = None;
                    for sym in syms_here {
                        if !matches!(sym.storage, 2 | 3) || is_fn_local_static_sym(&sym.name) || sym.name.starts_with("__real@") || sym.name.starts_with("??_") {
                            continue;
                        }
                        let Some(plain_id) = plain_cpp_data_ident(&sym.name) else { continue };
                        let rva_opt = owner_data_rva
                            .get(&(stem.clone(), sym.name.clone()))
                            .copied()
                            .or_else(|| owner_data_rva.get(&(stem.clone(), plain_id.to_string())).copied())
                            .or_else(|| {
                                prepared_sources[s]
                                    .dirs
                                    .iter()
                                    .find(|(dn, da)| (dn == &sym.name || dn == plain_id) && is_data_dir_rva(*da))
                                    .map(|(_, da)| *da)
                            })
                            .or_else(|| {
                                dat_symbol_rva(&sym.name).filter(|rva| {
                                    !data_direct_starts
                                        .get(rva)
                                        .is_some_and(|ostems| !ostems.is_empty() && !ostems.contains(&stem))
                                })
                            });
                        if let Some(rva) = rva_opt {
                            if unit_init::symbol_has_dynamic_init(&init_cores, &sym.name, Some(plain_id))
                                && !shared_bss::contains(&shared_ranges, rva, slice_len)
                            {
                                continue;
                            }
                            // An explicit shared range may retain a public BSS definition in /GL.
                            // It supplies a real compiler-owned prefix without turning public
                            // references into static aliases or borrowing another datum's bytes.
                            if sym.storage == 2 && !shared_bss::contains(&shared_ranges, rva, slice_len) {
                                continue;
                            }
                            if sym.storage == 2 {
                                public_bss_symbols.entry(s.clone()).or_default().push((sym.name.clone(), plain_id.to_string(), rva));
                            }
                            if bss_lo <= rva && rva < bss_hi && !(splice_holes.rm_plain_hi > 0 && rva >= 0x119a4b0 && rva < splice_holes.rm_plain_hi) {
                                found_here = Some((rva, plain_id.to_string()));
                                break;
                            }
                        }
                    }
                    if let Some((rva, ident)) = found_here {
                        let all_names: Vec<String> = syms_here
                            .iter()
                            .filter(|sym| !sym.name.starts_with("__real@") && !(sym.name.starts_with("??_") && !sym.name.starts_with("??_B")))
                            .map(|sym| sym.name.clone())
                            .collect();
                        matched.push((rva, slice_len, ident, all_names));
                    }
                }
            }
            if !matched.is_empty() {
                let order_statics = matched.windows(2).any(|w| w[0].0 > w[1].0);
                matched.sort_by_key(|m| m.0);
                for i in 0..matched.len().saturating_sub(1) {
                    let span = matched[i + 1].0 - matched[i].0;
                    if span > 0 && matched[i].1 > span && matched[i].1 - span <= 4 {
                        matched[i].1 = span;
                    }
                }
                source_bss_spans.insert(s.clone(), matched.iter().map(|(a, n, id, _)| (*a, *n, id.clone())).collect());
                let split_bss = std::env::var("WPL_SPLIT_BSS").is_ok_and(|value| value == "1")
                    || prepared_sources[s].rewritten.lines().any(|line| line.trim() == "// @split_bss");
                let spans: Vec<_> = matched.iter().map(|m| (m.0, m.1)).collect();
                let groups = bss_groups::ranges(&spans, split_bss)
                    .unwrap_or_else(|error| fail(&format!("{s}: {error}")));
                for (group_index, range) in groups.into_iter().enumerate() {
                    let mut matched = matched[range].to_vec();
                    let first_rva = matched[0].0;
                    let in_shared_bss = shared_ranges.iter().any(|&(slo, shi)| first_rva >= slo && first_rva < shi);
                    let public_prefix = public_bss_symbols.get(s).is_some_and(|symbols| {
                        symbols.iter().any(|(_, _, address)| *address == first_rva)
                    });
                    let mut pre_pad = 0i64;
                    // A public marker names the first byte of its compiler-owned
                    // prefix. Leading padding would move that ABI address.
                    let cand_pad = if public_prefix { 0i64 }
                    else if first_rva % 8 == 4 && (matched.len() >= 2 || matched[0].1 >= 8) && matched.iter().all(|m| m.1 >= 4) {
                        4i64
                    } else if first_rva % 8 == 0
                        && !in_shared_bss
                        && !split_bss
                        && matched[0].1 >= 16
                        && matched.iter().all(|m| m.1 >= 4)
                        && !data_direct_starts
                            .range(..first_rva)
                            .next_back()
                            .is_some_and(|(_, ostems)| ostems.contains(&stem))
                    {
                        8i64
                    } else {
                        0i64
                    };
                    if cand_pad > 0 {
                        let cand_lo = first_rva - cand_pad;
                        let same_abss = (cand_lo >= 0x119a4b0) == (first_rva >= 0x119a4b0)
                            && !(splice_holes.rm_plain_hi > 0 && cand_lo >= 0x119a4b0 && cand_lo < splice_holes.rm_plain_hi);
                        let free_placed = !placed_ranges.iter().any(|&(plo, phi)| cand_lo < phi && plo < first_rva);
                        let free_nonstatic = !non_static_defined_ranges.iter().any(|&(rlo, rhi)| cand_lo < rhi && rlo < first_rva);
                        let free_starts = data_direct_starts.range((cand_lo + 1)..first_rva).next().is_none();
                        if cand_lo >= bss_lo && same_abss && free_placed && free_nonstatic && free_starts {
                            pre_pad = cand_pad;
                        }
                    }
                    let hole_lo = first_rva - pre_pad;
                    let &(last_rva, last_len, ref last_id, _) = matched.last().unwrap();
                    let last_id = last_id.clone();
                    let mut next_limit = bss_hi;
                    if splice_holes.rm_plain_hi > 0 && hole_lo < 0x119a4b0 {
                        next_limit = next_limit.min(0x119a4b0);
                    }
                    for &(plo, _) in &placed_ranges {
                        if plo > first_rva {
                            next_limit = next_limit.min(plo);
                        }
                    }
                    for (&da, ostems) in data_direct_starts.range((last_rva + 1)..=bss_hi) {
                        if ostems.iter().any(|os| os != &stem) {
                            next_limit = next_limit.min(da);
                            break;
                        }
                    }
                    // Native COFF section sizes include tail alignment even when
                    // this source has only one (unsplit) compiler-owned group.
                    let last_len = bss_groups::tail_size(last_rva, last_len, next_limit)
                        .unwrap_or_else(|error| fail(&format!("{s}: {last_id}: {error}")));
                    matched.last_mut().unwrap().1 = last_len;
                    let hole_hi = last_rva + last_len;
                    if hole_hi > next_limit {
                        let avail_last = next_limit - last_rva;
                        fail(&format!(
                            "{s}: static .bss datum {last_id} at {:#x} compiled to {last_len} bytes, overrunning next retail datum at {:#x} (avail {avail_last})",
                            last_rva + BASE,
                            next_limit + BASE
                        ));
                    }
                    if !placed_ranges.iter().any(|&(plo, phi)| hole_lo < phi && plo < hole_hi) {
                        let group_key = if group_index == 0 { s.clone() } else { format!("{s}#{group_index}") };
                        bss_all_items.push((hole_lo, hole_hi, RegionKind::Hole(format!("auto_bss:{group_key}"))));
                        placed_ranges.push((hole_lo, hole_hi));
                        let sym_set = auto_bss_syms_by_source.entry(s.clone()).or_default();
                        auto_bss_sources.insert(group_key.clone(), s.clone());
                        auto_bss_ranges.insert(group_key.clone(), (hole_lo, hole_hi));
                        auto_bss_spans.insert(group_key.clone(), matched.iter().map(|(a, n, id, _)| (*a, *n, id.clone())).collect());
                        let entry = auto_bss_idents_by_source.entry(group_key).or_insert_with(|| (pre_pad, Vec::new(), order_statics && !split_bss));
                        entry.0 = pre_pad;
                        for (_, sz, id, names) in matched {
                            entry.1.push((id, sz));
                            for n in names {
                                sym_set.insert(n);
                            }
                        }
                    } else if pre_pad == 0 {
                        // A second TU can describe the same C-linkage storage
                        // with its own type. Leaving that static in .wplb makes
                        // a distinct zero-filled copy and lets /LTCG fold reads
                        // that retail performs against the shared datum.
                        for (rva, size, ident, names) in &matched {
                            if dat_symbol_rva(ident) == Some(*rva)
                                && names.iter().any(|name| name == ident)
                            {
                                if let Some((owner, _)) = auto_bss_spans.iter().find(|(owner, spans)| {
                                    spans.iter().any(|(at, extent, name)| at == rva && name == ident
                                        && sparse_bss::compatible_view(*rva, *size, *extent,
                                            source_sparse_ranges.get(s).map(Vec::as_slice).unwrap_or_default(),
                                            source_sparse_ranges.get(bss_groups::source(owner)).map(Vec::as_slice).unwrap_or_default()))
                                }) {
                                    bss_views.entry(s.clone()).or_default().push((ident.clone(), rva + BASE, bss_groups::source(owner).to_string()));
                                    placed_data_syms.insert(ident.clone(), *rva);
                                    unit_rel_absolutes.push((ident.clone(), rva + BASE));
                                    unit_rel_absolutes.push((shared_bss::constant_view_symbol(rva + BASE), rva + BASE));
                                }
                            }
                        }
                    }
                }
            }

            // Also check for contiguous file-scope static .data definitions (>= 2 statics)
            let mut matched_data: Vec<(i64, i64, String, Vec<String>)> = Vec::new();
            for (&sec_n, sec) in &parsed.sections {
                if sec.name != ".data" || sec.flags & COMDAT != 0 || sec.size == 0 {
                    continue;
                }
                let mut by_val: BTreeMap<u32, Vec<&lift_rs::tools::shell::coff::CoffSymbol>> = BTreeMap::new();
                for sym in parsed.symbols.values() {
                    if sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$') {
                        by_val.entry(sym.value).or_default().push(sym);
                    }
                }
                let distinct_vals: Vec<u32> = by_val.keys().copied().collect();
                for (vi, &val) in distinct_vals.iter().enumerate() {
                    let start_off = val as usize;
                    let end_off = distinct_vals.get(vi + 1).copied().unwrap_or(sec.size) as usize;
                    if end_off <= start_off {
                        continue;
                    }
                    let slice_len = (end_off - start_off) as i64;
                    let syms_here = &by_val[&val];
                    let mut found_here: Option<(i64, String)> = None;
                    for sym in syms_here {
                        if sym.storage != 3 || is_fn_local_static_sym(&sym.name) || sym.name.starts_with("__real@") || sym.name.starts_with("??_") {
                            continue;
                        }
                        let Some(plain_id) = plain_cpp_data_ident(&sym.name) else { continue };
                        if unit_init::symbol_has_dynamic_init(&init_cores, &sym.name, Some(plain_id)) {
                            continue;
                        }
                        let rva_opt = owner_data_rva
                            .get(&(stem.clone(), sym.name.clone()))
                            .copied()
                            .or_else(|| owner_data_rva.get(&(stem.clone(), plain_id.to_string())).copied())
                            .or_else(|| {
                                prepared_sources[s]
                                    .dirs
                                    .iter()
                                    .find(|(dn, da)| (dn == &sym.name || dn == plain_id) && is_data_dir_rva(*da))
                                    .map(|(_, da)| *da)
                            })
                            .or_else(|| {
                                dat_symbol_rva(&sym.name).filter(|rva| {
                                    !data_direct_starts
                                        .get(rva)
                                        .is_some_and(|ostems| !ostems.is_empty() && !ostems.contains(&stem))
                                })
                            });
                        if let Some(rva) = rva_opt {
                            if data_lo <= rva && rva < data_hi {
                                found_here = Some((rva, plain_id.to_string()));
                                break;
                            }
                        }
                    }
                    if let Some((rva, ident)) = found_here {
                        let mut exact_len = slice_len as usize;
                        if vi + 1 < distinct_vals.len() && start_off + exact_len <= sec.data.len() {
                            while exact_len > 1 {
                                let k = exact_len - 1;
                                let ro = start_off + k;
                                let pe_off = rva as usize + k;
                                let has_reloc = sec.relocations.iter().any(|&(roff, _, rtyp)| rtyp != 0x12 && roff as usize == ro);
                                if !has_reloc && sec.data[ro] == 0 && pe.get(pe_off).is_some_and(|&b| b != 0) {
                                    exact_len -= 1;
                                } else {
                                    break;
                                }
                            }
                            if let Some(sz) = static_narrow_data_size(&prepared_sources[s].rewritten, &ident) {
                                if sz < exact_len
                                    && sec.data[start_off + sz..start_off + exact_len].iter().all(|&b| b == 0)
                                    && !sec
                                        .relocations
                                        .iter()
                                        .any(|&(roff, _, rtyp)| rtyp != 0x12 && (roff as usize) >= start_off + sz && (roff as usize) < start_off + exact_len)
                                {
                                    exact_len = sz;
                                }
                            }
                        }
                        let all_names: Vec<String> = syms_here
                            .iter()
                            .filter(|sym| !sym.name.starts_with("__real@") && !(sym.name.starts_with("??_") && !sym.name.starts_with("??_B")))
                            .map(|sym| sym.name.clone())
                            .collect();
                        matched_data.push((rva, exact_len as i64, ident, all_names));
                    }
                }
            }
            let multi_contiguous = matched_data.len() >= 2
                && matched_data.windows(2).all(|w| w[1].0 >= w[0].0 + w[0].1 && w[1].0 - (w[0].0 + w[0].1) < 16);
            let single_spanning_rows = matched_data.len() == 1
                && (data_direct_starts
                    .range((matched_data[0].0 + 1)..(matched_data[0].0 + matched_data[0].1))
                    .any(|(_, ostems)| ostems.contains(&stem))
                    || prepared_sources[s]
                        .dirs
                        .iter()
                        .any(|(dn, da)| *da == matched_data[0].0 && (dn == &matched_data[0].2 || matched_data[0].3.contains(dn))));
            if multi_contiguous || single_spanning_rows {
                let first_rva = matched_data[0].0;
                let mut pre_pad = 0i64;
                let want_pad = if first_rva % 8 == 0 && (!single_spanning_rows || matched_data[0].1 >= 64) {
                    8
                } else if !single_spanning_rows && first_rva % 4 == 0 {
                    4
                } else if !single_spanning_rows && first_rva % 4 != 0 {
                    first_rva % 4
                } else {
                    0
                };
                let unaligned_pad = [want_pad];
                for &cand_pad in if want_pad == 8 { &[8i64, 4i64][..] } else if want_pad == 4 { &[4i64][..] } else if want_pad > 0 { &unaligned_pad[..] } else { &[][..] } {
                    let cand_lo = first_rva - cand_pad;
                    let free_placed = !placed_ranges.iter().any(|&(plo, phi)| cand_lo < phi && plo < first_rva);
                    let free_nonstatic = !non_static_defined_ranges.iter().any(|&(rlo, rhi)| {
                        cand_lo < rhi && rlo < first_rva && !(single_spanning_rows && rlo < cand_lo && rhi <= first_rva && rhi - cand_lo < 16)
                    });
                    let free_starts = data_direct_starts.range((cand_lo + 1)..first_rva).next().is_none();
                    if cand_lo >= data_lo && free_placed && free_nonstatic && free_starts {
                        pre_pad = cand_pad;
                        break;
                    }
                }
                let hole_lo = first_rva - pre_pad;
                let &(last_rva, last_len, _, _) = matched_data.last().unwrap();
                let mut next_limit = data_hi;
                for &(plo, _) in &placed_ranges {
                    if plo > first_rva {
                        next_limit = next_limit.min(plo);
                    }
                }
                for (&da, ostems) in data_direct_starts.range((last_rva + 1)..=data_hi) {
                    if ostems.iter().any(|os| os != &stem) {
                        next_limit = next_limit.min(da);
                        break;
                    }
                }
                let hole_hi = last_rva + last_len;
                if hole_hi <= next_limit && !placed_ranges.iter().any(|&(plo, phi)| hole_lo < phi && plo < hole_hi) {
                    data_items.push((hole_lo, hole_hi, RegionKind::Hole(format!("auto_data:{s}"))));
                    placed_ranges.push((hole_lo, hole_hi));
                    let sym_set = auto_data_syms_by_source.entry(s.clone()).or_default();
                    let entry = auto_data_idents_by_source
                        .entry(s.clone())
                        .or_insert_with(|| (first_rva, pre_pad, Vec::new()));
                    entry.0 = first_rva;
                    entry.1 = pre_pad;
                    for (_, _, id, names) in matched_data {
                        entry.2.push(id);
                        for n in names {
                            sym_set.insert(n);
                        }
                    }
                }
            }
        }

        let is_hole_sym = |s: &str, sym: &str| -> bool {
            if auto_bss_syms_by_source.get(s).is_some_and(|set| set.contains(sym)) {
                return true;
            }
            if auto_data_syms_by_source.get(s).is_some_and(|set| set.contains(sym)) {
                return true;
            }
            if rk_src.as_deref() == Some(s) && plain_cpp_data_ident(sym)
                .is_some_and(|id| rockall_data_identifiers.as_ref().unwrap().iter().any(|n| n == id)) {
                return true;
            }
            if rs_src.as_deref() == Some(s) && (sym.contains("rasterizer_states_decal_2_depth_bias") || sym.contains("rasterizer_states_mode_5_slope_scale_bias") || sym.contains("rasterizer_states_mode_7_depth_bias")) {
                return true;
            }
            if rmath_src.as_deref() == Some(s) && sym.starts_with("?global_") && !sym.contains("projection3d") {
                return true;
            }
            if dmgown_has_hole && dmgown_src.as_deref() == Some(s) && sym.contains("global_damage_owner_unknown") {
                return true;
            }
            if tp_src.as_deref() == Some(s) && (sym.contains("transport_startup_state") || sym.contains("transport_qos_globals")) {
                return true;
            }
            if vx_src.as_deref() == Some(s) && sym.contains("g_voice_interface_globals") {
                return true;
            }
            if ww_src.as_deref() == Some(s) && (sym.contains("watch_window_description") || sym.contains("watch_window_object_results")) {
                return true;
            }
            if ed_src.as_deref() == Some(s) && (sym.contains("DAT_828c4268") || sym.contains("DAT_828c4284") || sym.contains("DAT_828c4290")) {
                return true;
            }
            if rm_src.as_deref() == Some(s)
                && rasterizer_curve_identifier.as_ref().is_some_and(|id| sym.contains(&format!("?1??{id}@@"))) {
                return true;
            }
            if mbs_src.is_some()
                && matches!(
                    sym,
                    "?s_inv_real_one@?1??export_real@?$t_short_fixed@$07@@QBAMXZ@4MB"
                        | "??_B?1??export_real@?$t_short_fixed@$07@@QBAMXZ@51"
                        | "?s_real_one@?1??import_real@?$t_short_fixed@$0N@@@QAAXM@Z@4MB"
                        | "??_B?1??import_real@?$t_short_fixed@$0N@@@QAAXM@Z@51"
                )
            {
                return true;
            }
            if bip_src.is_some()
                && matches!(
                    sym,
                    "?s_inv_real_one@?1??export_real@?$t_short_fixed@$0N@@@QBAMXZ@4MB"
                        | "??_B?1??export_real@?$t_short_fixed@$0N@@@QBAMXZ@51"
                )
            {
                return true;
            }
            false
        };

        // Build unit_data objects
        let mut known_fn_rvas: HashMap<String, Option<i64>> = HashMap::new();
        for (&frva, f) in &functions {
            if let Some(ref sym) = f.symbol {
                let entry = known_fn_rvas.entry(sym.clone()).or_insert(Some(frva));
                if *entry != Some(frva) {
                    *entry = None;
                }
            }
        }
        let unit_data_dir = work.join("unit_data");
        fs::create_dir_all(&unit_data_dir).unwrap();
        for s in &raw_sources_sorted {
            let raw_op = &raw_obj_by_source[s];
            let stem = Path::new(s).file_stem().unwrap().to_string_lossy().to_string();
            let ostem = raw_op.file_stem().unwrap().to_string_lossy().to_string();
            let parsed = lift_rs::tools::shell::coff::read_coff(&fs::read(raw_op).unwrap());
            for vsym in parsed.symbols.values() {
                if !vsym.name.starts_with("??_7") || vsym.section <= 0 || vsym.value != 0 || data_names.contains_key(&vsym.name) {
                    continue;
                }
                let Some(vsec) = parsed.sections.get(&(vsym.section as usize)) else { continue };
                if vsec.size < 4 || vsec.size % 4 != 0 || vsec.data.len() < vsec.size as usize {
                    continue;
                }
                let mut slot_vas: Vec<(usize, u32)> = Vec::new();
                for &(roff, sidx, rtyp) in &vsec.relocations {
                    let ro = roff as usize;
                    if rtyp != ADDR32 || ro % 4 != 0 || ro + 4 > vsec.size as usize || vsec.data[ro..ro + 4] != [0, 0, 0, 0] {
                        continue;
                    }
                    let Some(tsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
                    let trva = prepared_sources[s]
                        .dirs
                        .iter()
                        .find(|(n, _)| n == &tsym.name)
                        .map(|(_, a)| *a)
                        .or_else(|| known_fn_rvas.get(&tsym.name).and_then(|&x| x));
                    if let Some(a) = trva {
                        slot_vas.push((ro, (a + BASE) as u32));
                    }
                }
                if slot_vas.is_empty() {
                    continue;
                }
                let limit = rdata_x_hi - vsec.size as i64;
                let mut found: Option<i64> = None;
                let mut ambiguous = false;
                let mut cand = rdata_sec.va;
                while cand <= limit {
                    let ok = slot_vas.iter().all(|&(off, expected)| {
                        let pos = (cand + off as i64) as usize;
                        pos + 4 <= pe.len() && u32::from_be_bytes(pe[pos..pos + 4].try_into().unwrap()) == expected
                    });
                    if ok {
                        if found.is_some() {
                            ambiguous = true;
                            break;
                        }
                        found = Some(cand);
                    }
                    cand += 4;
                }
                if let (false, Some(vt_rva)) = (ambiguous, found) {
                    data_names.insert(vsym.name.clone(), vt_rva);
                }
            }
            let init_cores: HashSet<String> = parsed
                .symbols
                .values()
                .filter(|sym| sym.section > 0 && sym.kind & 0x20 != 0)
                .filter_map(|sym| unit_init::parse_init_symbol(&sym.name).filter(|&(_, is_f)| !is_f).map(|(c, _)| c.to_string()))
                .collect();
            // Native SEH functions already have their data relocations externalized.
            // Only compiler-owned dynamic statics in the /GL body need placement.
            let private_scopes: HashSet<&str> = parsed.symbols.values()
                .filter(|sym| sym.storage == 3 && private_statics::is_guard(&sym.name))
                .filter_map(|sym| private_statics::function_scope(&sym.name))
                .filter(|scope| !unit_seh_drop_by_source.get(s).is_some_and(|names| names.iter().any(|n| n == scope)))
                .collect();
            let private_names: HashMap<String, (String, i64)> = parsed.symbols.values().filter(|sym| {
                sym.storage == 3 && sym.kind == 0 && private_statics::function_scope(&sym.name).is_some_and(|scope| private_scopes.contains(scope))
                    && parsed.sections.get(&(sym.section as usize)).is_some_and(|sec| sec.flags & UNINITIALIZED != 0)
            }).filter_map(|sym| {
                let resolved = data_names.get(&sym.name).filter(|_| owners_of_sym.get(&sym.name).is_some_and(|owners| owners.contains(&stem)))
                    .map(|&rva| (sym.name.clone(), rva))
                    .or_else(|| private_statics::canonical_guard(&sym.name, &stem, &data_names, &owners_of_sym))
                    .or_else(|| private_statics::canonical_variable(&sym.name, &stem, &data_names, &owners_of_sym));
                resolved.map(|value| (sym.name.clone(), value))
            }).collect();
            let mut private_placements = Vec::new();
            let unit_rdata_rlo: Option<(usize, i64)> = raw_unit_rdata.get(s).and_then(|&(rlo, _)| {
                let (&rsec, _) = parsed.sections.iter().find(|(_, sec)| sec.name == ".rdata$u")?;
                Some((rsec, rlo))
            });
            let udata_op = unit_data_dir.join(format!("{ostem}.obj"));
            let mut udata_parts: Vec<Part> = Vec::new();
            let mut udata_syms: Vec<(String, usize, u32)> = Vec::new();

            let resolve_unit_datum = |sec: &lift_rs::tools::shell::coff::CoffSection,
                                      syms_here: &[&lift_rs::tools::shell::coff::CoffSymbol],
                                      placed_data_syms: &HashMap<String, i64>,
                                      data_names: &HashMap<String, i64>|
             -> Option<(String, String, i64, &'static str, i64)> {
                let mut chosen: Option<(String, String, i64)> = None;
                for sym in syms_here {
                    if sym.name.starts_with("__real@") || (sym.name.starts_with("??_") && !sym.name.starts_with("??_B")) {
                        continue;
                    }
                    if is_hole_sym(s, &sym.name) || placed_data_syms.contains_key(&sym.name) {
                        continue;
                    }
                    let plain_id = plain_cpp_data_ident(&sym.name);
                    let dir_rva_opt = (sym.storage == 2 || unit_init::symbol_has_dynamic_init(&init_cores, &sym.name, plain_id))
                        .then(|| {
                            prepared_sources[s]
                                .dirs
                                .iter()
                                .find(|(dn, da)| (dn == &sym.name || plain_id.is_some_and(|id| dn == id)) && (is_data_dir_rva(*da) || (sec.name.starts_with(".tls") && is_tls_rva(*da))))
                                .map(|(_, da)| *da)
                        })
                        .flatten();
                    let rva_opt = if let Some((_, rva)) = private_names.get(&sym.name) {
                        Some(*rva)
                    } else if let Some(rva) = dir_rva_opt {
                        Some(rva)
                    } else if owners_of_sym.get(&sym.name).is_some_and(|stems| {
                        stems.contains(&stem)
                            || (stems.contains("headers")
                                && parsed.sections.values().any(|csec| {
                                    csec.flags & CODE != 0
                                        && csec.relocations.iter().any(|&(_, si, _)| {
                                            parsed.symbols.get(&(si as usize)).is_some_and(|rs| rs.name == sym.name)
                                        })
                                }))
                    }) {
                        data_names
                            .get(&sym.name)
                            .copied()
                            .or_else(|| owner_data_rva.get(&(stem.clone(), sym.name.clone())).copied())
                    } else if unit_init::symbol_has_dynamic_init(&init_cores, &sym.name, plain_id) {
                        owner_data_rva
                            .get(&(stem.clone(), sym.name.clone()))
                            .copied()
                            .or_else(|| plain_id.and_then(|id| owner_data_rva.get(&(stem.clone(), id.to_string())).copied()))
                    } else {
                        dat_symbol_rva(&sym.name)
                    };
                    if let Some(rva) = rva_opt {
                        let canonical = private_names.get(&sym.name).map_or(&sym.name, |(name, _)| name);
                        chosen = Some((sym.name.clone(), canonical.clone(), rva));
                        break;
                    }
                }
                let (native_sym, primary_sym, rva) = chosen?;
                // (a thread-local datum, compiled into .tls$, goes only into retail's template, and nothing else does)
                let in_tls = tls_lo <= rva && rva < tls_hi;
                if sec.name.starts_with(".tls") != in_tls {
                    return None;
                }
                let (reg_kind, reg_hi) = if in_tls {
                    ("tls", tls_hi)
                } else if qdata_lo <= rva && rva < qdata_hi {
                    if sec.flags & UNINITIALIZED != 0 {
                        return None;
                    }
                    ("qdata", qdata_hi)
                } else if data_lo <= rva && rva < data_hi {
                    ("data", data_hi)
                } else if bss_lo <= rva && rva < bss_hi {
                    if splice_holes.rm_plain_hi > 0 && rva >= 0x119a4b0 && rva < splice_holes.rm_plain_hi {
                        return None;
                    }
                    ("bss", bss_hi)
                } else {
                    return None;
                };
                Some((native_sym, primary_sym, rva, reg_kind, reg_hi))
            };

            let mut unit_datum_starts: BTreeSet<i64> = BTreeSet::new();
            for (&sec_n, sec) in &parsed.sections {
                if !matches!(sec.name.as_str(), ".rdata" | ".data" | ".bss" | ".tls$" | ".tls") {
                    continue;
                }
                let mut by_val: BTreeMap<u32, Vec<&lift_rs::tools::shell::coff::CoffSymbol>> = BTreeMap::new();
                for sym in parsed.symbols.values() {
                    if sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$') {
                        by_val.entry(sym.value).or_default().push(sym);
                    }
                }
                let distinct_vals: Vec<u32> = by_val.keys().copied().collect();
                for (vi, &val) in distinct_vals.iter().enumerate() {
                    let start_off = val as usize;
                    let end_off = distinct_vals.get(vi + 1).copied().unwrap_or(sec.size) as usize;
                    if end_off <= start_off {
                        continue;
                    }
                    if let Some((_, _, rva, _, _)) = resolve_unit_datum(sec, &by_val[&val], &placed_data_syms, &data_names) {
                        unit_datum_starts.insert(rva);
                    }
                }
            }

            for (&sec_n, sec) in &parsed.sections {
                if !matches!(sec.name.as_str(), ".rdata" | ".data" | ".bss" | ".tls$" | ".tls") {
                    continue;
                }
                let mut by_val: BTreeMap<u32, Vec<&lift_rs::tools::shell::coff::CoffSymbol>> = BTreeMap::new();
                for sym in parsed.symbols.values() {
                    if sym.section == sec_n as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$') {
                        by_val.entry(sym.value).or_default().push(sym);
                    }
                }
                let distinct_vals: Vec<u32> = by_val.keys().copied().collect();
                for (vi, &val) in distinct_vals.iter().enumerate() {
                    let start_off = val as usize;
                    let end_off = distinct_vals.get(vi + 1).copied().unwrap_or(sec.size) as usize;
                    if end_off <= start_off {
                        continue;
                    }
                    let syms_here = &by_val[&val];
                    let Some((native_sym, primary_sym, rva, reg_kind, reg_hi)) = resolve_unit_datum(sec, syms_here, &placed_data_syms, &data_names) else {
                        continue;
                    };

                    let mut next_limit = reg_hi;
                    if reg_kind == "bss" && splice_holes.rm_plain_hi > 0 && rva < 0x119a4b0 {
                        next_limit = next_limit.min(0x119a4b0);
                    }
                    for &(plo, _) in &placed_ranges {
                        if plo > rva {
                            next_limit = next_limit.min(plo);
                        }
                    }
                    if let Some(&same_next) = unit_datum_starts.range((rva + 1)..=reg_hi).next() {
                        next_limit = next_limit.min(same_next);
                    }
                    if reg_kind == "tls" {
                        if let Some(&named_next) = tls_named_starts.range((rva + 1)..reg_hi).next() {
                            next_limit = next_limit.min(named_next);
                        }
                    }
                    for (&da, ostems) in data_direct_starts.range((rva + 1)..=reg_hi) {
                        if ostems.iter().any(|os| os != &stem) {
                            next_limit = next_limit.min(da);
                            break;
                        }
                    }

                    let mut slice_len = end_off - start_off;
                    if matches!(reg_kind, "data" | "qdata" | "bss")
                        && !(reg_kind == "bss" && private_names.contains_key(&native_sym))
                    {
                        if let Some(sz) = unit_datum_narrow_size(&prepared_sources[s].rewritten, &native_sym)
                            .or_else(|| unit_datum_narrow_size(&prepared_sources[s].rewritten, &primary_sym))
                        {
                            let trailing_zero = sec.flags & UNINITIALIZED != 0
                                || (start_off + slice_len <= sec.data.len()
                                    && sec.data[start_off + sz.min(slice_len)..start_off + slice_len].iter().all(|&b| b == 0));
                            let no_trailing_reloc = !sec
                                .relocations
                                .iter()
                                .any(|&(roff, _, rtyp)| rtyp != 0x12 && (roff as usize) >= start_off + sz && (roff as usize) < start_off + slice_len);
                            if sz > 0 && sz < slice_len && slice_len - sz < 16 && trailing_zero && no_trailing_reloc {
                                slice_len = sz;
                            }
                        }
                    }
                    if rva + (slice_len as i64) > next_limit {
                        let avail = (next_limit - rva).max(0) as usize;
                        let covered_by_auto_data_pre = reg_kind == "data"
                            && auto_data_idents_by_source
                                .values()
                                .any(|&(frva, ppad, _)| ppad > 0 && next_limit >= frva - ppad && rva + (slice_len as i64) <= frva);
                        let pad_trim_ok = avail > 0
                            && slice_len - avail < 16
                            && (covered_by_auto_data_pre
                                || ((sec.flags & UNINITIALIZED != 0 || (start_off + avail <= sec.data.len() && end_off <= sec.data.len() && sec.data[start_off + avail..end_off].iter().all(|&b| b == 0)))
                                    && !sec.relocations.iter().any(|&(roff, _, rtyp)| rtyp != 0x12 && (roff as usize) >= start_off + avail && (roff as usize) < end_off)));
                        if pad_trim_ok {
                            slice_len = avail;
                        } else {
                            fail(&format!(
                                "{s}: datum {primary_sym} at {:#x} compiled to {slice_len} bytes, overrunning next retail datum at {:#x} (avail {avail})",
                                rva + BASE,
                                next_limit + BASE
                            ));
                        }
                    }
                    if reg_kind == "tls" {
                        if let Some(&(plo, phi)) = placed_ranges.iter().find(|&&(plo, phi)| rva < phi && plo < rva + slice_len as i64) {
                            fail(&format!(
                                "{s}: thread-local {primary_sym} at {:#x}..{:#x} overlaps a datum another source already placed in .tls at {:#x}..{:#x}",
                                rva + BASE,
                                rva + slice_len as i64 + BASE,
                                plo + BASE,
                                phi + BASE
                            ));
                        }
                    }
                    if placed_ranges.iter().any(|&(plo, phi)| rva < phi && plo < rva + slice_len as i64) {
                        // (an identical-data fold: retail's link folded identical read-only data into one datum, two
                        // names at one address, 0x82000f00 havok_proxies' setNeg4 negateMask and hkVector4Util::
                        // mulSigns4's signmask. A datum of exactly a placed read-only datum's range and bytes, neither
                        // with a relocation, is that datum by a second name: an alternate name, recorded)
                        let bytes = sec.data.get(start_off..start_off + slice_len);
                        let relocated = sec.relocations.iter().any(|&(roff, _, _)| (roff as usize) >= start_off && (roff as usize) < start_off + slice_len);
                        if let (true, false, Some(bytes), Some((kept_len, kept_bytes, kept_sym, kept_src))) = (reg_kind == "qdata", relocated, bytes, ro_parts.get(&rva)) {
                            if *kept_len == slice_len && kept_bytes.as_slice() == bytes {
                                for sym in syms_here {
                                    if sym.name.starts_with("__real@") || (sym.name.starts_with("??_") && !sym.name.starts_with("??_B")) || is_hole_sym(s, &sym.name) {
                                        continue;
                                    }
                                    let canonical = private_names.get(&sym.name).map_or(&sym.name, |(name, _)| name);
                                    if !placed_data_syms.contains_key(canonical) {
                                        placed_data_syms.insert(canonical.clone(), rva);
                                        placed_data_syms_by_source.entry(s.clone()).or_default().push(canonical.clone());
                                        data_folds.push((rva, slice_len, canonical.clone(), s.clone(), kept_sym.clone(), kept_src.clone()));
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    if reg_kind == "bss" && sec.flags & UNINITIALIZED == 0 {
                        if end_off > sec.data.len() || !sec.data[start_off..start_off + slice_len].iter().all(|&b| b == 0) {
                            fail(&format!("{s}: non-zero initialized datum {primary_sym} mapped into retail .bss at {:#x}", rva + BASE));
                        }
                    }

                    let mut relocs: Vec<(u32, String, u16)> = Vec::new();
                    for &(roff, sidx, rtyp) in &sec.relocations {
                        if rtyp == 0x12 {
                            continue;
                        }
                        let ro = roff as usize;
                        if ro < start_off || ro >= start_off + slice_len {
                            continue;
                        }
                        let rsym = &parsed.symbols[&(sidx as usize)];
                        let target_name = if let Some((rdata_u_sec, rlo)) = unit_rdata_rlo.filter(|&(ru, _)| rsym.section == ru as i16) {
                            let _ = rdata_u_sec;
                            let syn = format!("__wpl_rel_{ostem}_{sec_n}_{roff}");
                            unit_rel_absolutes.push((syn.clone(), rlo + rsym.value as i64 + BASE));
                            syn
                        } else if rsym.section > 0 && rsym.storage != 2 {
                            let internal_rva = placed_data_syms
                                .get(&rsym.name)
                                .copied()
                                .or_else(|| data_names.get(&rsym.name).copied())
                                .or_else(|| dat_symbol_rva(&rsym.name));
                            if let Some(irva) = internal_rva {
                                let syn = format!("__wpl_rel_{ostem}_{sec_n}_{roff}");
                                unit_rel_absolutes.push((syn.clone(), irva + BASE));
                                syn
                            } else {
                                rsym.name.clone()
                            }
                        } else if rsym.name.starts_with("??_7") && rsym.value == 0 {
                            let vt_rva = data_names.get(&rsym.name).copied().or_else(|| {
                                if reg_kind == "data" && rtyp == ADDR32 && ro + 4 <= sec.data.len() && sec.data[ro..ro + 4] == [0, 0, 0, 0] {
                                    let pe_off = (rva + (ro - start_off) as i64) as usize;
                                    if pe_off + 4 <= pe.len() {
                                        let cand = u32::from_be_bytes(pe[pe_off..pe_off + 4].try_into().unwrap()) as i64 - BASE;
                                        if cand >= rdata_sec.va && cand < rdata_x_hi {
                                            return Some(cand);
                                        }
                                    }
                                }
                                None
                            });
                            if let Some(vrva) = vt_rva {
                                data_names.entry(rsym.name.clone()).or_insert(vrva);
                                let syn = format!("__wpl_rel_{ostem}_{sec_n}_{roff}");
                                unit_rel_absolutes.push((syn.clone(), vrva + BASE));
                                syn
                            } else {
                                rsym.name.clone()
                            }
                        } else if rsym.name.starts_with("??_C@") && rsym.section > 0 && rsym.value == 0 {
                            let rsec = &parsed.sections[&(rsym.section as usize)];
                            let home_opt = data_names
                                .get(&rsym.name)
                                .copied()
                                .and_then(|a| verify_string_at(pe, a, &rsym.name, &rsec.data).map(|l| (a, l)))
                                .or_else(|| {
                                    if (reg_kind == "data" || reg_kind == "qdata")
                                        && rtyp == ADDR32
                                        && ro + 4 <= sec.data.len()
                                        && sec.data[ro..ro + 4] == [0, 0, 0, 0]
                                    {
                                        let pe_off = (rva + (ro - start_off) as i64) as usize;
                                        if pe_off + 4 <= pe.len() {
                                            let cand = u32::from_be_bytes(pe[pe_off..pe_off + 4].try_into().unwrap()) as i64 - BASE;
                                            if cand >= rdata_sec.va && cand < rdata_x_hi {
                                                return verify_string_at(pe, cand, &rsym.name, &rsec.data).map(|l| (cand, l));
                                            }
                                        }
                                    }
                                    None
                                })
                                .or_else(|| {
                                    prepared_sources[s]
                                        .strings
                                        .iter()
                                        .find_map(|&(a, _)| verify_string_at(pe, a, &rsym.name, &rsec.data).map(|l| (a, l)))
                                });
                            if let Some((home, len)) = home_opt {
                                data_names.entry(rsym.name.clone()).or_insert(home);
                                let syn = format!("__wpl_rel_{ostem}_{sec_n}_{roff}");
                                unit_seh_strings.push((syn.clone(), home, len));
                                string_addresses.push((home, len));
                                syn
                            } else {
                                rsym.name.clone()
                            }
                        } else {
                            rsym.name.clone()
                        };
                        relocs.push(((ro - start_off) as u32, target_name, rtyp));
                    }

                    let orig_align = sec.flags & ALIGN_MASK;
                    let align_flg = min_align_flag(rva, orig_align);
                    let (part_data, part_uninit, part_flags) = match reg_kind {
                        "qdata" => {
                            let bytes = sec.data[start_off..start_off + slice_len].to_vec();
                            (bytes, 0, (rdata_sec.flags & !ALIGN_MASK & !COMDAT) | INITIALIZED | align_flg)
                        }
                        "data" => {
                            let bytes = if sec.flags & UNINITIALIZED != 0 {
                                vec![0u8; slice_len]
                            } else {
                                sec.data[start_off..start_off + slice_len].to_vec()
                            };
                            (bytes, 0, (data_sec.flags & !ALIGN_MASK & !COMDAT & !UNINITIALIZED) | INITIALIZED | align_flg)
                        }
                        // (the template is initialized data: its bytes as compiled, zeros included)
                        "tls" => {
                            let bytes = if sec.flags & UNINITIALIZED != 0 || sec.data.len() < start_off + slice_len {
                                vec![0u8; slice_len]
                            } else {
                                sec.data[start_off..start_off + slice_len].to_vec()
                            };
                            (bytes, 0, (tls_flags & !ALIGN_MASK & !COMDAT & !UNINITIALIZED) | INITIALIZED | align_flg)
                        }
                        _ => (Vec::new(), slice_len as u32, (data_sec.flags & !ALIGN_MASK & !COMDAT & !INITIALIZED) | UNINITIALIZED | align_flg),
                    };

                    let part_idx = udata_parts.len();
                    if private_names.contains_key(&native_sym) && reg_kind == "bss" {
                        if !relocs.is_empty() || slice_len != end_off - start_off {
                            fail(&format!("{s}: private static {native_sym} requires an untrimmed, relocation-free BSS contribution"));
                        }
                        private_placements.push(private_statics::Placement {
                            function: private_statics::function_scope(&native_sym).unwrap().to_string(),
                            ident: private_statics::ident(&native_sym).map(String::from),
                            native_name: native_sym,
                            canonical_name: primary_sym.clone(),
                            part: part_idx,
                            segment: String::new(),
                        });
                    }
                    // (a read-only datum without relocations: a later identical one may fold into it)
                    let fold_bytes = (reg_kind == "qdata"
                        && relocs.is_empty()
                        && !sec.relocations.iter().any(|&(roff, _, _)| (roff as usize) >= start_off && (roff as usize) < start_off + slice_len))
                        .then(|| part_data.clone());
                    udata_parts.push(Part {
                        name: ".udata".into(),
                        data: part_data,
                        uninitialized: part_uninit,
                        flags: part_flags,
                        comdat: None,
                        relocations: relocs,
                        associative: None,
                    });
                    for sym in syms_here {
                        if sym.name.starts_with("__real@") || (sym.name.starts_with("??_") && !sym.name.starts_with("??_B")) || is_hole_sym(s, &sym.name) {
                            continue;
                        }
                        let canonical = private_names.get(&sym.name).map_or(&sym.name, |(name, _)| name);
                        if !placed_data_syms.contains_key(canonical) {
                            udata_syms.push((canonical.clone(), part_idx, 0));
                            placed_data_syms.insert(canonical.clone(), rva);
                            placed_data_syms_by_source.entry(s.clone()).or_default().push(canonical.clone());
                        }
                    }
                    if let Some(bytes) = fold_bytes {
                        if let Some((kept, _, _)) = udata_syms.iter().find(|(_, p, _)| *p == part_idx) {
                            ro_parts.insert(rva, (slice_len, bytes, kept.clone(), s.clone()));
                        }
                    }
                    placed_ranges.push((rva, rva + slice_len as i64));
                    let item = (rva, rva + slice_len as i64, RegionKind::UnitData(udata_op.clone(), part_idx));
                    match reg_kind {
                        "qdata" => qdata_items.push(item),
                        "data" => data_items.push(item),
                        "tls" => {
                            tls_sources.insert(s.clone());
                            tls_items.push(item)
                        }
                        _ => bss_all_items.push(item),
                    }
                }
            }
            if !private_placements.is_empty() {
                for sym in parsed.symbols.values().filter(|sym| sym.storage == 3 && sym.kind == 0) {
                    let Some(function) = private_statics::function_scope(&sym.name) else { continue };
                    if private_placements.iter().any(|p| p.function == function)
                        && parsed.sections.get(&(sym.section as usize)).is_some_and(|sec| sec.flags & UNINITIALIZED != 0)
                        && !private_placements.iter().any(|p| p.native_name == sym.name)
                    {
                        fail(&format!("{s}: private-static placement would leave {0} unmapped", sym.name));
                    }
                }
                private_statics_by_source.insert(s.clone(), (udata_op.clone(), private_placements));
            }
            if !udata_parts.is_empty() {
                fs::write(&udata_op, coff(&udata_parts, &udata_syms)).unwrap();
                unit_data_objs.push(udata_op);
            }
        }

        // Build unit_init objects (.text$yc / .text$yd dynamic initializers and atexit destructors)
        {
            let text_sec = image.sections.iter().find(|x| x.name == ".text").unwrap();
            let code_lo = text_sec.va;
            let code_hi = text_sec.va + text_sec.rsize.min(text_sec.vsize);
            let atexit_rva = names.get("atexit").or_else(|| names.get("_atexit")).copied();
            let all_dir_names: HashSet<String> = prepared_sources
                .values()
                .flat_map(|ps| ps.dirs.iter().map(|(dn, _)| dn.clone()))
                .collect();
            let ladders = image.ladders();
            let import_stubs_init = ltcg.project.import_stubs().unwrap_or_default();
            let retail_fn_names: HashSet<String> = {
                let mut at: HashMap<String, Option<i64>> = HashMap::new();
                for l in fs::read_to_string(root.join("local/debugnames/retail-names.tsv")).unwrap_or_default().lines().skip(1) {
                    let c: Vec<&str> = l.split('\t').collect();
                    let Some(Ok(rva)) = c.first().map(|r| i64::from_str_radix(r.trim_start_matches("0x"), 16)) else { continue };
                    for n in c.get(6).into_iter().copied().chain(c.get(10).into_iter().flat_map(|a| a.split(['|', ',', ' ']))).filter(|n| !n.is_empty() && *n != "-") {
                        let e = at.entry(n.to_string()).or_insert(Some(rva));
                        if *e != Some(rva) {
                            *e = None;
                        }
                    }
                }
                at.into_iter().filter_map(|(n, r)| r.map(|_| n)).collect()
            };
            let mut crt_entries_cache: Option<Vec<unit_init::CrtEntry>> = None;
            let unit_init_dir = work.join("unit_init");
            let mut created_dir = false;
            for s in &raw_sources_sorted {
                let raw_op = &raw_obj_by_source[s];
                let raw_bytes = fs::read(raw_op).unwrap();
                if !raw_bytes.windows(8).any(|w| w == b".text$yc" || w == b".text$yd") {
                    continue;
                }
                let crt_entries = crt_entries_cache.get_or_insert_with(|| {
                    let Some(crt_rva) = unit_init::find_retail_crt_table(pe, data_sec.va, code_lo, code_hi)
                        .or_else(|| unit_init::find_retail_crt_table(pe, rdata_sec.va, code_lo, code_hi))
                    else {
                        fail("failed to locate retail .CRT$XCU pointer table in .data/.rdata");
                    };
                    unit_init::scan_crt_entries(pe, crt_rva, code_lo, code_hi, rdata_sec.va, bss_hi, atexit_rva, &extents)
                });
                let stem = Path::new(s).file_stem().unwrap().to_string_lossy().to_string();
                let ostem = raw_op.file_stem().unwrap().to_string_lossy().to_string();
                let extracted = unit_init::extract_unit_inits(
                    s,
                    &ostem,
                    &stem,
                    &raw_bytes,
                    crt_entries,
                    code_lo,
                    code_hi,
                    data_lo,
                    &prepared_sources[s].dirs,
                    &extents,
                    &placed_data_syms,
                    &owner_data_rva,
                    &data_names,
                    &owners_of_sym,
                    multi_unit_rdata.get(s),
                    |sym_name, sec_data| {
                        data_names
                            .get(sym_name)
                            .copied()
                            .and_then(|a| verify_string_at(pe, a, sym_name, sec_data).map(|l| (a, l)))
                            .or_else(|| {
                                prepared_sources[s]
                                    .strings
                                    .iter()
                                    .find_map(|&(a, _)| verify_string_at(pe, a, sym_name, sec_data).map(|l| (a, l)))
                            })
                    },
                    |sym_name, cand_rvas| {
                        let hex = sym_name.strip_prefix("__real@")?;
                        if let Some(rvas) = cand_rvas {
                            let mut m = rvas.iter().copied().filter(|&a| verify_real_at(pe, a, hex));
                            if let Some(first) = m.next() {
                                if m.next().is_none() {
                                    return Some(first);
                                }
                            }
                        }
                        data_names.get(sym_name).copied().filter(|&a| verify_real_at(pe, a, hex))
                    },
                    |sym_name| {
                        names.contains_key(sym_name)
                            || known_fn_rvas.contains_key(sym_name)
                            || address_names.values().any(|an| an == sym_name)
                            || all_dir_names.contains(sym_name)
                            || retail_fn_names.contains(sym_name)
                            || import_stubs_init.contains_key(sym_name)
                            || data_names.contains_key(sym_name)
                            || placed_data_syms.contains_key(sym_name)
                            || ladders.contains_key(sym_name)
                            || sym_name == "_tls_index"
                            || sym_name == "_fltused"
                            || sym_name.starts_with("__imp_")
                            || sym_name.starts_with("__real@")
                    },
                )
                .unwrap_or_else(|e| fail(&e));
                if let Some(ext) = extracted {
                    if !created_dir {
                        fs::create_dir_all(&unit_init_dir).unwrap();
                        created_dir = true;
                    }
                    let init_op = unit_init_dir.join(format!("{ostem}.obj"));
                    fs::write(&init_op, &ext.object_bytes).unwrap();
                    unit_init_objs.push(init_op);
                    unit_init_sources.insert(s.clone());
                    for (sn, sa, sl) in ext.strings {
                        unit_seh_strings.push((sn, sa, sl));
                        string_addresses.push((sa, sl));
                    }
                    unit_rel_absolutes.extend(ext.rel_absolutes);
                    unit_inits_placed.extend(ext.placed);
                }
            }
            if !unit_inits_placed.is_empty() {
                unit_inits_placed.sort_by_key(|&(r, _, _)| r);
                eprintln!("initializers: {} from source", unit_inits_placed.len());
            }
        }

        // Partition .qdata, .rdata$x, .data, and .abss/.bss and assign final subsection names
        qdata_partition = partition_region(qdata_lo, qdata_hi, qdata_items).unwrap_or_else(|e| fail(&format!("qdata partition: {e}")));
        rdata_x_partition = partition_region(rdata_x_lo, rdata_x_hi, rdata_x_items).unwrap_or_else(|e| fail(&format!("rdata$x partition: {e}")));
        data_partition = partition_region(data_lo, data_hi, data_items).unwrap_or_else(|e| fail(&format!("data partition: {e}")));
        if !tls_items.is_empty() {
            tls_partition = partition_region(tls_lo, tls_hi, tls_items).unwrap_or_else(|e| fail(&format!("tls partition: {e}")));
            let placed = tls_partition.iter().filter(|p| matches!(p.kind, RegionKind::UnitData(..))).count();
            eprintln!("tls: {placed} thread-local datums from source in retail's .tls {:#x}..{:#x} ({} pieces)", tls_lo + BASE, tls_hi + BASE, tls_partition.len());
        }
        // A sparse compiler section is only a layout model for this source's
        // statics. Its foreign intervals keep their ordinary image ownership.
        for (source, ranges) in source_sparse_ranges {
            for (lo, hi) in ranges {
                let mut members = Vec::new();
                let mut spans = Vec::new();
                for (group, original) in &auto_bss_sources {
                    if original != &source { continue; }
                    let group_spans = &auto_bss_spans[group];
                    if !group_spans.iter().any(|(a, n, _)| *a < hi && lo < *a + *n) { continue; }
                    if !group_spans.iter().all(|(a, n, _)| lo <= *a && *a + *n <= hi) {
                        fail(&format!("{source}: sparse BSS range cuts a static group"));
                    }
                    members.push(group.clone());
                    spans.extend(group_spans.iter().cloned());
                    let pad = &mut auto_bss_idents_by_source.get_mut(group).unwrap().0;
                    if let Some((a, _, _)) = bss_all_items.iter_mut().find(|(_, _, kind)| matches!(kind, RegionKind::Hole(tag) if tag == &format!("auto_bss:{group}"))) {
                        *a += *pad;
                    }
                    *pad = 0;
                }
                let borrowed: Vec<_> = bss_views.get(&source).into_iter().flatten()
                    .map(|(ident, address, _)| (*address - BASE, ident.clone())).collect();
                if spans.is_empty() && sparse_bss::entirely_borrowed((lo, hi),
                    source_bss_spans.get(&source).map(Vec::as_slice).unwrap_or_default(), &borrowed)
                {
                    // Every declared static already has a verified shared type
                    // view. Its owner's compiler layout supplies these offsets.
                    continue;
                }
                let overlay = sparse_bss::Overlay::new(source.clone(), splice_holes.sparse_overlays.len(), members, spans, pe)
                    .unwrap_or_else(|e| fail(&e));
                splice_holes.sparse_overlays.push(overlay);
            }
        }
        let shared_sources = if shared_zero_gaps {
            shared_bss::merge_zeroed(&mut bss_all_items, &shared_ranges, pe)
        } else {
            shared_bss::merge(&mut bss_all_items, &shared_ranges)
        }.unwrap_or_else(|e| fail(&e));
        for (primary, members) in &shared_sources {
            splice_holes.shared_bss_source_order.push(std::iter::once(primary.clone()).chain(members.iter().cloned()).collect());
        }
        if splice_holes.shared_bss_composed {
            splice_holes.shared_bss_source_order.sort_by_key(|sources| {
                let tag = format!("auto_bss:{}", sources[0]);
                bss_all_items.iter().find_map(|(lo, _, kind)| {
                    matches!(kind, RegionKind::Hole(source) if source == &tag).then_some(*lo)
                }).unwrap_or_else(|| fail(&format!("shared BSS pool lost its extent: {}", sources[0])))
            });
        } else {
            splice_holes.shared_bss_source_order.sort();
        }
        for (lo, hi, kind) in &mut bss_all_items {
            if !sparse_ranges.iter().any(|&(a, b)| a <= *lo && *hi <= b) { continue; }
            if let RegionKind::Hole(tag) = kind {
                if let Some(source) = tag.strip_prefix("auto_bss:") {
                    if let Some((pad, _, _)) = auto_bss_idents_by_source.get_mut(source) {
                        *lo += *pad; *pad = 0;
                    }
                }
            }
        }
        let (sparse_sources, shared_padding) = sparse_bss::merge_zeroed(&mut bss_all_items, &sparse_ranges, pe)
            .unwrap_or_else(|e| fail(&e));
        if splice_holes.rm_plain_hi > 0 {
            let (abss_it, bss_it): (Vec<_>, Vec<_>) = bss_all_items.into_iter().partition(|x| x.1 <= 0x119a4b0);
            abss_partition = partition_region(bss_lo, 0x119a4b0, abss_it).unwrap_or_else(|e| fail(&format!("abss partition: {e}")));
            bss_partition = partition_region(splice_holes.rm_plain_hi, bss_hi, bss_it).unwrap_or_else(|e| fail(&format!("bss partition: {e}")));
        } else {
            bss_partition = partition_region(bss_lo, bss_hi, bss_all_items).unwrap_or_else(|e| fail(&format!("bss partition: {e}")));
        }

        // Extra keep symbols must not collide with any original partition index.
        let mut next_bss_keep_idx = abss_partition.len().max(bss_partition.len());
        for overlay in &mut splice_holes.sparse_overlays {
            overlay.keep_index = next_bss_keep_idx;
            next_bss_keep_idx += 1;
        }
        let mut rename_ops: HashMap<PathBuf, Vec<(usize, String)>> = HashMap::new();
        for (prefix, is_abss, pieces) in [
            (".qdata$g", false, &qdata_partition),
            (".rdata$x", false, &rdata_x_partition),
            (".data$g", false, &data_partition),
            (".abss$g", true, &abss_partition),
            (".bss$g", false, &bss_partition),
            (".tls$g", false, &tls_partition),
        ] {
            for p in pieces {
                let sec_name = format!("{prefix}{:05}", p.idx);
                match &p.kind {
                    RegionKind::Gap => {}
                    RegionKind::UnitData(op, part_idx) => {
                        for (private_op, placements) in private_statics_by_source.values_mut() {
                            if private_op == op {
                                for placement in placements.iter_mut().filter(|p| p.part == *part_idx) {
                                    placement.segment = sec_name.clone();
                                }
                            }
                        }
                        rename_ops.entry(op.clone()).or_default().push((*part_idx + 1, sec_name));
                    }
                    RegionKind::UnitSeh(op, Some(xsec)) => {
                        rename_ops.entry(op.clone()).or_default().push((*xsec, sec_name));
                    }
                    RegionKind::UnitSeh(_, None) => {}
                    RegionKind::Hole(tag) => match tag.as_str() {
                        "rk" => splice_holes.rk_idx = Some(p.idx),
                        "rs" => splice_holes.rs_idx = Some(p.idx),
                        "rmath" => splice_holes.rmath_idx = Some(p.idx),
                        "dmgown" => splice_holes.dmgown_idx = Some(p.idx),
                        "tp_vx_qos" => {
                            splice_holes.tp_vx_qos_idx = Some(p.idx);
                            splice_holes.tp_vx_qos_is_abss = is_abss;
                        }
                        "vx" => {
                            splice_holes.vx_idx = Some(p.idx);
                            splice_holes.vx_is_abss = is_abss;
                        }
                        "ww" => {
                            splice_holes.ww_idx = Some(p.idx);
                            splice_holes.ww_is_abss = is_abss;
                        }
                        "ed" => {
                            splice_holes.ed_idx = Some(p.idx);
                            splice_holes.ed_is_abss = is_abss;
                        }
                        "sf_e8" => {
                            splice_holes.sf_e8_idx = Some(p.idx);
                            splice_holes.sf_e8_is_abss = is_abss;
                        }
                        "sf_e13" => {
                            splice_holes.sf_e13_idx = Some(p.idx);
                            splice_holes.sf_e13_is_abss = is_abss;
                        }
                        "sf_e13_b" => {
                            splice_holes.sf_e13_b_idx = Some(p.idx);
                            splice_holes.sf_e13_b_is_abss = is_abss;
                        }
                        "sf_i13" => {
                            splice_holes.sf_i13_idx = Some(p.idx);
                            splice_holes.sf_i13_is_abss = is_abss;
                        }
                        "rm" => splice_holes.rm_idx = Some(p.idx),
                        other => {
                            if let Some(src) = other.strip_prefix("auto_bss:") {
                                if let Some(overlay) = splice_holes.sparse_overlays.iter_mut().find(|o| o.members.iter().any(|m| m == src)) {
                                    overlay.destinations.push((p.lo, p.hi, sec_name.clone()));
                                    continue;
                                }
                                if let Some(gaps) = shared_padding.get(src).filter(|g| !g.is_empty()) {
                                    let original = auto_bss_sources.get(src).unwrap();
                                    let mut requested = std::env::var("WPL_SHARED_BSS_PADDING").unwrap_or_default();
                                    for line in prepared_sources[original].rewritten.lines().map(str::trim) {
                                        if let Some(names) = line.strip_prefix("// @sparse_bss_padding ") {
                                            if !requested.is_empty() { requested.push(','); }
                                            requested.push_str(names);
                                        }
                                    }
                                    let names: Vec<String> = requested.split(',').map(str::trim).filter(|v| !v.is_empty()).map(str::to_string).collect();
                                    let member_ranges: Vec<_> = std::iter::once(src)
                                        .chain(sparse_sources.get(src).into_iter().flatten().map(String::as_str))
                                        .map(|member| {
                                            let (lo, hi) = auto_bss_ranges[member];
                                            (auto_bss_sources[member].clone(), lo, hi)
                                        }).collect();
                                    let padding = sparse_bss::padding_by_source(gaps, &member_ranges, &names)
                                        .unwrap_or_else(|error| fail(&error));
                                    if sparse_sources.contains_key(src) {
                                        let mut source_order: Vec<_> = padding.iter().map(|(source, _, _)| source.clone()).collect();
                                        for (source, _, _) in &member_ranges {
                                            if !source_order.contains(source) { source_order.push(source.clone()); }
                                        }
                                        splice_holes.sparse_bss_source_order.push(source_order);
                                    }
                                    for (source, gaps, names) in padding {
                                        let keep_idx = if source == *original { p.idx } else {
                                            let index = next_bss_keep_idx;
                                            next_bss_keep_idx += 1;
                                            index
                                        };
                                        splice_holes.sparse_bss_padding.entry(source).or_default()
                                            .push((p.idx, keep_idx, is_abss, gaps, names));
                                    }
                                }
                                let members = shared_sources.get(src).or_else(|| sparse_sources.get(src));
                                let sources = std::iter::once(src).chain(members.into_iter().flatten().map(String::as_str));
                                for (member, source) in sources.enumerate() {
                                    if source == "@tp_vx_qos" {
                                        splice_holes.tp_vx_qos_idx = Some(p.idx);
                                        splice_holes.tp_vx_qos_is_abss = is_abss;
                                    } else if shared_bss::gap(source).is_some() {
                                        splice_holes.shared_bss_gaps.insert(source.to_string(), (p.idx, is_abss));
                                    } else if let Some((pre_pad, idents, order_statics)) = auto_bss_idents_by_source.get(source) {
                                        let keep_idx = if member > 0 {
                                            let index = next_bss_keep_idx;
                                            next_bss_keep_idx += 1;
                                            index
                                        } else { p.idx };
                                        let original = auto_bss_sources.get(source).unwrap();
                                        let force_keep = shared_sources.contains_key(src)
                                            || escape_static_bss(&prepared_sources[original].rewritten, idents);
                                        if shared_sources.contains_key(src) && *pre_pad == 0 && idents.len() == 1
                                            && public_bss_symbols.get(original).is_some_and(|symbols| {
                                                symbols.iter().any(|(_, ident, _)| ident == &idents[0].0)
                                            })
                                            && shared_bss::prefix_idents(keep_idx, idents[0].1).is_some()
                                        {
                                            splice_holes.shared_bss_public_prefixes.insert(source.to_string(), keep_idx);
                                        }
                                        splice_holes.auto_bss_holes.entry(original.clone()).or_default()
                                            .push((p.idx, is_abss, *pre_pad, idents.clone(), keep_idx, *order_statics, force_keep));
                                    }
                                }
                            } else if let Some(src) = other.strip_prefix("auto_data:") {
                                if let Some((first_rva, pre_pad, idents)) = auto_data_idents_by_source.get(src) {
                                    splice_holes.auto_data_holes.insert(src.to_string(), (p.idx, *first_rva, *pre_pad, idents.clone()));
                                }
                            }
                        }
                    },
                }
            }
        }
        for (op, renames) in rename_ops {
            let mut bytes = fs::read(&op).unwrap();
            for (sec_num, sec_name) in renames {
                bytes = lift_rs::tools::shell::coff::rename_section_long(&bytes, sec_num, &sec_name);
            }
            fs::write(&op, bytes).unwrap();
        }
        eprintln!(
            "splice_data: {} unit_data objects ({} symbols), {} unit_seh objects",
            unit_data_objs.len(),
            placed_data_syms.len(),
            unit_seh_objs.len()
        );
    }
    let mut shared_unit_rdata: HashMap<String, (String, i64, i64)> = HashMap::new();
    let mut primary_shared_rdata: HashMap<String, i64> = HashMap::new();
    if replica && raw_unit_rdata.len() >= 2 {
        let mut sorted_rdata: Vec<(String, i64, i64)> = raw_unit_rdata.iter().map(|(s, &(rlo, rhi))| (s.clone(), rlo, rhi)).collect();
        sorted_rdata.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| (b.2 - b.1).cmp(&(a.2 - a.1))).then_with(|| a.0.cmp(&b.0)));
        let mut kept_rdata: Vec<(String, i64, i64)> = Vec::new();
        for (s, rlo, rhi) in sorted_rdata {
            if let Some((prim_s, prim_lo, _)) = kept_rdata.iter().find(|&&(_, plo, phi)| plo <= rlo && rhi <= phi) {
                shared_unit_rdata.insert(s.clone(), (prim_s.clone(), *prim_lo, rlo));
                primary_shared_rdata.insert(prim_s.clone(), *prim_lo);
                raw_unit_rdata.remove(&s);
                // The secondary's declarations now refer to the primary window.
                // Only the window retaining storage can define address views.
                owned_array_views.remove(&s);
            } else {
                kept_rdata.push((s, rlo, rhi));
            }
        }
    }
    let add_unrepresented_owner_reals = |map: &mut BTreeMap<i64, (u32, char)>, spans_map: &BTreeMap<i64, i64>, lo: i64, hi: i64| {
        if !splice_data {
            return;
        }
        let mut have: HashSet<(u64, bool)> = map
            .iter()
            .filter(|(&a, _)| lo <= a && a < hi && !raw_unit_rdata.values().any(|&(rlo, rhi)| rlo <= a && a < rhi))
            .filter_map(|(&a, &(_, k))| match k {
                'f' | 'a' if (k == 'f' || spans_map.get(&a) == Some(&4)) && a % 4 == 0 && a + 4 <= hi => {
                    Some((u32::from_be_bytes(pe[a as usize..a as usize + 4].try_into().unwrap()) as u64, false))
                }
                'd' if a % 8 == 0 && a + 8 <= hi => {
                    Some((u64::from_be_bytes(pe[a as usize..a as usize + 8].try_into().unwrap()), true))
                }
                _ => None,
            })
            .collect();
        let mut cands: Vec<(&str, i64)> = data_names
            .iter()
            .filter_map(|(n, &a)| n.strip_prefix("__real@").map(|hex| (hex, a)))
            .collect();
        cands.sort_by_key(|&(hex, a)| (a, hex));
        for (hex, a) in cands {
            let (sz, is_double, kind) = match hex.len() {
                8 => (4i64, false, 'f'),
                16 => (8i64, true, 'd'),
                _ => continue,
            };
            if a % sz != 0 || a < lo || a + sz > hi || !verify_real_at(pe, a, hex) {
                continue;
            }
            let Ok(bits) = u64::from_str_radix(hex, 16) else { continue };
            if if is_double { !f64::from_bits(bits).is_finite() } else { !f32::from_bits(bits as u32).is_finite() } {
                continue;
            }
            if spans_map.iter().any(|(&st, &l)| st < a + sz && a < st + l) {
                continue;
            }
            if raw_unit_rdata.values().any(|&(rlo, rhi)| rlo < a + sz && a < rhi) {
                continue;
            }
            if map.range((a - 7).max(lo)..a + sz).any(|(&ca, &(cn, ck))| matches!(ck, 'f' | 'd' | 's' | 'a') && ca < a + sz && a < ca + cn as i64) {
                continue;
            }
            if !have.contains(&(bits, is_double)) && map.get(&a).map_or(true, |&(_, k)| matches!(k, 'p' | 'w' | 'h' | 'b')) {
                map.insert(a, (sz as u32, kind));
                have.insert((bits, is_double));
            }
        }
    };
    let (pre_low, pre_high, pre_cuts, unit_rdata_sec): (i64, i64, Vec<i64>, HashMap<String, (i64, i64, usize)>) = if replica && !raw_unit_rdata.is_empty() {
        let r = image.sections.iter().find(|x| x.name == ".rdata").unwrap();
        let (r_start, r_end) = (r.va + rdata_skip(pe), r.va + r.rsize.min(r.vsize));
        let pre_placed: Vec<i64> = functions
            .iter()
            .filter(|(rv, f)| f.record && extents.contains_key(rv) && f.symbol.is_some() && !funclets.contains_key(rv))
            .map(|(&rv, _)| rv)
            .collect();
        let mut pre_constants: BTreeMap<i64, (u32, char)> = BTreeMap::new();
        for &rv in &pre_placed {
            scan_constants(pe, rv, extents[&rv], &mut pre_constants);
        }
        let mut pre_spans: BTreeMap<i64, i64> = BTreeMap::new();
        for (_, a, k, n) in &redirected {
            if pre_spans.contains_key(a) && !matches!(*k, 'a' | 'r' | 'R') {
                continue;
            }
            // (a unit constant read through its by-value accessor: a plain float or double datum)
            let k = if *k == 'v' { if *n == 8 { &'d' } else { &'f' } } else if matches!(*k, 'r' | 'R') { &'a' } else { k };
            pre_constants.insert(*a, (*n, *k));
            if *k == 'a' {
                pre_spans.insert(*a, *n as i64);
            }
        }
        pre_constants.retain(|&a, &mut (n, _)| r_start <= a && a + n as i64 <= r_end);
        let mut pre_strings = string_addresses.clone();
        pre_strings.sort();
        pre_strings.dedup();
        pre_strings.retain(|&(a, n)| r_start <= a && a + n <= r_end);
        for &(a, len) in &pre_strings {
            if pre_constants.get(&a).map_or(true, |&(_, k)| k == 'p') && !pre_spans.iter().any(|(&st, &l)| st <= a && a < st + l) {
                pre_constants.insert(a, (len as u32, 's'));
                pre_spans.insert(a, len);
            }
        }
        add_unrepresented_owner_reals(&mut pre_constants, &pre_spans, r_start, r_end);
        if !pre_constants.is_empty() || !pre_strings.is_empty() {
            let r_reserve: i64 = std::env::var("WPL_RDATA_EXTRA").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
            let first = pre_constants.keys().next().copied().into_iter().chain(pre_strings.first().map(|(a, _)| *a)).min().unwrap();
            let low = (first & !0xFFF).max(r_start);
            let low = if r_reserve > 0 { low.max((r_start + r_reserve + 0xFFF) & !0xFFF) } else { low };
            let low = std::env::var("WPL_LOW").ok().and_then(|v| i64::from_str_radix(v.trim_start_matches("0x"), 16).ok()).map_or(low, |l| l.min(low).max(r_start));
            let (low, high) = if std::env::var("WPL_IMPORTS").is_ok() {
                let (dbg, dbg_size, cv, _) = debug_records(pe);
                (low.max((dbg + dbg_size + 0xFFF) & !0xFFF), cv)
            } else {
                (low, r_end)
            };
            let pe_e = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
            let tls_rva = u32::from_le_bytes(pe[pe_e + 192..pe_e + 196].try_into().unwrap()) as i64;
            if tls_rva > 0 && low <= tls_rva && tls_rva + 24 <= high {
                pre_spans.insert(tls_rva, 24);
            }
            let mut pre_intervals: Vec<(i64, i64)> = Vec::new();
            for &rv in &pre_placed {
                scan_groups(pe, rv, extents[&rv], &mut pre_intervals);
            }
            pre_intervals.extend(pre_constants.iter().filter(|(_, &(n, _))| n > 0).map(|(&a, &(n, _))| (a, a + n as i64)));
            pre_intervals.extend(pre_spans.iter().map(|(&a, &n)| (a, a + n)));
            pre_intervals.extend(raw_unit_rdata.values().copied().filter(|&(lo, hi)| low <= lo && hi <= high).map(|(lo, hi)| (lo & !15, (hi + 15) & !15)));
            // (a literal's own cuts stay out of the datums and the addi-formed bases only)
            let mut pre_literal_blocks: Vec<(i64, i64)> = Vec::new();
            for &rv in &pre_placed {
                scan_addi_groups(pe, rv, extents[&rv], &mut pre_literal_blocks);
            }
            pre_literal_blocks.extend(pre_constants.iter().filter(|(_, &(n, _))| n > 0).map(|(&a, &(n, _))| (a, a + n as i64)));
            pre_literal_blocks.extend(pre_spans.iter().map(|(&a, &n)| (a, a + n)));
            pre_literal_blocks.extend(raw_unit_rdata.values().copied().filter(|&(lo, hi)| low <= lo && hi <= high).map(|(lo, hi)| (lo & !15, (hi + 15) & !15)));
            let limit = std::env::var("WPL_SECTION").ok().and_then(|v| i64::from_str_radix(v.trim_start_matches("0x"), 16).ok()).unwrap_or(0x7000);
            let blocked = |c: i64| pre_intervals.iter().any(|&(a, b)| a < c && c < b);
            let mut cuts: Vec<i64> = Vec::new();
            let mut start = low;
            while start + limit < high {
                let mut c = (start + limit) & !0x3F;
                while c > start && blocked(c) {
                    c -= 0x40;
                }
                if c <= start {
                    c = ((start + limit) & !0x3F) + 0x40;
                    while c < high && blocked(c) {
                        c += 0x40;
                    }
                }
                if c >= high {
                    break;
                }
                cuts.push(c);
                start = c;
            }
            cuts.extend(literal_cuts(&pre_constants, &pre_literal_blocks, low, high, |a| raw_unit_rdata.values().any(|&(lo, hi)| lo <= a && a < hi)));
            cuts.sort();
            cuts.dedup();
            if let Ok(v) = std::env::var("WPL_CUTS") {
                cuts = v.split(',').filter_map(|c| i64::from_str_radix(c.trim().trim_start_matches("0x"), 16).ok()).collect();
            }
            let mut sec_map = HashMap::new();
            for (s, &(rlo, rhi)) in &raw_unit_rdata {
                if low <= rlo && rhi <= high {
                    let sec = cuts.iter().filter(|&&c| c <= rlo).count();
                    sec_map.insert(s.clone(), (rlo, rhi, sec));
                }
            }
            (low, high, cuts, sec_map)
        } else {
            (0, 0, Vec::new(), HashMap::new())
        }
    } else {
        (0, 0, Vec::new(), HashMap::new())
    };
    let mut owned_data: Vec<(i64, String, Option<i64>)> = Vec::new();
    for (rva, s, text) in &texts {
        // data-only translation units (`from the records data`) own no functions; their data is compiled in unit_raw -> unit_data
        if data_only_sources.contains(s) {
            continue;
        }
        // a funclet comes from its parent's source; its record may carry a copy of that source (0x205dac)
        if funclets.contains_key(rva) {
            continue;
        }
        // records sharing a source (0x58a470 and 0x58a4cc) compile it once
        if let Some(copy) = copied.get(s) {
            copy_of.insert(*rva, copy.clone());
            continue;
        }
        let mut name = Path::new(s).file_name().unwrap().to_string_lossy().to_string();
        if !taken.insert(name.clone()) {
            name = format!("{rva:x}_{name}");
            taken.insert(name.clone());
        }
        // a function another source of the program owns, which this source defines for itself too (a helper or
        // member it carries): the copy's definition goes, so its calls reach the owner and the program has one
        // definition (the union: 0x445108 carries 0x444f58's filter_local_users, 0x5398e0 carries 0xc3ec0)
        let mut text: String = (**text).clone();
        let mut dropped: Vec<String> = Vec::new();
        let candidates: Vec<(i64, String)> = if strict {
            Vec::new()
        } else {
            let words: HashSet<&str> = word_re.find_iter(text.as_str()).map(|m| m.as_str()).collect();
            words
                .iter()
                .filter_map(|w| owned_names.get(*w))
                .flatten()
                // (a name of this source's own function only when another record claims it too and has the lower address,
                // which keeps it: 0x45db10 and 0x466650 both claim c_texture_camera_view::render_setup)
                .filter(|(g, src, n)| {
                    let own = functions[rva].symbol.as_deref() == Some(n.as_str()) || address_names.get(rva) == Some(n);
                    g != rva && src != s && (dedup.contains(n) || src == RETAIL) && (!own || g < rva) && !strict
                })
                .map(|(g, _, n)| (*g, n.clone()))
                .collect()
        };
        let mut carried: HashSet<i64> = HashSet::new();
        for (g, n) in candidates {
            if let Some(t) = drop_definition(&text, &n) {
                text = t;
                dropped.push(n);
                carried.insert(g);
            } else if let Some((ident, Some(_))) = spelled(&n) {
                // a member defined inside its class here (an inline copy, 0x444f58's filter_local_users) collides with
                // the owner's out-of-line one as a COMDAT under LTCG (LNK1179): renamed in this source, which only
                // inlines it
                let inside = regex::Regex::new(&format!(r"\b{}\s*\([^;{{}}]*\)\s*(?:const\s*)?\{{", regex::escape(&ident))).unwrap();
                let depth = depths(text.as_bytes());
                let code = in_code(text.as_bytes());
                // a declarator: a type before the name on its line, no call, assignment or control statement
                let declarator = |at: usize| {
                    let line = &text[text[..at].rfind('\n').map_or(0, |p| p + 1)..at];
                    let t = line.trim();
                    !t.is_empty() && !t.contains(['(', '=', ';']) && !["if", "while", "for", "return", "switch", "else"].iter().any(|k| t.starts_with(k))
                };
                if !ident.starts_with('~') && inside.find_iter(&text).any(|m| depth[m.start()] > 0 && code[m.start()] && declarator(m.start())) {
                    let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(&ident))).unwrap();
                    text = word.replace_all(&text, format!("{ident}_wpli").as_str()).into_owned();
                    dropped.push(format!("{n} (inline copy renamed)"));
                } else if spelled(&n).is_some_and(|(i, c)| c.as_deref() == Some(i.as_str())) {
                    // a constructor defined inside its class (it cannot be renamed): its body goes, the owner's
                    // constructor is called instead (0x4acae8 and c_load_screen_message)
                    let head = regex::Regex::new(&format!(r"\b{}\s*\(", regex::escape(&ident))).unwrap();
                    let bytes = text.as_bytes().to_vec();
                    let found = head.find_iter(&text).find_map(|m| {
                        let line = &text[text[..m.start()].rfind('\n').map_or(0, |p| p + 1)..m.start()];
                        let qualifiers = line.split_whitespace().all(|w| ["inline", "__forceinline", "explicit"].contains(&w));
                        if depth[m.start()] == 0 || !code[m.start()] || !qualifiers {
                            return None;
                        }
                        let (mut i, mut parens) = (m.end(), 1);
                        while i < bytes.len() && parens > 0 {
                            parens += match bytes[i] { b'(' => 1, b')' => -1, _ => 0 };
                            i += 1;
                        }
                        let close = i;
                        while i < bytes.len() && bytes[i] != b'{' && bytes[i] != b';' {
                            i += 1;
                        }
                        if i >= bytes.len() || bytes[i] != b'{' {
                            return None;
                        }
                        let inner = depth[i];
                        let mut end = i + 1;
                        while end < bytes.len() && depth[end + 1] > inner {
                            end += 1;
                        }
                        Some((close, (end + 2).min(bytes.len())))
                    });
                    if let Some((close, end)) = found {
                        text = format!("{};{}", &text[..close], &text[end..]);
                        dropped.push(format!("{n} (inline constructor body dropped)"));
                    }
                }
            }
        }
        // a name defined twice that no program function owns (a constructor no record has, c_load_screen_message):
        // the first source defining it keeps its definition, the rest drop theirs
        for n in dedup.iter().filter(|_| !strict).filter(|n| spelled(n).is_some_and(|(i, _)| !owned_names.get(&i).is_some_and(|v| v.iter().any(|(_, _, x)| x == *n)))) {
            let Some((ident, _)) = spelled(n) else { continue };
            if !text.contains(ident.trim_start_matches('~')) {
                continue;
            }
            if let Some(t) = drop_definition(&text, n) {
                if kept.contains(n) {
                    text = t;
                    dropped.push(format!("{n} (another source keeps it)"));
                } else {
                    kept.insert(n.clone());
                }
            }
        }
        if !dropped.is_empty() {
            scaffold.entry(s.clone()).or_default().insert("dedup");
            eprintln!("{s}: definitions left to their owners: {dropped:?}");
        }
        // a global this source binds a reference to (`T * const &globals = DAT_827cff08;`, a matching device that takes
        // its address): this source's own name for it, resolved to the same address, so the address it takes does not
        // make every other user of the global treat it as escaped (0x4ddae0 changed 0x12a188's registers)
        if !strict {
            static BOUND: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| regex::Regex::new(r"&\s*\w+\s*=\s*(DAT_[0-9a-f]{8})\b").unwrap());
            let bound: HashSet<String> = BOUND.captures_iter(&text).map(|m| m[1].to_string()).collect();
            for d in bound {
                scaffold.entry(s.clone()).or_default().insert("bound-global");
                let word = regex::Regex::new(&format!(r"\b{d}\b")).unwrap();
                text = word.replace_all(&text, format!("{d}_wplr{rva:x}").as_str()).into_owned();
            }
        }
        // (WPL_TYPED_GLOBALS=1, experiment: a writable global declared under several types across sources (DAT_828c447c:
        // char[], s_time_override, s_network_time_globals, time_globals... 20 of them) is treated conservatively by LTCG
        // for every function, and 0x941f0 lost its hoist of network_time's `locked`. Each source's declaration gets the
        // name of its type's group, resolved to the same address: sources agreeing on a type share it)
        if std::env::var("WPL_TYPED_GLOBALS").is_ok() && !strict {
            static DECL: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
                regex::Regex::new(r#"\bextern\s+(?:"C"\s*)?(?:\{\s*extern\s+)?((?:const\s+|volatile\s+|struct\s+|unsigned\s+|signed\s+)*\w+(?:\s*\*)*)\s+(DAT_8[0-9a-f]{7})\s*(\[[^\]]*\])?\s*;"#).unwrap()
            });
            let mut groups: HashMap<String, String> = HashMap::new();
            for m in DECL.captures_iter(&text) {
                let d = m[2].to_string();
                if !i64::from_str_radix(&d[4..], 16).is_ok_and(|a| a >= 0x8272_0000) {
                    continue;
                }
                let ty = format!("{}{}", m[1].replace("struct ", "").split_whitespace().collect::<Vec<_>>().join(" "), if m.get(3).is_some() { "[]" } else { "" });
                // (FNV-1a of the type: hex, as the resolver strips _wplr<hex>)
                let mut h: u32 = 0x811c9dc5;
                for b in ty.bytes() {
                    h = (h ^ b as u32).wrapping_mul(0x0100_0193);
                }
                groups.entry(d).or_insert(format!("{h:08x}"));
            }
            for (d, h) in groups {
                scaffold.entry(s.clone()).or_default().insert("typed-global");
                let word = regex::Regex::new(&format!(r"\b{d}\b")).unwrap();
                text = word.replace_all(&text, format!("{d}_wplr{h}").as_str()).into_owned();
            }
        }
        // a file-scope inline function (not a member) is private to its source, as when the source was verified alone:
        // LTCG keeps one body of an external inline function for the whole program, and 127 sources define their own
        // object_get_and_verify_type over their own types (WPL_SHARED_INLINE=1: as written)
        if std::env::var("WPL_SHARED_INLINE").is_err() && !strict {
            static INLINE: std::sync::LazyLock<regex::Regex> =
                std::sync::LazyLock::new(|| regex::Regex::new(r"(?m)^([ \t]*)((?:__forceinline|__inline|inline)\b[^;{}=]*?\b[A-Za-z_]\w*\s*\([^;{}]*\)\s*(?:const\s*)?\{)").unwrap());
            let depth = depths(text.as_bytes());
            let code = in_code(text.as_bytes());
            let mut out = String::new();
            let mut last = 0;
            for m in INLINE.captures_iter(&text) {
                let whole = m.get(0).unwrap();
                let decl = &m[2];
                if depth[whole.start()] != 0 || !code[m.get(2).unwrap().start()] || decl.contains("::") || decl.contains("static") {
                    continue;
                }
                out.push_str(&text[last..m.get(2).unwrap().start()]);
                out.push_str("static ");
                scaffold.entry(s.clone()).or_default().insert("static-inline");
                last = m.get(2).unwrap().start();
            }
            out.push_str(&text[last..]);
            text = out;
        }
        // a class other sources define differently (WPL_PRIVATE): this source's own, under a name of its own
        if !strict && !private.is_empty() {
            let defined_here: HashSet<String> = inline_classes(&text).into_iter().map(|(n, _)| n).collect();
            for name in defined_here.iter().filter(|n| private.contains(&(*rva, n.to_string()))) {
                scaffold.entry(s.clone()).or_default().insert("private-class");
                let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(name))).unwrap();
                text = word.replace_all(&text, format!("{name}_wpl{rva:x}").as_str()).into_owned();
            }
        }
        let text = &text;
        // (WPL_PTR_CASTS=1, experiment: a lifter's `*(T *)((int)DAT_x + k)` dereference as `*(T *)((char *)DAT_x + k)`:
        // the same address with no integer conversion, which made the datum escape for every function of the program
        // and cost retail's hoists of it, 0x941f0 under 0x3da878)
        let text = if std::env::var("WPL_PTR_CASTS").is_ok() && !strict {
            use std::sync::LazyLock;
            static CAST: LazyLock<regex::Regex> = LazyLock::new(|| regex::Regex::new(r"\*\s*\(([^()]*\*)\s*\)\s*\(\s*\(\s*int\s*\)\s*(DAT_8[0-9a-f]{7})\b").unwrap());
            CAST.replace_all(text, "*($1)((char *)$2").into_owned()
        } else {
            text.clone()
        };
        let text = &text;
        // (strict: only where retail's callers called the function, see keep above)
        let marked = if strict {
            strict_marked[s].clone()
        } else {
            source::noinline_w1(text, &keep, &identifiers, &w1_exempt).unwrap_or_else(|e| fail(&format!("{s}: {e:?}")))
        };
        let exports = source::exported(std::slice::from_ref(text));
        // (not in a real link, WPL_IMPORTS: an export table makes imagexex refuse the image, and retail exports nothing)
        let written = if exports.is_empty() || std::env::var("WPL_IMPORTS").is_ok() { marked } else { source::export(&marked, &exports).unwrap_or_else(|e| fail(&format!("{s}: {e:?}"))) };
        // a stand-in is not retail's code: its functions go outside retail's .text (merged into .wplx)
        let written = if functions[rva].record { written } else { format!("#pragma code_seg(\".wplt\")\n{written}\n#pragma code_seg()\n") };
        // the sources' own read-only data (strings, tables, literals no replica datum takes) after the replica
        // the sources' own data (strings, tables, literals no replica datum takes, writable and zeroed globals) has no
        // retail address: at the end of the image (merged into .XBLD, retail's last section), where it moves nothing
        // (in .rdata it outgrew retail's .rdata in the whole program by 300 KB and moved every later section)
        // (WPL_SLICE_SOURCES: sources of a slice, docs/PLAN-clean-decomp.md step 3: their data stays in the ordinary
        // sections, where the linker lays it into the hole WPL_SLICE_DATA leaves in retail's data)
        let in_slice = std::env::var("WPL_SLICE_SOURCES").unwrap_or_default().split(',').filter(|p| !p.is_empty()).any(|p| fs::canonicalize(p).ok() == fs::canonicalize(root.join(s.as_str())).ok());
        let written = if in_slice {
            written
        } else {
            let mut written = written.replace("#pragma const_seg()", "#pragma const_seg(\".wpld\")").replace("#pragma data_seg()", "#pragma data_seg(\".wplw\")").replace("#pragma bss_seg()", "#pragma bss_seg(\".wplb\")");
            if let Some(&(rlo, _, sec)) = unit_rdata_sec.get(s) {
                let begin_pragma = format!("#pragma const_seg(\".rdata$a{sec:05}\")");
                written = RDATA_BEGIN.replace(&written, regex::NoExpand(&begin_pragma)).into_owned();
                written = RDATA_END.replace(&written, regex::NoExpand("#pragma const_seg(\".wpld\")")).into_owned();
                if let (Some(begin), Some(end)) = (RDATA_BEGIN.find(text), RDATA_END.find(text)) {
                    if let Some(owners) = unit_rdata_owner_idents.get(s) {
                        if let Some(keep) = unit_rdata_keep_source(&text[begin.end()..end.start()], rlo, s.ends_with(".c"), owners) {
                            written.push_str(&keep);
                        }
                    }
                }
                if primary_shared_rdata.contains_key(s) {
                    static RDATA_DECL_PRIM: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
                        regex::Regex::new(r"(?m)^[ \t]*(?:static[ \t]+)?const[ \t]+([A-Za-z_]\w*(?:[ \t]+:?[A-Za-z_]\w*)*)[ \t]+([A-Za-z_]\w*)[ \t]*(\[[^\]]*\])?[ \t]*=").unwrap()
                    });
                    if let (Some(bm), Some(em)) = (RDATA_BEGIN.find(text), RDATA_END.find(text)) {
                        if let Some(dm) = RDATA_DECL_PRIM.captures(&text[bm.end()..em.start()]) {
                            let ident_a = &dm[2];
                            written.push_str(&format!(
                                "\n#pragma code_seg(\".wplt\")\nextern \"C\" const void *__wpl_urd_{:08x}() {{ return (const void *)&{ident_a}; }}\n#pragma code_seg()\n",
                                rlo + BASE
                            ));
                        }
                    }
                }
            } else if let Some(&(_, rlo_a, rlo_b)) = shared_unit_rdata.get(s) {
                static RDATA_DECL_SEC: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
                    regex::Regex::new(r"(?m)^[ \t]*(?:static[ \t]+)?const[ \t]+([A-Za-z_]\w*(?:[ \t]+:?[A-Za-z_]\w*)*)[ \t]+([A-Za-z_]\w*)[ \t]*(\[[^\]]*\])?[ \t]*=").unwrap()
                });
                if let (Some(bm), Some(em)) = (RDATA_BEGIN.find(&written), RDATA_END.find(&written)) {
                    let block_body = &written[bm.end()..em.start()];
                    let acc = format!("__wpl_urd_{:08x}", rlo_a + BASE);
                    let mut repl = format!("extern \"C\" const void *{acc}();\n");
                    let off = rlo_b - rlo_a;
                    for dm in RDATA_DECL_SEC.captures_iter(block_body) {
                        let ty = dm[1].trim();
                        let ident_b = &dm[2];
                        let is_arr = dm.get(3).is_some();
                        let ptr_expr = if off == 0 {
                            format!("{acc}()")
                        } else {
                            format!("((const char *){acc}() + {off})")
                        };
                        let ref_expr = if is_arr {
                            format!("((const {ty} *){ptr_expr})")
                        } else {
                            format!("(*(const {ty} *){ptr_expr})")
                        };
                        repl.push_str(&format!("#define {ident_b} {ref_expr}\n"));
                    }
                    written = format!("{}{}{}", &written[..bm.start()], repl, &written[em.end()..]);
                }
            }
            format!("#pragma const_seg(\".wpld\")\n#pragma data_seg(\".wplw\")\n#pragma bss_seg(\".wplb\")\n{written}")
        };
        // a record in another of retail's code sections than .text (Bink's, BINK) is compiled into it: in .text the
        // whole program's Bink records came after .text's end and moved BINK and .data (by 64 KB)
        let other_code = image.sections.iter().find(|x| x.flags & 0x20 != 0 && x.name != ".text" && x.va <= *rva && *rva < x.va + x.vsize).map(|x| x.name.clone());
        let written = match other_code.filter(|_| functions[rva].record) {
            Some(section) => format!("#pragma code_seg(\"{section}\")\n{written}\n#pragma code_seg()\n"),
            None => written,
        };
        let own = format!("FUN_{:08x}", rva + BASE);
        let own_symbol = functions[rva].symbol.clone().unwrap_or_else(|| own.clone());
        let mut aliased: Vec<(String, char)> = Vec::new();
        for m in directive_re.captures_iter(text) {
            // (opaque-regs: the body known in a component, so its memory effects: noalias too, 0x993f0)
            let suffix = if &m[1] == "opaque" { 'o' } else { 'b' };
            for n in m[2].split_whitespace().filter(|n| ident.is_match(n)) {
                // (a name the source reaches only as a member, `this->combine_speaker_output(...)`: no alias can stand in
                // for it, and the renamed member call did not compile, 0x289a10; its callee's own mode decides, e.g. a
                // native.tsv "callee" row)
                let member = regex::Regex::new(&format!(r"(?:\.|->|::)\s*{}\s*\(", regex::escape(n))).unwrap();
                // (or declares as a member, inside a class body: natural code calls it unqualified, implicit this)
                let declared = regex::Regex::new(&format!(r"(?m)^[ \t]*(?:virtual\s+|static\s+|inline\s+|__declspec\([^)]*\)\s*)*[\w:<>\*&\s]+?\b{}\s*\([^;{{}}]*\)\s*(?:const\s*)?;", regex::escape(n))).unwrap();
                let depth = depths(text.as_bytes());
                let bytes = text.as_bytes();
                let in_class = |at: usize| -> bool {
                    let d = depth[at];
                    let Some(open) = (0..at).rev().find(|&p| bytes[p] == b'{' && depth[p] == d - 1) else { return false };
                    let mut from = open.saturating_sub(160);
                    while !text.is_char_boundary(from) {
                        from -= 1;
                    }
                    let head = &text[from..open];
                    regex::Regex::new(r"\b(?:class|struct|union)\b[^;{}]*$").unwrap().is_match(head)
                };
                let member_decl = declared.find_iter(text).any(|m| depth[m.start()] > 0 && in_class(m.start()));
                if n != own && n != own_symbol && !aliased.iter().any(|(a, _)| a == n) && !member.is_match(text) && !member_decl {
                    aliased.push((n.to_string(), suffix));
                }
            }
        }
        // the program's functions outside an LTCG record's component: LTCG knew nothing of them when the record was
        // verified (ltcg's stub object, native, defined them), so they are reached through the unknown alias too.
        // A plain-compile record was verified with no knowledge at all, yet retail's copy is sometimes /GL (0xbbcf0
        // knows 0x9b308) and sometimes not (0x482a48 keeps r30 across 0x482ad8, a leaf): all its callees unknown
        // only when listed in WPL_UNKNOWN_CALLEES (the retry below)
        let plain_unknown = records.get(rva).is_some_and(|v| v["comparison"] == "anchored_relocation") && unknown_callees.contains(rva);
        let ltcg_record = records.get(rva).is_some_and(|v| v["comparison"] == "ltcg_component");
        // (a plain record too, with WPL_PLAIN_SCOPE: what it shares a verified component with, as an LTCG member
        // knew there, 0xbbcf0 with 0x9b308; in the whole program it otherwise knew callees no closure gave it, and
        // 0x9c4f0 then changed 0x9c390)
        // (opt-in, WPL_PLAIN_SCOPE=1: neutral per record, 229 identical functions fewer in the whole program, union 24)
        let plain_record = records.get(rva).is_some_and(|v| v["comparison"] == "anchored_relocation") && std::env::var("WPL_PLAIN_SCOPE").is_ok();
        if functions[rva].record && (ltcg_record || plain_unknown || plain_record) && !strict {
            // its own component, and every verified component it was compiled in: there it knew its co-members, and
            // the record that component verified relies on that (0xdd5b0's component compiles 0x3557a8 knowing
            // 0xd76b8, which 0x3557a8's own component lacks)
            let mut component: HashSet<String> = match records.get(rva).and_then(|v| v["component"].as_array()) {
                Some(c) => c.iter().filter_map(|m| m["source"].as_str().map(String::from)).collect(),
                None => [s.clone()].into_iter().collect(),
            };
            if ltcg_record || (plain_record && !plain_unknown) {
                component.extend(co_members.get(s.as_str()).into_iter().flatten().cloned());
            }
            for (g, gf) in &functions {
                // (a function this source carried a copy of was known to it in its component: 0x5398e0 and 0xc3ec0)
                if g == rva || gf.source == *s || component.contains(&gf.source) || carried.contains(g) {
                    continue;
                }
                let mut names = vec![format!("FUN_{:08x}", g + BASE)];
                names.extend(gf.symbol.clone());
                names.extend(address_names.get(g).cloned());
                for n in names {
                    if !ident.is_match(&n) || aliased.iter().any(|(a, _)| *a == n) || !text.contains(n.as_str()) {
                        continue;
                    }
                    // not a function this source defines itself
                    let defines = regex::Regex::new(&format!(r"\b{}\s*\([^;{{}}()]*\)\s*(?:const\s*)?\{{", regex::escape(&n))).unwrap();
                    // and one it declares itself (a name a system header declares, strncpy, has no alias declaration)
                    let declares = regex::Regex::new(&format!(r"(?m)(?:^|[;{{])([^=(\n;{{}}]*[A-Za-z_\*&][\s\*&]*)\b{}\s*\([^;{{}}]*\)\s*;", regex::escape(&n))).unwrap();
                    let declares = declares.captures_iter(text).any(|m| !m[1].contains("return") && !m[1].trim().is_empty());
                    if !defines.is_match(text) && declares {
                        aliased.push((n, 'o'));
                        scaffold.entry(s.clone()).or_default().insert("scope-alias");
                    }
                }
            }
        }
        if aliased.iter().any(|(_, k)| *k == 'b') || directive_re.is_match(text) && !aliased.is_empty() {
            scaffold.entry(s.clone()).or_default().insert("directive-alias");
        }
        if strict {
            aliased.clear();
        }
        aliased_count += aliased.len();
        let written = if aliased.is_empty() {
            written
        } else {
            let renames: Vec<(regex::Regex, String, Option<regex::Regex>)> = aliased
                .iter()
                .map(|(n, s)| {
                    let alias = format!("{n}_wpl{s}");
                    // a declaration (not a call, an assignment or a return) of the burn-regs alias
                    let declaration = (*s == 'b').then(|| {
                        regex::Regex::new(&format!(r"^(\s*)((?:extern\s+(?:\x22C\x22\s+)?)?[A-Za-z_][\w\s\*&:<>,]*?\b{}\s*\([^;{{}}=]*\)\s*;)", regex::escape(&alias))).unwrap()
                    });
                    (regex::Regex::new(&format!(r"\b{}\b", regex::escape(n))).unwrap(), alias, declaration)
                })
                .collect();
            let mut lines: Vec<String> = Vec::new();
            for line in written.lines() {
                let t = line.trim_start();
                if t.starts_with("//") || t.starts_with("#pragma") {
                    lines.push(line.to_string());
                    continue;
                }
                let mut l = line.to_string();
                for (re, alias, declaration) in &renames {
                    l = re.replace_all(&l, alias.as_str()).into_owned();
                    if let Some(d) = declaration.as_ref().filter(|_| !l.contains("return")) {
                        l = d.replace(&l, "${1}__declspec(noalias) ${2}").into_owned();
                    }
                }
                lines.push(l);
            }
            lines.join("\n") + "\n"
        };
        // the functions an earlier link left past retail's .text end from this source: after the image (WPL_TAIL)
        let written = match tail.get(Path::new(&name).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default().as_str()) {
            Some(names) => {
                let (t, k) = wrap_named_definitions(&written, names);
                tail_wrapped += k;
                t
            }
            None => written,
        };
        // the datums the source owns (// @data): references to retail's address, its own bytes compared after the link
        // (strict: none, a unit's definitions stay its own; its data is retail's until the final link, see the plan)
        let (written, data) = if strict { (written, Vec::new()) } else { split_data_definitions(&written) };
        owned_data.extend(data.into_iter().map(|(va, n, size)| (va - BASE, n, size)));
        let mut written = written;
        if splice_data {
            if let Some(seh_syms) = unit_seh_drop_by_source.get(s) {
                for sym in seh_syms {
                    written = drop_definition(&written, sym)
                        .unwrap_or_else(|| fail(&format!("{s}: failed to drop SEH definition {sym}")));
                }
            }
        }
        let written = if let Some(views) = owned_array_views.get(s) {
            let mut written = written;
            written.push_str("\n#pragma code_seg(\".wplt\")\n");
            for (address, ident) in views {
                written.push_str(&format!("extern \"C\" const void *wpl_at_{:08x}() {{ return (const void *)&{ident}; }}\n", address + BASE));
            }
            written.push_str("#pragma code_seg()\n");
            written
        } else { written };
        // (strict: the table's call sites through their generated aliases)
        let written = match opaque_calls.as_mut() {
            Some(plan) => plan.apply(s, &written).unwrap_or_else(|e| fail(&e)),
            None => written,
        };
        let copy = work.join("srcs").join(&name);
        fs::write(&copy, written).unwrap();
        copies.push(copy.clone());
        // (and a plain record the retry lists: compiled native, as its record was verified; 0xa8730 under 0x502d80)
        let plain_retry = unknown_callees.contains(rva) && std::env::var("WPL_RETRY_MODE").as_deref() == Ok("native") && records.get(rva).is_some_and(|v| v["comparison"] == "anchored_relocation");
        if !strict && (native_callees.contains(&own) || native_callees.contains(&own_symbol) || plain_retry) {
            scaffold.entry(s.clone()).or_default().insert("native-callee");
            directive_native.insert(copy.clone());
        }
        copied.insert(s.clone(), copy.clone());
        copy_of.insert(*rva, copy);
    }
    if let Some(plan) = &opaque_calls {
        plan.check_applied().unwrap_or_else(|e| fail(&e));
    }
    // a function matched by a plain compile (an anchored_relocation record) is native code: compiled without /GL,
    // as it evidently was in retail (its code shows no knowledge of its callees), and opaque to its callers
    // (only with WPL_NATIVE_PLAIN=1: retail evidently knew some of them, e.g. 0x80668 relies on 0x807a0)
    // a plain-compile record is native, as it was verified, unless some LTCG record's verified component compiled it
    // /GL as a callee (and none of that component's members marks it opaque): that caller relied on knowing it
    // (0x80668 on 0x807a0). /GL plain records also hit a linker internal error together (LNK1000: 0x6113a8 with
    // 0x611a10 and 0x1037f8). WPL_PLAIN_GL=1: every plain record /GL (as before); WPL_NATIVE_PLAIN=1: every one native
    let known_gl: HashSet<String> = {
        let mut known = HashSet::new();
        for v in records.values().filter(|v| v["comparison"] == "ltcg_component") {
            let members: Vec<&str> = v["component"].as_array().into_iter().flatten().filter_map(|m| m["source"].as_str()).collect();
            let own = v["source"].as_str().unwrap_or_default();
            for m in members.iter().filter(|m| **m != own) {
                known.insert(m.to_string());
            }
        }
        // (a draft in place of a record's source: /GL, as the gate records every row, an LTCG record (ltcg --record);
        // native, its callers' knowledge was lost and 16 bitstream callers came out resized, 0x1b84f8. Not a record of
        // metadata/matching/native.tsv: those stay native)
        // (WPL_NATIVE_TSV=FILE in place of metadata/matching/native.tsv: to measure a row before committing it)
        let settled: HashSet<i64> = fs::read_to_string(std::env::var("WPL_NATIVE_TSV").map(PathBuf::from).unwrap_or_else(|_| root.join("metadata/matching/native.tsv")))
            .unwrap_or_default()
            .lines()
            .filter_map(|l| i64::from_str_radix(l.split('\t').next()?.trim().trim_start_matches("0x"), 16).ok())
            .collect();
        for (draft, r) in &replaced {
            if !settled.contains(r) {
                known.insert(draft.clone());
            }
        }
        known
    };
    let native: HashSet<PathBuf> = if std::env::var("WPL_PLAIN_GL").is_ok() {
        HashSet::new()
    } else {
        let all_native = std::env::var("WPL_NATIVE_PLAIN").is_ok();
        // retail's prebuilt libraries (Havok, Rockall, Bink, the XDK's: metadata/matching/prebuilt.tsv) were linked
        // native, their bodies unknown to LTCG: such a plain record is native even when an LTCG component compiled
        // it /GL (retail keeps values in non-volatile registers across GetTickCount, 0x445560)
        // (opt-in, WPL_PREBUILT_NATIVE=1: some XDK libraries have LTCG builds, d3d9ltcg.lib; the whole program lost 15)
        let prebuilt_native = std::env::var("WPL_PREBUILT_NATIVE").is_ok();
        let prebuilt: HashSet<i64> = fs::read_to_string(root.join("metadata/matching/prebuilt.tsv"))
            .unwrap_or_default()
            .lines()
            .skip(1)
            .filter_map(|l| i64::from_str_radix(l.split('\t').next()?.trim_start_matches("0x"), 16).ok())
            .collect();
        // (WPL_NATIVE_ONLY=FILE: only the plain records of these rvas native, the rest /GL: retail compiled the game
        // /GL and linked Havok, Rockall, Bink and the XDK prebuilt; experiment)
        let native_only: Option<HashSet<i64>> = std::env::var("WPL_NATIVE_ONLY").ok().map(|p| {
            fs::read_to_string(p).unwrap_or_default().lines().filter_map(|l| i64::from_str_radix(l.split('\t').next().unwrap_or("").trim().trim_start_matches("0x"), 16).ok()).collect()
        });
        // metadata/matching/native.tsv: every rva (a draft of one compiles native whatever its record's kind, 0x289c58
        // an LTCG record redrafted plain), and the rows whose note starts "callee" (a callee retail's callers did not know,
        // 0x289c58 under 0x289a10): native even when an LTCG component compiled the source /GL (every non-prebuilt row so:
        // the whole program lost 4 of 16643, 2026-10-12)
        let listed: Vec<(i64, String)> = fs::read_to_string(std::env::var("WPL_NATIVE_TSV").map(PathBuf::from).unwrap_or_else(|_| root.join("metadata/matching/native.tsv")))
            .unwrap_or_default()
            .lines()
            .skip(1)
            .filter_map(|l| {
                let (r, why) = l.split_once('\t').unwrap_or((l, ""));
                Some((i64::from_str_radix(r.trim().trim_start_matches("0x"), 16).ok()?, why.to_string()))
            })
            .collect();
        let native_listed: HashSet<i64> = listed.iter().map(|(r, _)| *r).collect();
        let settled_native: HashSet<i64> = {
            listed.iter().filter(|(_, why)| why.starts_with("callee")).map(|(r, _)| *r).collect()
        };
        let drafted: HashSet<i64> = replaced.values().copied().collect();
        functions
            .iter()
            .filter(|(r, f)| f.record && (records.get(r).is_some_and(|v| v["comparison"] == "anchored_relocation") || drafted.contains(r) && native_listed.contains(r)))
            .filter(|(r, f)| match &native_only { Some(only) => only.contains(r), None => all_native || (prebuilt_native && prebuilt.contains(r)) || unknown_callees.contains(r) || settled_native.contains(r) || !known_gl.contains(&f.source) })
            .filter_map(|(r, _)| copy_of.get(r).cloned())
            .collect()
    };
    let mut native = native;
    native.extend(directive_native.iter().cloned());
    // The compiler also accepts /noGL directly from a TU's @flags. Keep the
    // data-placement pass in agreement with that explicit native compilation.
    native.extend(copied.iter().filter_map(|(s, copy)| {
        source::flags_of(&prepared_sources[s].rewritten)
            .iter()
            .any(|flag| flag == "/noGL")
            .then(|| copy.clone())
    }));
    // (only /GL objects participate in LIFO .rdata$aNNNNN layout: downgrade any native-classified @rdata copy to .wpld)
    for (s, &(_, _, sec)) in &unit_rdata_sec {
        if let Some(copy) = copied.get(s).filter(|c| native.contains(*c)) {
            if let Ok(t) = fs::read_to_string(copy) {
                let _ = fs::write(copy, t.replace(&format!("#pragma const_seg(\".rdata$a{sec:05}\")"), "#pragma const_seg(\".wpld\")"));
            }
        }
    }
    let mut tp_pre_copy: Option<PathBuf> = None;
    let mut tp_gap_copy: Option<PathBuf> = None;
    let mut tp_bridge_copy: Option<PathBuf> = None;
    let mut tp_bridge_has_vx = false;
    let mut shared_gap_copies = BTreeMap::new();
    if splice_data {
        let rs_re = regex::Regex::new(r"(?s)(static\s+float\s+rasterizer_states_decal_2_depth_bias\b.*?static\s+float\s+rasterizer_states_mode_7_depth_bias\b[^;]*;)").unwrap();
        let rmath_re = regex::Regex::new(r"(?s)(const\s+real_point2d\s*\*\s*global_origin2d\b.*?const\s+real_rectangle3d\s*\*\s*global_null_rectangle3d\b[^;]*;)").unwrap();
        let dmgown_re = regex::Regex::new(r"(const\s+(?:struct\s+)?s_damage_owner\s*\*\s*global_damage_owner_unknown\b[^;]*;)").unwrap();
        let vx_re = regex::Regex::new(r"(?m)^([ \t]*s_voice_interface_globals\s+g_voice_interface_globals\b[^;]*;)").unwrap();
        let ww_re = regex::Regex::new(r"(?s)(static\s+char\s+watch_window_description\b.*?static\s+s_watch_object_results\s+watch_window_object_results\b[^;]*;)").unwrap();
        let mut tp_qos_present = false;
        let mut vx_gl_present = false;
        // (in source order, not the map's: the bss-prefix objects this loop adds go to the link in the order it meets
        // them, and a different order each run gave the same program two speculation keys)
        let mut copied_in_order: Vec<(&String, &PathBuf)> = copied.iter().collect();
        copied_in_order.sort();
        let mut public_arrays: Vec<_> = public_bss_symbols.iter().filter(|(source, _)| source.ends_with(".cpp")).flat_map(|(source, symbols)| {
            symbols.iter().filter_map(|(_, ident, rva)| {
                let groups = splice_holes.auto_bss_holes.get(source)?;
                if !groups.iter().any(|(_, _, pad, ids, _, _, _)| *pad == 0 && ids.len() == 1 && ids[0].0 == *ident) { return None; }
                shared_bss::PublicArray::parse(&prepared_sources[source].rewritten, ident, rva + BASE)
                    .map(|array| (source.clone(), array))
            })
        }).collect();
        public_arrays.sort_by(|(left_source, left), (right_source, right)| {
            (left.address, left_source, &left.ident).cmp(&(right.address, right_source, &right.ident))
        });
        if public_arrays.windows(2).any(|pair| pair[0].1.address == pair[1].1.address) {
            fail("a typed public BSS array must have exactly one owner at its address");
        }
        for (s, copy) in copied_in_order {
            let Ok(orig) = fs::read_to_string(copy) else { continue };
            let mut t = orig.clone();
            for (owner, array) in &public_arrays {
                if owner == s {
                    // Earlier source preparation can insert segment pragmas;
                    // recover the declaration span from this generated copy.
                    t = shared_bss::PublicArray::parse(&t, &array.ident, array.address)
                        .unwrap_or_else(|| fail(&format!("{s}: public BSS array definition disappeared"))).own(&t);
                } else if !native.contains(copy) && s.ends_with(".cpp") {
                    t = array.import(&t);
                }
            }
            if let Some(views) = bss_views.get(s) {
                for (ident, address, _) in views {
                    t = shared_bss::typed_view(&t, ident, *address)
                        .unwrap_or_else(|| fail(&format!("{s}: unsupported shared-BSS type view {ident}")));
                }
            }
            for overlay in splice_holes.sparse_overlays.iter_mut().filter(|o| &o.source == s) {
                t = overlay.wrap(&t).unwrap_or_else(|e| fail(&e));
            }
            if let Some(groups) = splice_holes.sparse_bss_padding.get(s) {
                for (index, keep_idx, is_abss, gaps, names) in groups {
                    let section = format!("{}$g{index:05}", if *is_abss { ".abss" } else { ".bss" });
                    t.push_str(&sparse_bss::declarations_named(gaps, &section, *keep_idx, names).unwrap_or_else(|e| fail(&e)));
                }
            }
            if let Some(groups) = splice_holes.auto_bss_holes.get(s) {
                for (idx, is_abss, pre_pad, idents, keep_idx, order_statics, force_keep) in groups {
                    let base_seg = format!("{}$g{idx:05}", if *is_abss { ".abss" } else { ".bss" });
                    let public: Vec<_> = public_bss_symbols.get(s).into_iter().flatten()
                        .filter(|(_, id, _)| idents.iter().any(|(ident, _)| ident == id)).collect();
                    let seg_name = base_seg.clone();
                    if let Some((_, array)) = public_arrays.iter().find(|(owner, array)| owner == s && idents.len() == 1 && idents[0].0 == array.ident) {
                        t = wrap_static_bss_definitions(&t, &[(array.storage(), idents[0].1)], &seg_name, *pre_pad, *keep_idx, *force_keep, *order_statics)
                            .unwrap_or_else(|| fail(&format!("{s}: failed to wrap typed public BSS array")));
                    } else if let Some((source, _)) = splice_holes.shared_bss_public_prefixes.iter().find(|(_, index)| **index == *keep_idx) {
                        if public.len() != 1 || idents.len() != 1 {
                            fail(&format!("{s}: standalone shared-BSS prefix is not one public datum"));
                        }
                        t = externalize_data_definition(&t, &public[0].1)
                            .unwrap_or_else(|| fail(&format!("{s}: failed to externalize shared-BSS prefix {}", public[0].1)));
                        let path = work.join("srcs").join(format!("wpl_shared_prefix_{keep_idx}.cpp"));
                        let storage = shared_bss::prefix_source(*keep_idx, idents[0].1, &seg_name)
                            .unwrap_or_else(|| fail(&format!("{s}: unsupported shared-BSS prefix extent")));
                        fs::write(&path, storage).unwrap();
                        copies.push(path.clone());
                        shared_gap_copies.insert(source.clone(), path);
                    } else {
                        let Some(wrapped) = wrap_static_bss_definitions(&t, idents, &seg_name, *pre_pad, *keep_idx, *force_keep, *order_statics) else {
                            fail(&format!("{s}: failed to wrap static .bss declarations {:?} into {seg_name}", idents));
                        };
                        if *order_statics { eprintln!("static .bss ordering: {s}: {} datums in retail order", idents.len()); }
                        t = wrapped;
                    }
                    if !public.is_empty() {
                        if public.len() != 1 || public[0].1 != idents[0].0 || *pre_pad != 0 {
                            fail(&format!("{s}: a public shared-BSS prefix must be the group's first complete datum"));
                        }
                        let (name, _, rva) = public[0];
                        let directory = work.join("unit_data/bss-prefix").join(idx.to_string());
                        fs::create_dir_all(&directory).unwrap();
                        let marker = directory.join(copy.file_name().unwrap()).with_extension("obj");
                        fs::write(&marker, shared_bss::public_marker(name, rva + BASE)).unwrap();
                        unit_data_objs.push(marker);
                        placed_data_syms.insert(name.clone(), *rva);
                    }
                }
            }
            if let Some((idx, first_rva, pre_pad, idents)) = splice_holes.auto_data_holes.get(s) {
                let seg_name = format!(".data$g{idx:05}");
                let pre_bytes = if *pre_pad > 0 {
                    &pe[(first_rva - pre_pad) as usize..*first_rva as usize]
                } else {
                    &[][..]
                };
                let Some(wrapped) = wrap_static_data_definitions(&t, idents, &seg_name, pre_bytes, *idx) else {
                    fail(&format!("{s}: failed to wrap static .data declarations {:?} into {seg_name}", idents));
                };
                t = wrapped;
            }
            if native.contains(copy) && tls_sources.contains(s) {
                fail(&format!("{s}: a native (non-/GL) source defines a thread-local datum placed in .tls; its own .tls$ would follow retail's template (compile it /GL)"));
            }
            if native.contains(copy) {
                if private_statics_by_source.get(s).is_some_and(|(_, ps)| ps.iter().any(|p| p.native_name != p.canonical_name)) {
                    fail(&format!("{s}: private guard normalization requires a /GL source"));
                }
                if t != orig {
                    fs::write(copy, t).unwrap();
                }
                continue;
            }
            if let Some(syms) = placed_data_syms_by_source.get(s) {
                for sym in syms {
                    if let Some(new_t) = externalize_data_definition(&t, sym) {
                        t = new_t;
                    } else if !is_fn_local_static_sym(sym) && !sym.starts_with("??_") && sym != "D3DPRIMITIVEVERTEXCOUNT" {
                        fail(&format!("{s}: failed to externalize placed datum {sym}"));
                    }
                }
            }
            if let Some((object, placements)) = private_statics_by_source.get(s) {
                if placements.iter().any(|p| p.segment.is_empty()) {
                    fail(&format!("{s}: private-static subsection was not assigned"));
                }
                t = private_statics::place(&t, placements).unwrap_or_else(|e| fail(&format!("{s}: {e}")));
                let sections: Vec<_> = placements.iter().map(|p| p.part + 1).collect();
                let markers = private_statics::marker_sections(&fs::read(object).unwrap(), &sections)
                    .unwrap_or_else(|e| fail(&format!("{s}: {e}")));
                fs::write(object, markers).unwrap();
            }
            if s.ends_with("tu/blamlibxbox/rockall_heap.cpp") {
                if let Some(idx) = splice_holes.rk_idx {
                    let b = &pe[0x72c4e0..0x72c4e4];
                    // Literal insertion, unlike Regex::replace: '$' is not escaped.
                    let before = format!(
                        "#pragma data_seg(\".data$g{idx:05}\")\nstatic unsigned char __wpl_dpre_rk[4] = {{ {}, {}, {}, {} }};\n",
                        b[0], b[1], b[2], b[3]
                    );
                    t = wrap_static_data_group(&t, rockall_data_identifiers.as_ref().unwrap(), &before,
                        "#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_dpre_rk = __wpl_dpre_rk;")
                        .unwrap_or_else(|e| fail(&format!("{s}: {e}")));
                }
            }
            if s.ends_with("tu/graphicslibxbox/rasterizer_states.cpp") {
                if let Some(idx) = splice_holes.rs_idx {
                    if !rs_re.is_match(&t) {
                        fail(&format!("{s}: failed to match rasterizer_states .data hole anchor"));
                    }
                    let b = &pe[0x73a1b8..0x73a1bc];
                    let rep = format!(
                        "#pragma data_seg(\".data$$g{idx:05}\")\nstatic unsigned char __wpl_dpre_rs[4] = {{ {}, {}, {}, {} }};\n$1\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_dpre_rs = __wpl_dpre_rs;",
                        b[0], b[1], b[2], b[3]
                    );
                    t = rs_re.replace(&t, rep.as_str()).into_owned();
                }
            }
            if s.ends_with("tu/blamlibxbox/real_math.cpp") {
                if let Some(idx) = splice_holes.rmath_idx {
                    if !rmath_re.is_match(&t) {
                        fail(&format!("{s}: failed to match real_math .data hole anchor"));
                    }
                    let rep = format!(
                        "#pragma data_seg(\".data$$g{idx:05}\")\n$1\n#pragma data_seg(\".wplw\")\n#pragma code_seg(\".wplt\")\nextern \"C\" int __wpl_keep_rmath(int i) {{\n    const void *p = 0;\n    switch (i) {{\n    case 0: p = global_origin2d; break;\n    case 1: p = global_zero_vector2d; break;\n    case 2: p = global_forward2d; break;\n    case 3: p = global_left2d; break;\n    case 4: p = global_origin3d; break;\n    case 5: p = global_z_axis3d; break;\n    case 6: p = global_zero_vector3d; break;\n    case 7: p = global_forward3d; break;\n    case 8: p = global_left3d; break;\n    case 9: p = global_up3d; break;\n    case 10: p = global_backward3d; break;\n    case 11: p = global_right3d; break;\n    case 12: p = global_down3d; break;\n    case 13: p = global_zero_angles2d; break;\n    case 14: p = global_zero_angles3d; break;\n    case 15: p = global_identity_quaternion; break;\n    case 16: p = global_identity4x3; break;\n    case 17: p = global_identity_orientation; break;\n    case 18: p = global_null_rectangle2d; break;\n    case 19: p = global_null_rectangle3d; break;\n    }}\n    return (int)p;\n}}\n#pragma code_seg()"
                    );
                    t = rmath_re.replace(&t, rep.as_str()).into_owned();
                }
            }
            if s.ends_with("tu/objectslibxbox/damage_owner.cpp") {
                if let Some(idx) = splice_holes.dmgown_idx {
                    if !dmgown_re.is_match(&t) {
                        fail(&format!("{s}: failed to match damage_owner .data hole anchor"));
                    }
                    let b = &pe[0x73cc28..0x73cc2c];
                    let rep = format!(
                        "#pragma data_seg(\".data$$g{idx:05}\")\nstatic unsigned char __wpl_dpre_dmgown[4] = {{ {}, {}, {}, {} }};\n$1\n#pragma data_seg(\".wplw\")\n#pragma code_seg(\".wplt\")\nextern \"C\" int __wpl_keep_dmgown(int i) {{ return i ? (int)__wpl_dpre_dmgown : (int)global_damage_owner_unknown; }}\n#pragma code_seg()",
                        b[0], b[1], b[2], b[3]
                    );
                    t = dmgown_re.replace(&t, rep.as_str()).into_owned();
                }
            }
            if s.ends_with("tu/networkinglibxbox/transport.cpp") {
                if let Some(idx) = splice_holes.tp_vx_qos_idx {
                    let seg = if splice_holes.tp_vx_qos_is_abss { ".abss" } else { ".bss" };
                    tp_qos_present = true;
                    let startup = find_static_definition_spans(&t, &["transport_startup_state".into()])
                        .unwrap_or_else(|| fail(&format!("{s}: missing or ambiguous transport_startup_state definition")));
                    let (lo, hi) = startup[0];
                    let rep1 = format!("\n#pragma bss_seg(\"{seg}$g{idx:05}\")\n{}\n#pragma bss_seg(\".wplb\")\n", &t[lo..hi]);
                    t.replace_range(lo..hi, &rep1);
                    let qos_proxy = "void __wpl_qos_zero_init32(void);\nvoid __wpl_qos_set_data(s_data_array *d);\ns_data_array *__wpl_qos_get_data(void);\nunsigned char __wpl_qos_get_init(void);\nvoid __wpl_qos_set_init(unsigned char v);\nstruct __wpl_qos_proxy {\n    struct __init32_p { void operator=(unsigned long) { __wpl_qos_zero_init32(); } } initialized_storage;\n    struct __init_p {\n        operator unsigned char() const { return __wpl_qos_get_init(); }\n        void operator=(bool v) { __wpl_qos_set_init(v); }\n    } initialized;\n    struct __data_p {\n        operator s_data_array *() const { return __wpl_qos_get_data(); }\n        s_data_array *operator->() const { return __wpl_qos_get_data(); }\n        void operator=(s_data_array *d) { __wpl_qos_set_data(d); }\n    } data;\n};\n#define transport_qos_globals (__wpl_qos_proxy())";
                    let qos = find_static_definition_spans(&t, &["transport_qos_globals".into()])
                        .unwrap_or_else(|| fail(&format!("{s}: missing or ambiguous transport_qos_globals definition")));
                    let (lo, hi) = qos[0];
                    t.replace_range(lo..hi, &format!("\n{qos_proxy}\n"));
                }
            }
            if s.ends_with("tu/networkinglibxbox/voice_xenon.cpp") {
                if let Some((idx, is_abss)) = splice_holes
                    .tp_vx_qos_idx
                    .map(|i| (i, splice_holes.tp_vx_qos_is_abss))
                    .or_else(|| splice_holes.vx_idx.map(|i| (i, splice_holes.vx_is_abss)))
                {
                    let seg = if is_abss { ".abss" } else { ".bss" };
                    if !vx_re.is_match(&t) {
                        fail(&format!("{s}: failed to match voice_xenon .bss hole anchor"));
                    }
                    let rep = format!("#pragma bss_seg(\"{seg}$$g{idx:05}\")\n$1\n#pragma bss_seg(\".wplb\")");
                    t = vx_re.replace(&t, rep.as_str()).into_owned();
                    vx_gl_present = true;
                }
            }
            if s.ends_with("tu/blamlibxbox/watch_window.cpp") {
                if let Some(idx) = splice_holes.ww_idx {
                    let seg = if splice_holes.ww_is_abss { ".abss" } else { ".bss" };
                    if !ww_re.is_match(&t) {
                        fail(&format!("{s}: failed to match watch_window .bss hole anchor"));
                    }
                    let rep = format!("#pragma bss_seg(\"{seg}$$g{idx:05}\")\nstatic unsigned char __wpl_pre_ww[8];\n$1\n#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_pre_ww = __wpl_pre_ww;");
                    t = ww_re.replace(&t, rep.as_str()).into_owned();
                }
            }
            if s.ends_with("tu/blamlibxbox/editor_director.cpp") {
                if let Some(idx) = splice_holes.ed_idx {
                    let seg = if splice_holes.ed_is_abss { ".abss" } else { ".bss" };
                    let prefix = "static unsigned char __wpl_pre_ed[8];\n";
                    let suffix = "\n#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_pre_ed = __wpl_pre_ed;";
                    t = wrap_static_data_block_at(&t, 0x8c4268, 0x8c4298, seg, idx, prefix, suffix)
                        .unwrap_or_else(|e| fail(&format!("{s}: {e}")));
                }
            }
            if s.ends_with("tu/graphicslibxbox/rasterizer_main.cpp") {
                if let Some(idx) = splice_holes.rm_idx {
                    let id = regex::escape(rasterizer_curve_identifier.as_deref().unwrap());
                    let rm_re = regex::Regex::new(&format!(r"(?ms)(^[^\n;{{}}]*\b{id}\s*\([^)]*\)\s*\{{.*?^\}})")).unwrap();
                    if !rm_re.is_match(&t) {
                        fail(&format!("{s}: failed to match rasterizer_main 0x454350 anchor"));
                    }
                    let rep = format!("#pragma bss_seg(\".bss$$g{idx:05}\")\n#pragma data_seg()\n$1\n#pragma data_seg(\".wplw\")\n#pragma bss_seg(\".wplb\")");
                    t = rm_re.replace(&t, rep.as_str()).into_owned();
                }
            }
            if s.ends_with("tu/blamlibxbox/mixing_board_slider.cpp") {
                if let (Some(idx_e8), Some(idx_i13)) = (splice_holes.sf_e8_idx, splice_holes.sf_i13_idx) {
                    let seg_e8 = if splice_holes.sf_e8_is_abss { ".abss" } else { ".bss" };
                    let seg_i13 = if splice_holes.sf_i13_is_abss { ".abss" } else { ".bss" };
                    // Unreferenced declarations intern the section IDs without
                    // reserving storage. Place them before the #include tree so
                    // their CIL section IDs stay < 0x8000 (2-byte varints) even
                    // when total TU symbols exceed 32,768.
                    let mut pre = format!("#pragma bss_seg(\"{seg_e8}$g{idx_e8:05}\")\nstatic int __wpl_sf_e8_section;\n#pragma bss_seg(\"{seg_i13}$g{idx_i13:05}\")\nstatic int __wpl_sf_i13_section;\n");
                    // An in-class or header definition can also emit export<13>
                    // here. LTCG may select this COMDAT's statics over bipeds'.
                    for (idx, is_abss, marker) in [
                        (splice_holes.sf_e13_idx, splice_holes.sf_e13_is_abss, "e13"),
                        (splice_holes.sf_e13_b_idx, splice_holes.sf_e13_b_is_abss, "e13_b"),
                    ] {
                        if let Some(idx) = idx {
                            let seg = if is_abss { ".abss" } else { ".bss" };
                            pre.push_str(&format!("#pragma bss_seg(\"{seg}$g{idx:05}\")\nstatic int __wpl_sf_{marker}_section;\n"));
                        }
                    }
                    pre.push_str("#pragma bss_seg(\".wplb\")\n");
                    let ins = t.find("#pragma bss_seg(\".wplb\")\n").map_or(0, |p| p + "#pragma bss_seg(\".wplb\")\n".len());
                    t.insert_str(ins, &pre);
                }
            }
            if s.ends_with("tu/objectslibxbox/bipeds.cpp") {
                if let Some(idx_e13) = splice_holes.sf_e13_idx {
                    let seg_e13 = if splice_holes.sf_e13_is_abss { ".abss" } else { ".bss" };
                    let dummy_b = if let Some(idx_e13_b) = splice_holes.sf_e13_b_idx {
                        let seg_e13_b = if splice_holes.sf_e13_b_is_abss { ".abss" } else { ".bss" };
                        format!("#pragma bss_seg(\"{seg_e13_b}$g{idx_e13_b:05}\")\nstatic int __wpl_dummy_e13_b;\n")
                    } else {
                        String::new()
                    };
                    let pre = format!("{dummy_b}#pragma bss_seg(\"{seg_e13}$g{idx_e13:05}\")\nstatic int __wpl_sf_e13_section;\n#pragma bss_seg(\".wplb\")\n");
                    let ins = t.find("#pragma bss_seg(\".wplb\")\n").map_or(0, |p| p + "#pragma bss_seg(\".wplb\")\n".len());
                    t.insert_str(ins, &pre);
                }
            }
            if s.ends_with("tu/blamlibxbox/sound_manager.cpp") {
                t.push_str("\n#pragma code_seg(\".wplt\")\nextern \"C\" void __wpl_keep_sm_min_gain(float *f) { f[0] = k_sound_manager_minimum_gain_db.value; }\n#pragma code_seg()\n");
            }
            let accessors: BTreeSet<_> = bss_views.values().flatten()
                .filter(|(_, _, owner)| owner == s)
                .map(|(ident, address, _)| (ident, *address)).collect();
            for (ident, address) in accessors {
                t.push_str(&shared_bss::view_accessor(ident, address));
            }
            for (_, array) in public_arrays.iter().filter(|(owner, _)| owner == s) {
                t.push_str(&shared_bss::view_accessor(&array.storage(), array.address));
            }
            if t != orig {
                fs::write(copy, t).unwrap();
            }
        }
        if let Some(idx) = splice_holes.tp_vx_qos_idx.filter(|_| tp_qos_present) {
            let seg = if splice_holes.tp_vx_qos_is_abss { ".abss" } else { ".bss" };
            let pre_path = work.join("srcs").join("wpl_pre_tp.cpp");
            let pre_text = format!(
                "// @flags /TP /O2 /Oc\n#pragma bss_seg(\"{seg}$g{idx:05}\")\nstatic unsigned char __wpl_pre_tp[8];\n#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_pre_tp = __wpl_pre_tp;\n"
            );
            fs::write(&pre_path, pre_text).unwrap();
            let gap_path = work.join("srcs").join("wpl_gap_vx.cpp");
            let gap_words = if vx_gl_present { "0x20" } else { "0x110" };
            let shared_transport = splice_holes.shared_bss_source_order.iter().flatten().any(|source| source == "@tp_vx_qos");
            // c2 fills alignment holes with later eligible globals. The legacy
            // 128-byte struct implicitly leaves four bytes after voice; represent
            // that entire retail-zero span explicitly when extending this pool.
            let gap_definition = if shared_transport {
                let bytes = if vx_gl_present { 0x84 } else { 0x440 };
                format!("__declspec(align(1)) static unsigned char __wpl_gap_vx[{bytes}];")
            } else {
                "static __wpl_gap_vx_s __wpl_gap_vx;".to_string()
            };
            let gap_text = format!(
                "// @flags /TP /O2 /Oc\nstruct __wpl_gap_vx_s {{ unsigned long w[{gap_words}]; }};\n#pragma bss_seg(\"{seg}$g{idx:05}\")\n{gap_definition}\n#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_gap_vx = &__wpl_gap_vx;\n"
            );
            fs::write(&gap_path, gap_text).unwrap();
            let bridge_path = work.join("srcs").join("wpl_qos_bridge.cpp");
            // The bridge accesses only the retail handle layout (word at +0,
            // data pointer at +4). It never needs the source's type definitions.
            let structs_def = "struct s_data_array;\nstruct __wpl_qos_storage { union { unsigned char initialized; unsigned long initialized_storage; }; s_data_array *data; };\ntypedef char __wpl_qos_size[(sizeof(__wpl_qos_storage) == 8) ? 1 : -1];";
            let bridge_text = format!(
                "// @flags /TP /O2 /Oc\n{structs_def}\n#pragma bss_seg(\"{seg}$g{idx:05}\")\nstatic __wpl_qos_storage __wpl_s_qos;\n#pragma bss_seg(\".wplb\")\n#pragma code_seg(\".wplt\")\nvoid __wpl_qos_zero_init32(void) {{ __wpl_s_qos.initialized_storage = 0; }}\nvoid __wpl_qos_set_data(s_data_array *d) {{ __wpl_s_qos.data = d; }}\ns_data_array *__wpl_qos_get_data(void) {{ return __wpl_s_qos.data; }}\nunsigned char __wpl_qos_get_init(void) {{ return __wpl_s_qos.initialized; }}\nvoid __wpl_qos_set_init(unsigned char v) {{ __wpl_s_qos.initialized = v; }}\n#pragma code_seg()\n"
            );
            fs::write(&bridge_path, bridge_text).unwrap();
            copies.push(pre_path.clone());
            copies.push(gap_path.clone());
            copies.push(bridge_path.clone());
            tp_pre_copy = Some(pre_path);
            tp_gap_copy = Some(gap_path);
            tp_bridge_copy = Some(bridge_path);
            tp_bridge_has_vx = vx_gl_present;
        }
        for (source, (idx, is_abss)) in &splice_holes.shared_bss_gaps {
            let (lo, hi) = shared_bss::gap(source).unwrap();
            let seg = if *is_abss { ".abss" } else { ".bss" };
            let path = work.join("srcs").join(format!("wpl_shared_gap_{lo:x}.cpp"));
            let text = format!("// @flags /TP /O2 /Oc\n#pragma bss_seg(\"{seg}$g{idx:05}\")\n__declspec(align(1)) static unsigned char __wpl_shared_gap[{}];\n#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_shared_gap_{lo:x} = __wpl_shared_gap;\n", hi - lo);
            fs::write(&path, text).unwrap();
            copies.push(path.clone());
            shared_gap_copies.insert(source.clone(), path);
        }
    }
    eprintln!("{} sources compiled native ({} plain-compile callees marked @ltcg-opaque); {aliased_count} callee directives applied at their callers", native.len(), directive_native.len());
    if !tail.is_empty() {
        eprintln!("{tail_wrapped} of {} functions past .text's end wrapped for after the image", tail.values().map(|v| v.len()).sum::<usize>());
    }
    // one batch; when it fails, source by source (a batch failure can name no error), and what still fails is left
    // to retail's bytes (reported)
    let mut compiled = match ltcg.compile_sources_opaque(&copies, &work, &native) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("batch compile failed ({e:?}); bisecting");
            // halves until the failing sources stand alone (compiled objects are cached, so the halves that compiled
            // before cost little)
            let mut each: indexmap::IndexMap<PathBuf, PathBuf> = indexmap::IndexMap::new();
            let mut pending: Vec<Vec<PathBuf>> = vec![copies.clone()];
            while let Some(set) = pending.pop() {
                let opaque: HashSet<PathBuf> = set.iter().filter(|c| native.contains(*c)).cloned().collect();
                match ltcg.compile_sources_opaque(&set, &work, &opaque) {
                    Ok(c) => each.extend(c),
                    Err(e) if set.len() == 1 => eprintln!("left to retail's bytes: {} ({e:?})", set[0].display()),
                    Err(_) => {
                        let half = set.len() / 2;
                        pending.push(set[half..].to_vec());
                        pending.push(set[..half].to_vec());
                    }
                }
            }
            each
        }
    };
    // (a unit the table rewrote must compile: its rows would otherwise go quietly to retail's bytes)
    if let Some(plan) = &opaque_calls {
        for (s, sites) in &plan.rewritten {
            if copied.get(s).is_none_or(|c| !compiled.contains_key(c)) {
                fail(&format!("{s} does not compile with its {sites} opaque-calls.tsv call sites rewritten (its copy: {})", copied.get(s).map_or(String::new(), |c| c.display().to_string())));
            }
        }
    }
    if splice_data {
        for (suffix, placements) in [
            ("tu/blamlibxbox/mixing_board_slider.cpp", vec![
                (splice_holes.sf_e8_idx, splice_holes.sf_e8_is_abss, "?s_inv_real_one@?1??export_real@?$t_short_fixed@$07@@QBAMXZ@4MB"),
                (splice_holes.sf_e8_idx, splice_holes.sf_e8_is_abss, "??_B?1??export_real@?$t_short_fixed@$07@@QBAMXZ@51"),
                (splice_holes.sf_i13_idx, splice_holes.sf_i13_is_abss, "?s_real_one@?1??import_real@?$t_short_fixed@$0N@@@QAAXM@Z@4MB"),
                (splice_holes.sf_i13_idx, splice_holes.sf_i13_is_abss, "??_B?1??import_real@?$t_short_fixed@$0N@@@QAAXM@Z@51"),
                (splice_holes.sf_e13_idx, splice_holes.sf_e13_is_abss, "?s_inv_real_one@?1??export_real@?$t_short_fixed@$0N@@@QBAMXZ@4MB"),
                (splice_holes.sf_e13_b_idx, splice_holes.sf_e13_b_is_abss, "??_B?1??export_real@?$t_short_fixed@$0N@@@QBAMXZ@51"),
            ]),
            ("tu/objectslibxbox/bipeds.cpp", vec![
                (splice_holes.sf_e13_idx, splice_holes.sf_e13_is_abss, "?s_inv_real_one@?1??export_real@?$t_short_fixed@$0N@@@QBAMXZ@4MB"),
                (splice_holes.sf_e13_b_idx, splice_holes.sf_e13_b_is_abss, "??_B?1??export_real@?$t_short_fixed@$0N@@@QBAMXZ@51"),
            ]),
        ] {
            let Some((_, copy)) = copied.iter().find(|(s, c)| s.ends_with(suffix) && !native.contains(*c)) else { continue };
            let Some(object) = compiled.get(copy).cloned() else { continue };
            let mut bytes = fs::read(&object).unwrap();
            for (idx, is_abss, symbol) in placements {
                if let Some(idx) = idx {
                    let seg = if is_abss { ".abss" } else { ".bss" };
                    move_cil_static(&mut bytes, symbol, &format!("{seg}$g{idx:05}"))
                        .unwrap_or_else(|e| fail(&format!("{suffix}: {e}")));
                }
            }
            fs::create_dir_all(work.join("objs")).unwrap();
            let patched = work.join("objs").join(object.file_name().unwrap());
            fs::write(&patched, bytes).unwrap();
            *compiled.get_mut(copy).unwrap() = patched;
        }
    }
    let failed: HashSet<i64> = copy_of.iter().filter(|(_, c)| !compiled.contains_key(*c)).map(|(r, _)| *r).collect();
    let uncompiled: Vec<(i64, String)> = failed.iter().filter(|r| functions[r].record).map(|r| (*r, functions[r].symbol.clone().unwrap_or_default())).collect();
    for r in &failed {
        functions.remove(r);
    }
    let mut objects: Vec<PathBuf> = compiled.values().cloned().collect();
    let mut hole_keeps: Vec<String> = Vec::new();
    let mut sf_front_objs: Vec<PathBuf> = Vec::new();
    let mut sf_bip_order: Option<(PathBuf, Vec<PathBuf>)> = None;
    let mut tp_bridge_group: Vec<PathBuf> = Vec::new();
    let shared_gl_groups: Vec<Vec<PathBuf>> = splice_holes.shared_bss_source_order
        .iter()
        .chain(splice_holes.sparse_bss_source_order.iter())
        .map(|sources| {
            sources.iter().map(|source| {
                if source == "@tp_vx_qos" {
                    return PathBuf::from("@tp_vx_qos");
                }
                if let Some(copy) = shared_gap_copies.get(source) {
                    return compiled.get(copy).cloned().unwrap_or_else(|| fail("shared BSS padding failed to compile"));
                }
                let original = bss_groups::source(source);
                copied.iter()
                    .find(|(s, c)| s.as_str() == original && !native.contains(c.as_path()))
                    .and_then(|(_, c)| compiled.get(c).cloned())
                    .unwrap_or_else(|| fail(&format!("shared BSS source has no compiled /GL object: {source}")))
            }).collect()
        }).collect();
    // Keep shared prefixes in their matching position. Defer only additional
    // contributions so they do not replace earlier inline COMDAT owners.
    let shared_gl_order: Vec<_> = if splice_holes.shared_bss_composed {
        shared_bss::defer_shared_suffixes(&shared_gl_groups[..splice_holes.shared_bss_source_order.len()])
            .unwrap_or_else(|error| fail(&error)).into_iter()
            .chain(shared_gl_groups.iter().skip(splice_holes.shared_bss_source_order.len()).cloned().map(|group| (group, false))).collect()
    } else {
        shared_gl_groups.iter().cloned().map(|group| (group, false)).collect()
    };
    if splice_holes.shared_bss_composed {
        for (group, late) in &shared_gl_order {
            let names: Vec<_> = group.iter().map(|path| path.file_stem().unwrap().to_string_lossy()).collect();
            eprintln!("shared BSS module order ({}): {}", if *late { "deferred" } else { "anchor" }, names.join(", "));
        }
    }
    let reorder_gl_objs = |list: &mut Vec<PathBuf>, sf_front: &[PathBuf], sf_bip: &Option<(PathBuf, Vec<PathBuf>)>, tp_grp: &[PathBuf]| {
        if !sf_front.is_empty() {
            let sf_set: HashSet<PathBuf> = sf_front.iter().cloned().collect();
            let mut next: Vec<PathBuf> = sf_front.iter().filter(|p| list.contains(p)).cloned().collect();
            next.extend(list.iter().filter(|p| !sf_set.contains(*p)).cloned());
            *list = next;
        }
        if let Some((bip_obj, after_objs)) = sf_bip {
            if let Some(bip_pos) = list.iter().position(|p| p == bip_obj) {
                let after_set: HashSet<&PathBuf> = after_objs.iter().collect();
                if let Some(first_after) = list.iter().position(|p| after_set.contains(p)) {
                    if first_after < bip_pos {
                        let moved = list.remove(bip_pos);
                        list.insert(first_after, moved);
                    }
                }
            }
        }
        if tp_grp.len() >= 4 && tp_grp.iter().all(|p| list.contains(p)) {
            let tp_set: HashSet<PathBuf> = tp_grp.iter().cloned().collect();
            let mut next = Vec::with_capacity(list.len());
            let mut inserted = false;
            for p in list.iter() {
                if tp_set.contains(p) {
                    if !inserted {
                        next.extend(tp_grp.iter().cloned());
                        inserted = true;
                    }
                } else {
                    next.push(p.clone());
                }
            }
            *list = next;
        }
        for (group, late) in &shared_gl_order {
            let group: Vec<PathBuf> = group.iter().flat_map(|p| {
                if p == Path::new("@tp_vx_qos") { tp_grp.to_vec() } else { vec![p.clone()] }
            }).collect();
            if *late { shared_bss::reorder_at_last(list, &group); }
            else { shared_bss::reorder(list, &group); }
        }
    };
    if splice_data {
        let find_unit_obj = |suffix: &str| -> Option<PathBuf> {
            copied
                .iter()
                .find(|(s, c)| s.ends_with(suffix) && !native.contains(*c))
                .and_then(|(_, c)| compiled.get(c).cloned())
        };
        if splice_holes.rk_idx.is_some() && find_unit_obj("tu/blamlibxbox/rockall_heap.cpp").is_some() {
            hole_keeps.push("__wpl_keep_dpre_rk".into());
        }
        if splice_holes.rs_idx.is_some() && find_unit_obj("tu/graphicslibxbox/rasterizer_states.cpp").is_some() {
            hole_keeps.push("__wpl_keep_dpre_rs".into());
        }
        if splice_holes.rmath_idx.is_some() && find_unit_obj("tu/blamlibxbox/real_math.cpp").is_some() {
            hole_keeps.push("__wpl_keep_rmath".into());
        }
        if splice_holes.dmgown_idx.is_some() && find_unit_obj("tu/objectslibxbox/damage_owner.cpp").is_some() {
            hole_keeps.push("__wpl_keep_dmgown".into());
        }
        if splice_holes.ww_idx.is_some() && find_unit_obj("tu/blamlibxbox/watch_window.cpp").is_some() {
            hole_keeps.push("__wpl_keep_pre_ww".into());
        }
        if splice_holes.ed_idx.is_some() && find_unit_obj("tu/blamlibxbox/editor_director.cpp").is_some() {
            hole_keeps.push("__wpl_keep_pre_ed".into());
        }
        if find_unit_obj("tu/blamlibxbox/sound_manager.cpp").is_some() {
            hole_keeps.push("__wpl_keep_sm_min_gain".into());
        }
        // (the names below come from hash maps: sorted afterwards, so the link's arguments are the same from run to
        // run. Their order means nothing to the link, each only roots a symbol of one of our objects, but a different
        // order each run made the speculative final link's arguments never match: 36 of 29,056 differed, 2026-11-11)
        let keeps_from_maps = hole_keeps.len();
        for (s, groups) in &splice_holes.auto_bss_holes {
            for (_, _, pre_pad, idents, keep_idx, _, force_keep) in groups {
                if (*pre_pad > 0 || idents.len() >= 2 || *force_keep) && find_unit_obj(s).is_some() {
                    hole_keeps.push(format!("__wpl_keep_pre_bss_{keep_idx}"));
                }
            }
        }
        for overlay in &splice_holes.sparse_overlays {
            hole_keeps.push(format!("__wpl_keep_pre_bss_{}", overlay.keep_index));
        }
        for (s, groups) in &splice_holes.sparse_bss_padding {
            if find_unit_obj(s).is_some() {
                for (_, keep_idx, _, _, _) in groups { hole_keeps.push(format!("__wpl_keep_sparse_bss_{keep_idx}")); }
            }
        }
        for (s, &(rlo, _, _)) in &unit_rdata_sec {
            let name = format!("__wpl_keep_unit_rdata_{:08x}", rlo + BASE);
            if find_unit_obj(s).is_some() && copied.get(s).and_then(|path| fs::read_to_string(path).ok())
                .is_some_and(|source| source.contains(&name))
            {
                hole_keeps.push(name);
            }
        }
        for (s, (idx, _, _, idents)) in &splice_holes.auto_data_holes {
            if !idents.is_empty() && find_unit_obj(s).is_some() {
                hole_keeps.push(format!("__wpl_keep_pre_data_{idx}"));
            }
        }
        for source in splice_holes.shared_bss_gaps.keys() {
            let (lo, _) = shared_bss::gap(source).unwrap();
            hole_keeps.push(format!("__wpl_keep_shared_gap_{lo:x}"));
        }
        for (_, sym_name, _) in &unit_inits_placed {
            hole_keeps.push(sym_name.clone());
        }
        hole_keeps[keeps_from_maps..].sort();
        if let Some(bip_obj) = find_unit_obj("tu/objectslibxbox/bipeds.cpp").filter(|_| splice_holes.sf_e13_idx.is_some()) {
            let mut others = Vec::new();
            for suf in [
                "tu/objectslibxbox/giant_scarab_motor_program.cpp",
                "tu/objectslibxbox/giants.cpp",
                "tu/blamlibxbox/animation_manager.cpp",
            ] {
                if let Some(o) = find_unit_obj(suf) {
                    others.push(o);
                }
            }
            sf_bip_order = Some((bip_obj, others));
        }
        if let Some(mbs_obj) = find_unit_obj("tu/blamlibxbox/mixing_board_slider.cpp").filter(|_| splice_holes.sf_e8_idx.is_some()) {
            sf_front_objs.push(mbs_obj);
        }
        if let (Some(pre_obj), Some(tp_obj), Some(gap_obj), Some(bridge_obj)) = (
            tp_pre_copy.as_ref().and_then(|c| compiled.get(c).cloned()),
            find_unit_obj("tu/networkinglibxbox/transport.cpp"),
            tp_gap_copy.as_ref().and_then(|c| compiled.get(c).cloned()),
            tp_bridge_copy.as_ref().and_then(|c| compiled.get(c).cloned()),
        ) {
            hole_keeps.push("__wpl_keep_pre_tp".into());
            hole_keeps.push("__wpl_keep_gap_vx".into());
            tp_bridge_group.push(pre_obj);
            tp_bridge_group.push(tp_obj);
            if tp_bridge_has_vx {
                if let Some(vx_obj) = find_unit_obj("tu/networkinglibxbox/voice_xenon.cpp") {
                    tp_bridge_group.push(vx_obj);
                }
            }
            tp_bridge_group.push(gap_obj);
            tp_bridge_group.push(bridge_obj);
        }
        reorder_gl_objs(&mut objects, &sf_front_objs, &sf_bip_order, &tp_bridge_group);
        let mut combined: Vec<PathBuf> = Vec::new();
        combined.extend(unit_data_objs.iter().cloned());
        combined.extend(unit_seh_objs.iter().cloned());
        combined.extend(unit_init_objs.iter().cloned());
        combined.extend(objects);
        objects = combined;
    }
    // retail's floating literal homes (a native object's __real@<bits> COMDATs fold into them)
    let float_loads = retail_float_loads(pe, &extents);
    let prebuilt_rvas: HashSet<i64> = fs::read_to_string(root.join("metadata/matching/prebuilt.tsv")).unwrap_or_default().lines().skip(1).filter_map(|l| i64::from_str_radix(l.split('\t').next()?.trim_start_matches("0x"), 16).ok()).collect();
    // (and for prebuilt libraries' native objects' literals, __wpl_rlow_<bits>: a copy below the replica wins, else a copy
    // actually loaded by retail's prebuilt functions wins over /GL's CIL pool copies. Native, the most-loaded /GL copy
    // failed prebuilt-library records, d3dx9 ccodec, xaudio, Havok; the game's own plain records keep the most-loaded copy)
    let (homes, homes_native): (HashMap<(u64, bool), i64>, HashMap<(u64, bool), i64>) = {
        let r = image.sections.iter().find(|x| x.name == ".rdata").unwrap();
        let reserve: i64 = std::env::var("WPL_RDATA_EXTRA").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
        let lo = r.va + rdata_skip(pe);
        let below = if reserve > 0 { (lo + reserve + 0xFFF) & !0xFFF } else { lo + 0x1000 };
        let range = (r.va, r.va + r.rsize.min(r.vsize));
        let prebuilt_extents: HashMap<i64, i64> = extents.iter().filter(|(r, _)| prebuilt_rvas.contains(r)).map(|(&r, &n)| (r, n)).collect();
        let prebuilt_float_loads = retail_float_loads(pe, &prebuilt_extents);
        let mut best_pb: HashMap<(u64, bool), ((bool, bool, usize, usize, i64), i64)> = HashMap::new();
        for (&a, &(n_all, double)) in &float_loads {
            if a < range.0 || a + 8 > range.1 {
                continue;
            }
            let at = a as usize;
            let key = if double {
                (u64::from_be_bytes(pe[at..at + 8].try_into().unwrap()), true)
            } else {
                (u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) as u64, false)
            };
            let is_low = below > 0 && a < below;
            let n_pb = prebuilt_float_loads.get(&a).map_or(0, |&(k, _)| k);
            let rank = (is_low, !is_low && n_pb > 0, if is_low { n_all } else { n_pb }, n_all, -a);
            let e = best_pb.entry(key).or_insert((rank, a));
            if rank > e.0 {
                *e = (rank, a);
            }
        }
        let homes_pb: HashMap<(u64, bool), i64> = best_pb.into_iter().map(|(k, (_, a))| (k, a)).collect();
        (literal_homes(pe, &float_loads, range, 0), homes_pb)
    };
    // A source may explicitly home a literal in its initialized .data or inside
    // its compiled @rdata window. A window's aggregate already supplies the
    // bytes, so an interior literal alias must not allocate another datum.
    let mut gl_literal_homes: HashMap<String, i64> = HashMap::new();
    if splice_data {
        let data = image.sections.iter().find(|section| section.name == ".data");
        let rdata = image.sections.iter().find(|section| section.name == ".rdata");
        for ((owner, name), &rva) in &owner_data_rva {
            let Some(hex) = name.strip_prefix("__real@") else { continue };
            let size = (hex.len() / 2) as i64;
            if !matches!(hex.len(), 8 | 16) { continue; }
            let in_placed = placed_data_syms.values().any(|&a| a == rva);
            let in_gap = data_partition.iter().any(|p| matches!(p.kind, RegionKind::Gap) && p.lo <= rva && rva < p.hi);
            let in_data = data.is_some_and(|section| section.va <= rva
                && rva + size <= section.va + section.rsize.min(section.vsize)) && (in_placed || in_gap);
            let in_window = rdata.is_some_and(|section| section.va <= rva
                && rva + size <= section.va + section.rsize.min(section.vsize))
                && unit_rdata_contains_literal(&unit_rdata_sec, owner, rva, size);
            if (!in_data && !in_window) || !verify_real_at(pe, rva, hex) {
                continue;
            }
            if gl_literal_homes.insert(name.clone(), rva).is_some_and(|old| old != rva) {
                fail(&format!("conflicting /GL literal homes for {name}"));
            }
        }
    }
    let real_home = |n: &str| -> Option<i64> {
        let is_rlow = n.starts_with("__wpl_rlow_");
        let (hex, map) = match n.strip_prefix("__wpl_rlow_") {
            Some(h) => (h, &homes_native),
            None => (n.strip_prefix("__wpl_real_").or_else(|| n.strip_prefix("__real@"))?, &homes),
        };
        let bits = u64::from_str_radix(hex, 16).ok()?;
        let from_map = match hex.len() {
            8 => map.get(&(bits, false)).copied(),
            16 => map.get(&(bits, true)).copied(),
            _ => return None,
        };
        if splice_data {
            let from_owners = data_names
                .get(&format!("__real@{hex}"))
                .copied()
                .filter(|&a| verify_real_at(pe, a, hex))
                .filter(|&a| !is_rlow || data_direct_starts.get(&a).map_or(true, |stems| stems.iter().any(|s| s.trim() != "CIL module")));
            if is_rlow {
                from_owners.or(from_map)
            } else {
                gl_literal_homes.get(&format!("__real@{hex}")).copied().or(from_map).or(from_owners)
            }
        } else {
            from_map
        }
    };
    // retail's functions by their names (local/debugnames/retail-names.tsv: name and aliases per rva), so a
    // unit calls a function no unit defines yet by its real name; a name at several rvas: none
    let mut rva_retail_names: HashMap<i64, HashSet<String>> = HashMap::new();
    let function_names: HashMap<String, i64> = {
        let mut at: HashMap<String, Option<i64>> = HashMap::new();
        for l in fs::read_to_string(root.join("local/debugnames/retail-names.tsv")).unwrap_or_default().lines().skip(1) {
            let c: Vec<&str> = l.split('\t').collect();
            let Some(Ok(rva)) = c.first().map(|r| i64::from_str_radix(r.trim_start_matches("0x"), 16)) else { continue };
            let names = c.get(6).into_iter().copied().chain(c.get(10).into_iter().flat_map(|a| a.split(['|', ',', ' '])));
            let rset = rva_retail_names.entry(rva).or_default();
            for n in names.filter(|n| !n.is_empty() && *n != "-") {
                rset.insert(n.to_string());
                let e = at.entry(n.to_string()).or_insert(Some(rva));
                if *e != Some(rva) {
                    *e = None;
                }
            }
        }
        at.into_iter().filter_map(|(n, r)| r.map(|r| (n, r))).collect()
    };
    let placed_map: HashMap<i64, String> = functions
        .iter()
        .filter(|(r, f)| f.record && extents.contains_key(r) && f.symbol.is_some() && !funclets.contains_key(r))
        .map(|(&r, f)| (r, f.symbol.clone().unwrap()))
        .collect();
    // a placed function by its names: its record's symbol and the name its `// @address` line gives it (a name two
    // records claim: neither)
    let placed_by_symbol: HashMap<&str, i64> = {
        let mut at: HashMap<&str, Option<i64>> = HashMap::new();
        for (&r, s) in &placed_map {
            for n in std::iter::once(s).chain(address_names.get(&r)) {
                let e = at.entry(n.as_str()).or_insert(Some(r));
                if *e != Some(r) {
                    *e = None;
                }
            }
        }
        at.into_iter().filter_map(|(s, r)| r.map(|r| (s, r))).collect()
    };
    // (a placed function's `// @address` owner when that is a /GL object: the sparse link credits LTCG's choice of a
    // COMDAT copy to it, sparse_bss::restore_map_owners)
    let gl_comdat_owners: HashMap<String, PathBuf> = placed_by_symbol
        .iter()
        .filter_map(|(n, rva)| {
            let c = copy_of.get(rva).filter(|c| !native.contains(*c))?;
            Some((n.to_string(), compiled.get(c)?.clone()))
        })
        .collect();
    let mut gl_owner_folds: Vec<(String, i64)> = Vec::new();
    // (an identical-data fold in a native object: a function-local static the XDK compiler gives each native user of
    // an inline as a select-any read-only COMDAT, data-owners naming it at a placed read-only datum of exactly its
    // length and bytes, neither with a relocation, is that datum by a second name. Retail's link folded hkVector4::
    // setNeg4's negateMask into hkVector4Util::mulSigns4's signmask at 0x82000f00, and no unit_data object places
    // negateMask: the natives' copies go (externalized below) and their references bind to the kept datum)
    if splice_data {
        let mut native_folds: BTreeMap<String, (i64, usize, Vec<String>, String, String)> = BTreeMap::new();
        for (src, obj) in &compiled {
            if !native.contains(src) {
                continue;
            }
            let parsed = lift_rs::tools::shell::coff::read_coff(&fs::read(obj).unwrap());
            for sym in parsed.symbols.values() {
                if sym.section <= 0 || sym.kind != 0 || sym.storage != 2 || !is_fn_local_static_sym(&sym.name) || placed_data_syms.contains_key(&sym.name) {
                    continue;
                }
                let Some(sec) = parsed.sections.get(&(sym.section as usize)) else { continue };
                // (read-only initialized COMDAT data: not code, not uninitialized, not writable)
                if sec.flags & (CODE | UNINITIALIZED | 0x8000_0000) != 0 || sec.flags & INITIALIZED == 0 || sec.flags & COMDAT == 0 || !sec.relocations.is_empty() {
                    continue;
                }
                // (the datum is the whole section: its one data symbol, at offset 0)
                if sym.value != 0 || parsed.symbols.values().any(|o| o.section == sym.section && o.kind == 0 && !o.name.starts_with('.') && !o.name.starts_with('$') && o.name != sym.name) {
                    continue;
                }
                let Some(&rva) = data_names.get(&sym.name) else { continue };
                let Some((kept_len, kept_bytes, kept_sym, kept_src)) = ro_parts.get(&rva) else { continue };
                let len = sec.size as usize;
                if *kept_len != len || sec.data.get(..len) != Some(kept_bytes.as_slice()) {
                    continue;
                }
                let source = copy_of
                    .iter()
                    .find(|(_, c)| *c == src)
                    .and_then(|(r, _)| functions.get(r))
                    .map_or_else(|| src.to_string_lossy().into_owned(), |f| f.source.clone());
                let e = native_folds.entry(sym.name.clone()).or_insert_with(|| (rva, len, Vec::new(), kept_sym.clone(), kept_src.clone()));
                if e.0 == rva && e.1 == len && !e.2.contains(&source) {
                    e.2.push(source);
                }
            }
        }
        // (one row a symbol: its sources, tree-relative, comma-separated)
        for (name, (rva, len, sources, kept_sym, kept_src)) in native_folds {
            let mut sources: Vec<String> = sources.iter().map(|p| Path::new(p).strip_prefix(&root).map_or_else(|_| p.clone(), |r| r.to_string_lossy().into_owned())).collect();
            sources.sort();
            placed_data_syms.insert(name.clone(), rva);
            data_folds.push((rva, len, name, sources.join(","), kept_sym, kept_src));
        }
    }
    let placed_data_syms_set: HashSet<String> = placed_data_syms.keys().cloned().collect();
    let mut folded = 0usize;
    let mut icf_folded_code = 0usize;
    // each source's own functions (the names the placed ones go by)
    let mut own_names: HashMap<PathBuf, HashSet<String>> = HashMap::new();
    for (r, c) in &copy_of {
        let Some(f) = functions.get(r) else { continue };
        let set = own_names.entry(c.clone()).or_default();
        set.insert(format!("FUN_{:08x}", r + BASE));
        set.extend(f.symbol.clone());
        set.extend(address_names.get(r).cloned());
    }
    let mut moved_code = 0usize;
    let (rdata_full_lo, native_rdata_lo, native_rdata_hi) = image
        .sections
        .iter()
        .find(|x| x.name == ".rdata")
        .map(|s| (s.va, s.va + rdata_skip(pe), s.va + s.rsize.min(s.vsize)))
        .unwrap_or((0, 0, 0));
    let mut native_rdata_homes: HashMap<String, i64> = HashMap::new();
    // native objects' read-only data after the replica (only /GL data can be laid at retail's addresses)
    for (src, obj) in &compiled {
        if !native.contains(src) {
            continue;
        }
        let mut bytes = fs::read(obj).unwrap();
        if splice_data {
            bytes = unit_init::strip_native_crt_inits(&bytes);
            bytes = externalize_shared_section_symbols(&bytes, &placed_data_syms_set);
        }
        let parsed = lift_rs::tools::shell::coff::read_coff(&bytes);
        let own = own_names.get(src);
        let src_stem: Option<String> = copy_of
            .iter()
            .find(|(_, c)| *c == src)
            .and_then(|(r, _)| functions.get(r))
            .and_then(|f| Path::new(&f.source).file_stem())
            .map(|st| st.to_string_lossy().to_string());
        let has_pragma_opt = fs::read_to_string(src).is_ok_and(|t| t.contains("#pragma optimize"));
        // (an object of a prebuilt library's record: retail linked it native, its literals fold into the low copy)
        let prebuilt_object = copy_of.iter().any(|(r, c)| c == src && prebuilt_rvas.contains(r));
        let src_float_loads: HashMap<i64, (usize, bool)> = if splice_data {
            let src_extents: HashMap<i64, i64> = copy_of
                .iter()
                .filter(|(_, c)| *c == src)
                .filter_map(|(&r, _)| extents.get(&r).map(|&sz| (r, sz)))
                .collect();
            retail_float_loads(pe, &src_extents)
        } else {
            HashMap::new()
        };
        // (one compiler id for every native object, 6130 C++: each other version among the inputs was a Rich header
        // entry, and one entry more than 17 ends the PE headers past 0x400 and moves .rdata 0x200; the code is the
        // same, only the object's tool stamp changes)
        if let Some(k) = parsed.symbols.iter().find(|(_, s)| s.name == "@comp.id").map(|(&k, _)| k) {
            let table = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
            let o = table + 18 * k;
            bytes[o + 8..o + 12].copy_from_slice(&((110u32 << 16) | 6130).to_le_bytes());
        }
        let mut nrdata_targets: indexmap::IndexMap<String, String> = indexmap::IndexMap::new();
        let mut icf_cand_secs: BTreeMap<usize, Vec<(usize, String, String)>> = BTreeMap::new();
        let mut gl_owned_secs: BTreeSet<usize> = BTreeSet::new();
        for (&number, section) in &parsed.sections {
            if section.flags & 0x800 != 0 {
                continue;
            }
            // a literal retail has a home for: the COMDAT goes and its name is defined there (the linker folded
            // retail's copies into one: 0x43c710's 0.8f is 0x82022510, not a copy of its own after the image)
            if section.flags & COMDAT != 0 && (!strict || splice_data) {
                let real = parsed.symbols.values().find(|s| s.section == number as i16 && s.name.starts_with("__real@")).map(|s| s.name.clone());
                if let Some(ref name) = real {
                    let hex = &name["__real@".len()..];
                    let byte_len = (hex.len() / 2) as i64;
                    let want_double = hex.len() == 16;
                    let unique_src_home = if splice_data && (hex.len() == 8 || hex.len() == 16) {
                        let mut matches = src_float_loads
                            .iter()
                            .filter(|(&a, &(_, is_dbl))| {
                                is_dbl == want_double
                                    && a >= rdata_full_lo
                                    && a + byte_len <= native_rdata_hi
                                    && verify_real_at(pe, a, hex)
                            })
                            .map(|(&a, _)| a);
                        let first = matches.next();
                        if matches.next().is_none() {
                            first.filter(|&a| a >= native_rdata_lo)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(rva) = unique_src_home {
                        let target = format!("__wpl_nrdata_{rva:x}");
                        let mut targets = indexmap::IndexMap::new();
                        targets.insert(name.clone(), target.clone());
                        native_rdata_homes.insert(target, rva);
                        bytes = lift_rs::tools::shell::coff::externalize(&bytes, &targets).unwrap_or(bytes);
                        folded += 1;
                        continue;
                    } else if real_home(name).is_some() {
                        let mut targets = indexmap::IndexMap::new();
                        let prefix = if prebuilt_object { "__wpl_rlow_" } else { "__wpl_real_" };
                        targets.insert(name.clone(), format!("{prefix}{hex}"));
                        bytes = lift_rs::tools::shell::coff::externalize(&bytes, &targets).unwrap_or(bytes);
                        folded += 1;
                        continue;
                    }
                }
            }
            if section.flags & COMDAT != 0 && splice_data {
                if let Some(str_sym) = parsed.symbols.values().find(|s| s.section == number as i16 && s.name.starts_with("??_C@")).map(|s| s.name.clone()) {
                    let home_opt = data_names
                        .get(&str_sym)
                        .copied()
                        .and_then(|a| verify_string_at(pe, a, &str_sym, &section.data).map(|l| (a, l)))
                        .or_else(|| {
                            copied
                                .iter()
                                .find(|(_, c)| *c == src)
                                .and_then(|(s, _)| prepared_sources.get(s))
                                .and_then(|ps| ps.strings.iter().find_map(|&(a, _)| verify_string_at(pe, a, &str_sym, &section.data).map(|l| (a, l))))
                        });
                    if let Some((home, len)) = home_opt {
                        let mut targets = indexmap::IndexMap::new();
                        targets.insert(str_sym.clone(), str_sym.clone());
                        bytes = lift_rs::tools::shell::coff::externalize(&bytes, &targets).unwrap_or(bytes);
                        string_addresses.push((home, len));
                        unit_seh_strings.push((str_sym, home, len));
                        folded += 1;
                        continue;
                    }
                }
            }
            if splice_data
                && (section.name == ".rdata" || section.name == ".wpld")
                && section.relocations.iter().all(|&(_, _, rtyp)| rtyp == 0x12)
                && !parsed.sections.values().any(|s| {
                    s.relocations.iter().any(|&(_, si, rtyp)| {
                        rtyp != 0x12
                            && parsed
                                .symbols
                                .get(&(si as usize))
                                .is_some_and(|rs| rs.section == number as i16 && rs.name.starts_with('.'))
                    })
                })
            {
                let mut by_val: BTreeMap<u32, Vec<&str>> = BTreeMap::new();
                let mut skip_sec = false;
                for sym in parsed.symbols.values() {
                    if sym.section == number as i16 && sym.kind == 0 && !sym.name.starts_with('.') && !sym.name.starts_with('$') {
                        if sym.name.starts_with("__real@") || sym.name.starts_with("??_C@") || sym.name.starts_with("??_7") {
                            skip_sec = true;
                            break;
                        }
                        by_val.entry(sym.value).or_default().push(sym.name.as_str());
                    }
                }
                if !skip_sec && !by_val.is_empty() {
                    let distinct_vals: Vec<u32> = by_val.keys().copied().collect();
                    let mut sec_pairs: Vec<(String, i64)> = Vec::new();
                    let mut all_ok = true;
                    for (vi, &val) in distinct_vals.iter().enumerate() {
                        let start_off = val as usize;
                        let end_off = distinct_vals.get(vi + 1).copied().unwrap_or(section.size) as usize;
                        if end_off <= start_off || end_off > section.data.len() {
                            all_ok = false;
                            break;
                        }
                        let syms_here = &by_val[&val];
                        let rva_opt = syms_here.iter().find_map(|sn| {
                            if let Some(ref st) = src_stem {
                                if owners_of_sym.get(*sn).is_some_and(|stems| stems.len() == 1 && stems.contains(st)) {
                                    if let Some(&a) = data_names.get(*sn) {
                                        return Some(a);
                                    }
                                }
                            }
                            dat_symbol_rva(sn)
                        });
                        let Some(rva) = rva_opt.filter(|&a| native_rdata_lo <= a && a < native_rdata_hi) else {
                            all_ok = false;
                            break;
                        };
                        let raw_len = end_off - start_off;
                        let exact_ok = rva + (raw_len as i64) <= native_rdata_hi
                            && section.data[start_off..end_off] == pe[rva as usize..rva as usize + raw_len];
                        let trim_ok = !exact_ok && {
                            let mut trim_len = raw_len;
                            while trim_len > 4 && raw_len - trim_len < 15 && section.data[start_off + trim_len - 1] == 0 {
                                trim_len -= 1;
                            }
                            trim_len < raw_len
                                && rva + (trim_len as i64) <= native_rdata_hi
                                && section.data[start_off..start_off + trim_len] == pe[rva as usize..rva as usize + trim_len]
                        };
                        if !exact_ok && !trim_ok {
                            all_ok = false;
                            break;
                        }
                        for sn in syms_here {
                            sec_pairs.push(((*sn).to_string(), rva));
                        }
                    }
                    if all_ok {
                        for (sn, rva) in sec_pairs {
                            let target = format!("__wpl_nrdata_{rva:x}");
                            nrdata_targets.insert(sn, target.clone());
                            native_rdata_homes.insert(target, rva);
                        }
                        folded += 1;
                        continue;
                    }
                }
            }
            if section.name == ".rdata" {
                bytes = lift_rs::tools::shell::coff::rename_section(&bytes, number, ".wpld");
            } else if splice_data && section.name == ".data" {
                bytes = lift_rs::tools::shell::coff::rename_section(&bytes, number, ".wplw");
            } else if splice_data && section.name == ".bss" {
                bytes = lift_rs::tools::shell::coff::rename_section(&bytes, number, ".wplb");
            }
            // a function of another program function's (a static or inline copy a source carries, png_crc_finish in
            // 0x5dce20's) is not placed: in .text it came after .text's end and moved BINK and .data by 64 KB. Under
            // strict /OPT:NOICF, fold non-owned weak .text COMDATs in #pragma optimize("", off) objects whose retail/ICF
            // address is placed by another unit into that unit's placed symbol (hkDisplayCapsule.cpp), and fold
            // compiler-synthesized deleting-dtor COMDATs (??_G / ??_E) called directly by CODE into their retail homes.
            if section.name == ".text" && section.flags & COMDAT != 0 {
                let syms: Vec<(usize, &str)> = parsed
                    .symbols
                    .iter()
                    .filter(|(_, s)| s.section == number as i16 && s.storage == 2 && s.kind & 0x20 != 0)
                    .map(|(&idx, s)| (idx, s.name.as_str()))
                    .collect();
                let funclet = syms.iter().any(|(_, n)| n.starts_with("?catch$") || n.starts_with("?dtor$") || n.starts_with("__unwind") || n.starts_with('$'));
                if !syms.is_empty() && !funclet && !syms.iter().any(|(_, n)| own.is_some_and(|o| o.contains(*n))) {
                    // (a /GL unit's `// @address` function: every native copy goes, used here or not. The XDK compiler
                    // gives a native object a COMDAT of each inline it uses, even one it inlined everywhere, and the
                    // link keeps a native COMDAT over the /GL owner's copy: hkMath::sqrtInverse 0x242920, whose 1.0f
                    // retail keeps in the /GL pool, came from hkSphereSphereAgent.obj. A native owner's likewise: the
                    // link keeps the first native copy, hkMultiSphereAgent.obj's ??0hkMotionState@@QAA@ABV0@@Z over
                    // its owner hkTransformAgent.obj's at 0x635a90)
                    let gl_owned: Option<Vec<i64>> = if strict {
                        syms.iter().map(|(_, n)| {
                            placed_by_symbol.get(*n).copied().filter(|rva| copy_of.get(rva).is_some_and(|c| c != src))
                        }).collect()
                    } else {
                        None
                    };
                    if !strict {
                        bytes = lift_rs::tools::shell::coff::rename_section(&bytes, number, ".wplt");
                        moved_code += 1;
                    } else if let Some(rvas) = gl_owned {
                        // (its references bind to the placed function through `__wpl_icf_<rva>`: the owner may define
                        // it by another name, FUN_821c1260 for ?set@hkSimdReal@@QAAXABM@Z, and an alternate name by the
                        // real name would count as a placed alternate)
                        let mapped: Vec<(usize, String, String)> = syms.iter().zip(&rvas).map(|(&(idx, n), rva)| (idx, n.to_string(), format!("__wpl_icf_{rva:x}"))).collect();
                        gl_owner_folds.extend(syms.iter().zip(rvas).map(|(&(_, n), rva)| (n.to_string(), rva)));
                        gl_owned_secs.insert(number);
                        icf_cand_secs.insert(number, mapped);
                    } else if has_pragma_opt && syms.iter().all(|(_, n)| {
                        function_names
                            .get(*n)
                            .is_some_and(|rva| placed_map.contains_key(rva) && copy_of.get(rva) != Some(src))
                    }) {
                        let mapped: Vec<(usize, String, String)> = syms
                            .into_iter()
                            .map(|(idx, n)| {
                                let rva = function_names[n];
                                (idx, n.to_string(), format!("__wpl_icf_{rva:x}"))
                            })
                            .collect();
                        icf_cand_secs.insert(number, mapped);
                    } else if syms.iter().all(|(_, n)| {
                        (n.starts_with("??_G") || n.starts_with("??_E"))
                            && function_names.get(*n).is_some_and(|rva| copy_of.get(rva) != Some(src))
                    }) {
                        let mapped: Vec<(usize, String, String)> = syms
                            .into_iter()
                            .map(|(idx, n)| {
                                let rva = function_names[n];
                                (idx, n.to_string(), format!("__wpl_icf_{rva:x}"))
                            })
                            .collect();
                        icf_cand_secs.insert(number, mapped);
                    }
                }
            }
        }
        if !nrdata_targets.is_empty() {
            bytes = lift_rs::tools::shell::coff::externalize(&bytes, &nrdata_targets).unwrap_or(bytes);
        }
        if !icf_cand_secs.is_empty() {
            let reparsed = lift_rs::tools::shell::coff::read_coff(&bytes);
            let comdat_info = lift_rs::tools::shell::coff::section_comdat_info(&bytes);
            let mut cand_and_assoc: BTreeSet<usize> = icf_cand_secs.keys().copied().collect();
            loop {
                let mut added = false;
                for (&sec_n, &(sel, assoc)) in &comdat_info {
                    if sel == 5 && cand_and_assoc.contains(&(assoc as usize)) && cand_and_assoc.insert(sec_n) {
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
            let live_ref_syms: HashSet<u32> = reparsed
                .sections
                .iter()
                .filter(|(n, s)| !cand_and_assoc.contains(n) && s.flags & 0x800 == 0 && s.flags & CODE != 0)
                .flat_map(|(_, s)| {
                    s.relocations
                        .iter()
                        .filter(|(_, _, kind)| *kind != lift_rs::tools::shell::coff::PAIR)
                        .map(|(_, idx, _)| *idx)
                })
                .collect();
            let mut live_targets = indexmap::IndexMap::new();
            let mut live_secs: BTreeSet<usize> = BTreeSet::new();
            for (&sec_n, syms) in &icf_cand_secs {
                let mut any_live = false;
                for (idx, sym, target) in syms {
                    if live_ref_syms.contains(&(*idx as u32)) || gl_owned_secs.contains(&sec_n) {
                        live_targets.insert(sym.clone(), target.clone());
                        any_live = true;
                    }
                }
                if any_live {
                    live_secs.insert(sec_n);
                }
            }
            if !live_targets.is_empty() {
                let mut all_drop = live_secs.clone();
                loop {
                    let mut added = false;
                    for (&sec_n, &(sel, assoc)) in &comdat_info {
                        if sel == 5 && all_drop.contains(&(assoc as usize)) && all_drop.insert(sec_n) {
                            added = true;
                        }
                    }
                    if !added {
                        break;
                    }
                }
                let opt = u16::from_le_bytes(bytes[16..18].try_into().unwrap()) as usize;
                for &sec_n in &all_drop {
                    let o = 20 + opt + 40 * (sec_n - 1);
                    bytes[o + 32..o + 34].copy_from_slice(&0u16.to_le_bytes());
                }
                let assoc_drop: Vec<usize> = all_drop.into_iter().filter(|n| !live_secs.contains(n)).collect();
                if !assoc_drop.is_empty() {
                    bytes = lift_rs::tools::shell::coff::remove_numbered(&bytes, &assoc_drop);
                }
                icf_folded_code += live_targets.len();
                bytes = lift_rs::tools::shell::coff::externalize(&bytes, &live_targets).unwrap_or(bytes);
            }
        }
        let moved = work.join("objs").join(obj.file_name().unwrap());
        fs::create_dir_all(work.join("objs")).unwrap();
        fs::write(&moved, bytes).unwrap();
        if let Some(o) = objects.iter_mut().find(|o| *o == obj) {
            *o = moved;
        }
    }
    eprintln!("{} sources compiled ({moved_code} functions of other program functions' moved after .text, {folded} native literals + {icf_folded_code} native ICF COMDATs folded into retail's homes)", objects.len());
    // (one line a function: its /GL owner's address, its name, and how many native objects had a copy)
    {
        let mut copies: BTreeMap<(i64, &str), usize> = BTreeMap::new();
        for (name, rva) in &gl_owner_folds {
            *copies.entry((*rva, name.as_str())).or_default() += 1;
        }
        for ((rva, name), n) in &copies {
            let kind = if copy_of.get(rva).is_some_and(|c| native.contains(c)) { "native owner" } else { "/GL owner" };
            eprintln!("{kind}: {name} at {:#x}: native COMDAT copies dropped: {n}", rva + BASE);
        }
    }

    // retail's .rdata constants the record-backed functions load, recreated by a /GL unit (replica_source)
    let mut placed: Vec<(i64, String)> = functions
        .iter()
        .filter(|(r, f)| f.record && extents.contains_key(r) && f.symbol.is_some() && !funclets.contains_key(r) && !native_seh_funclets.contains_key(r))
        .map(|(&r, f)| (r, f.symbol.clone().unwrap()))
        .collect();
    if !unit_inits_placed.is_empty() {
        for &(rva, ref sym_name, sz) in &unit_inits_placed {
            extents.entry(rva).or_insert(sz);
            placed.retain(|(r, _)| *r != rva);
            placed.push((rva, sym_name.clone()));
        }
        placed.sort_by_key(|&(r, _)| r);
    }
    // where a placed function's code begins: at its exception-handling prefix (handler word, scope table or
    // FuncInfo word) when retail's has one, which the compiler emits at the start of the function's section (0x58a470)
    let handlers: Vec<u32> = {
        let stubs = ltcg.project.import_stubs().unwrap_or_default();
        ["__C_specific_handler", "__CxxFrameHandler"].iter().filter_map(|n| stubs.get(*n)).map(|a| (a + BASE) as u32).collect()
    };
    let noprefix: HashSet<i64> = std::env::var("WPL_NOPREFIX").unwrap_or_default().split(',').filter_map(|r| i64::from_str_radix(r.trim(), 16).ok()).collect();
    let begin: HashMap<i64, i64> = placed
        .iter()
        .map(|(r, _)| {
            let word = pe.get((r - 8) as usize..(r - 4) as usize).map(|w| u32::from_be_bytes(w.try_into().unwrap()));
            // (C++ exception handling: the second word points at a FuncInfo, magic 0x1993052x; the handler is the
            // statically linked __CxxFrameHandler, 0x6f60e0)
            let at = |a: i64| pe.get(a as usize..a as usize + 4).map(|w| u32::from_be_bytes(w.try_into().unwrap()) as i64);
            let funcinfo = at(r - 4).map(|p| p - BASE).filter(|&p| p > 0).and_then(|p| at(p)).is_some_and(|m| m >> 4 == 0x0199_3052);
            // (WPL_NOPREFIX: compiled without the prefix retail's copy has, measured by a first link: it starts at its symbol)
            let compiled_without = noprefix.contains(r);
            (*r, if (word.is_some_and(|w| handlers.contains(&w)) || funcinfo) && !compiled_without { r - 8 } else { *r })
        })
        .collect();
    // where a placed function's code ends: past its funclets
    let mut reach: HashMap<i64, i64> = placed.iter().map(|(r, _)| (*r, r + extents[r])).collect();
    for (&f, p) in &funclets {
        if let (Some(e), Some(n)) = (reach.get_mut(p), extents.get(&f).copied().or_else(|| records[&f]["size"].as_i64())) {
            *e = (*e).max(f + n);
        }
    }
    let retail_pdata_lens: HashMap<i64, i64> = image
        .sections
        .iter()
        .find(|s| s.name == ".pdata")
        .map(|s| {
            let (a, n) = (s.va as usize, s.vsize.min(s.rsize) as usize);
            (0..n / 8)
                .filter_map(|k| {
                    let e = a + 8 * k;
                    let b = u32::from_be_bytes(pe.get(e..e + 4)?.try_into().ok()?) as i64 - BASE;
                    let packed = u32::from_be_bytes(pe.get(e + 4..e + 8)?.try_into().ok()?);
                    (b > 0).then_some((b, (((packed >> 8) & 0x3f_ffff) * 4) as i64))
                })
                .collect()
        })
        .unwrap_or_default();
    let mut seh_funclets: Vec<i64> = Vec::new();
    if let Some(c_seh) = ltcg.project.import_stubs().unwrap_or_default().get("__C_specific_handler").map(|a| (a + BASE) as u32) {
        let pe_u32 = |off: i64| -> Option<u32> {
            (off >= 0).then(|| pe.get(off as usize..off as usize + 4))?.map(|w| u32::from_be_bytes(w.try_into().unwrap()))
        };
        for (r, _) in &placed {
            if begin.get(r) != Some(&(r - 8)) || pe_u32(r - 8) != Some(c_seh) {
                continue;
            }
            let Some(scope_va) = pe_u32(r - 4).map(|v| v as i64) else { continue };
            let scope_rva = scope_va - BASE;
            let Some(cnt) = pe_u32(scope_rva).filter(|&c| (1..=64).contains(&c)) else { continue };
            for i in 0..cnt as i64 {
                let Some(h_va) = pe_u32(scope_rva + 4 + 16 * i + 8).map(|v| v as i64) else { continue };
                let h_rva = h_va - BASE;
                if h_rva > *r && h_rva - *r < 0x4000 {
                    if let Some(h_sz) = extents.get(&h_rva).copied().or_else(|| retail_pdata_lens.get(&h_rva).copied()) {
                        if let Some(e) = reach.get_mut(r) {
                            *e = (*e).max(h_rva + h_sz);
                        }
                        seh_funclets.push(h_rva);
                    }
                }
            }
        }
    }
    let rdata = image.sections.iter().find(|x| x.name == ".rdata").unwrap();
    let (rdata_start, rdata_end) = (rdata.va + rdata_skip(pe), rdata.va + rdata.rsize.min(rdata.vsize));
    let mut constants: BTreeMap<i64, (u32, char)> = BTreeMap::new();
    for (rva, _) in &placed {
        scan_constants(pe, *rva, extents[rva], &mut constants);
    }
    let mut spans: BTreeMap<i64, i64> = BTreeMap::new();
    // the replica datums a unit constant reads by value (`wpl_v_<address>`), and whether as a double
    let value_accessors: BTreeMap<i64, bool> = redirected.iter().filter(|(_, _, k, _)| *k == 'v').map(|(_, a, _, n)| (*a, *n == 8)).collect();
    let address_aliases: HashSet<i64> = redirected.iter().filter(|(_, _, k, _)| matches!(*k, 'r' | 'R')).map(|(_, a, _, _)| *a).collect();
    let owned_array_addresses: HashSet<i64> = owned_array_views.values().flatten().map(|(a, _)| *a).collect();
    for (_, a, k, n) in &redirected {
        // (an aggregate or accessor datum stays one when another source redirects a literal of its value there)
        if spans.contains_key(a) && !matches!(*k, 'a' | 'r' | 'R') {
            continue;
        }
        let k = if *k == 'v' { if *n == 8 { &'d' } else { &'f' } } else if matches!(*k, 'r' | 'R') { &'a' } else { k };
        constants.insert(*a, (*n, *k));
        if *k == 'a' {
            spans.insert(*a, *n as i64);
        }
    }
    // An explicit scalar view can name a word otherwise held only in filler.
    // Keep its original bytes address-only; do not make a new literal home or
    // split a represented aggregate to introduce the independent read identity.
    for alias in &scalar_aliases {
        if !constants.contains_key(&alias.address)
            && spans.range(..=alias.address).next_back().is_none_or(|(&a, &n)| a + n <= alias.address)
        {
            constants.insert(alias.address, (4, 'a'));
            spans.insert(alias.address, 4);
        }
    }
    constants.retain(|&a, &mut (n, _)| rdata_start <= a && a + n as i64 <= rdata_end);

    // a probe link: the names the program leaves undefined
    let probe_objects: Vec<String> = objects.iter().map(|o| windows(o)).collect();
    // (the speculative final link's cache entry, and the files that exist before the probe: the rest of the final
    // link's files are written from the probe's results)
    let spec_entry = spec_key(&probe_objects, &placed, &raw_unit_rdata, &placed_data_syms, &work, &root);
    let probed: HashSet<PathBuf> = objects.iter().cloned().collect();
    let mut probe = vec!["/NOLOGO", "/LTCG", "/DLL", "/NOENTRY", "/NODEFAULTLIB", "/FORCE:UNRESOLVED", "/FORCE:MULTIPLE", "/OPT:NOREF", "/OUT:probe.pe", "/MAP:probe.map"]
        .into_iter()
        .map(String::from)
        .collect::<Vec<String>>();
    probe.extend(probe_objects);
    // (the link libraries too, WPL_LINK_LIBS: a function the XDK libraries define, WPL_LIB_FUNCS, is defined here)
    if let Ok(v) = std::env::var("WPL_LINK_LIBS") {
        probe.extend(v.split(',').filter(|l| !l.is_empty()).map(|l| windows(Path::new(l))));
    }
    // the final link's exports: they root functions (inline members) the probe would otherwise drop (0x108278).
    // Both names of each placed function; an export of a name no object defines is fatal even under /FORCE, so
    // those are dropped and the probe linked again
    let mut exports: Vec<String> = placed.iter().map(|(_, s)| s.clone()).collect();
    exports.extend(placed.iter().filter_map(|(r, s)| address_names.get(r).filter(|n| *n != s).cloned()));
    // (C names from LINK, decorated ones from the export file: `probe.exp : error LNK2001: ... "..." (?name@...)`)
    let undefined_export = regex::Regex::new(r#"(?m)^(?:LINK|\S+\.exp) : error LNK2001: unresolved external symbol (?:"[^"]*" \((\S+)\)|(\S+))\s*$"#).unwrap();
    let mut probe_log = String::new();
    // (a layout re-exec links the same objects: the probe's outputs stand, WPL_REUSE_PROBE; only when the objects and
    // exports are those the probe linked, by name and size: an inherited flag once reused a probe of another program,
    // FUN_823be590 unresolved in the whole program)
    let probe_key: String = {
        let mut k: Vec<String> = probe.iter().chain(exports.iter()).cloned().collect();
        for o in &objects {
            k.push(format!("{}\t{}", o.display(), fs::metadata(o).map(|m| m.len()).unwrap_or(0)));
        }
        k.join("\n")
    };
    let reuse = std::env::var("WPL_REUSE_PROBE").is_ok()
        && work.join("probe.map").exists()
        && work.join("probe.log").exists()
        && fs::read_to_string(work.join("probe.key")).is_ok_and(|k| k == probe_key);
    if reuse {
        probe_log = fs::read_to_string(work.join("probe.log")).unwrap_or_default();
    }
    // the final link of the last run of these objects, while the probe runs (a reused probe takes no time)
    let has_placed_init_dtor = placed
        .iter()
        .any(|(r, s)| s.starts_with("??__") || address_names.get(r).is_some_and(|n| n.starts_with("??__")));
    let speculation = if spec_enabled() && !reuse { speculate(&sh, &work, &root, &spec_entry, !splice_holes.sparse_overlays.is_empty() || has_placed_init_dtor) } else { None };
    for _ in 0..(if reuse { 0 } else { 3 }) {
        let _ = fs::remove_file(work.join("probe.map"));
        let mut arguments = probe.clone();
        arguments.extend(exports.iter().map(|n| format!("/EXPORT:{n}")));
        probe_log = link(&sh, &work, "probe.rsp", &arguments);
        let missing: HashSet<String> = undefined_export.captures_iter(&probe_log).map(|m| m.get(1).or(m.get(2)).unwrap().as_str().to_string()).collect();
        if missing.is_empty() || work.join("probe.map").exists() && !probe_log.contains("LNK1120") {
            break;
        }
        exports.retain(|n| !missing.contains(n));
    }
    fs::write(work.join("probe.log"), &probe_log).unwrap();
    fs::write(work.join("probe.key"), &probe_key).unwrap();
    // names two sources define (each carried by one for itself): one definition each, through a re-exec that
    // deduplicates exactly these (LTCG ends a link with such a pair in a fatal duplicate COMDAT, LNK1179)
    // (a seeded run computes the private classes again, once: the seed's table predates the sources recorded or
    // drafted since, 0x3eaca0's c_network_session_membership kept the shared name and another layout's inline member)
    let recheck = std::env::var("WPL_PRIVATE").is_ok() && std::env::var("WPL_DEDUP").is_ok() && std::env::var("WPL_PRIVATE_FRESH").is_err() && std::env::var("WPL_PRIVATE_TRY").is_err();
    if std::env::var("WPL_DEDUP").is_err() || std::env::var("WPL_PRIVATE").is_err() || recheck {
        let twice = regex::Regex::new(r#"(?m)^\S+\.obj : (?:warning LNK4006|error LNK2005): (?:"[^"]*" \((\S+)\)|(\S+)) already defined"#).unwrap();
        let mut names: Vec<String> = match std::env::var("WPL_DEDUP") {
            Ok(v) => v.split(' ').filter(|n| !n.is_empty()).map(String::from).collect(),
            Err(_) => twice
                .captures_iter(&probe_log)
                .map(|m| m.get(1).or(m.get(2)).unwrap().as_str().to_string())
                .filter(|n| !placed_data_syms.contains_key(n))
                .collect(),
        };
        names.sort();
        names.dedup();
        // classes with inline members that sources define differently: private to each source (WPL_PRIVATE), unless the
        // name is in a decorated name some other source links to (renaming would change that name)
        // classes with inline members that sources define differently: private to each source (WPL_PRIVATE: a file of
        // rva and class), unless a decorated name that source's object defines or references contains the class (the
        // rename would change it: c_flags is a parameter of some members, private only where none is)
        let private: Vec<String> = match std::env::var("WPL_PRIVATE") {
            Ok(_) if !recheck => Vec::new(),
            _ => {
                let mut bodies: HashMap<String, HashSet<String>> = HashMap::new();
                let mut defines: Vec<(i64, String, String)> = Vec::new();
                for (r, s, t) in &texts {
                    for (name, body) in inline_classes(t) {
                        bodies.entry(name.clone()).or_default().insert(body);
                        defines.push((*r, s.clone(), name));
                    }
                }
                // decorated names per object (stem): the probe's unresolved references and its map's definitions
                let mut by_object: HashMap<String, Vec<String>> = HashMap::new();
                let referenced = regex::Regex::new(r#"(?m)^(\S+)\.obj : \w+ LNK\d+: unresolved external symbol "[^"]*" \((\?\S+)\)"#).unwrap();
                for m in referenced.captures_iter(&probe_log) {
                    by_object.entry(m[1].to_string()).or_default().push(m[2].to_string());
                }
                for l in fs::read_to_string(work.join("probe.map")).unwrap_or_default().lines() {
                    let w: Vec<&str> = l.split_whitespace().collect();
                    if w.len() >= 4 && w[0].contains(':') && w[1].starts_with('?') {
                        if let Some(obj) = w.last().and_then(|o| o.strip_suffix(".obj")) {
                            by_object.entry(obj.to_string()).or_default().push(w[1].to_string());
                        }
                    }
                }
                let mentions = |d: &str, name: &str| ["@", "?", "V", "U", "$"].iter().any(|p| d.contains(&format!("{p}{name}@")));
                let mut pairs: Vec<String> = Vec::new();
                for (r, s, name) in defines {
                    if bodies[&name].len() < 2 {
                        continue;
                    }
                    let stem = Path::new(&s).file_stem().unwrap().to_string_lossy().to_string();
                    let names_of = by_object.get(&stem).into_iter().flatten().chain(address_names.get(&r));
                    if names_of.into_iter().any(|d| mentions(d, &name)) {
                        continue;
                    }
                    // nor a prototype this source declares with it among the parameters (a function another source
                    // defines: c_havok_component::align_constraint_positions_recursive takes a c_static_flags<64>)
                    let prototype = regex::Regex::new(&format!(r"\([^;{{}}()]*\b{}\b[^;{{}}()]*\)\s*(?:const\s*)?;", regex::escape(&name))).unwrap();
                    if texts.iter().find(|(q, _, _)| *q == r).is_some_and(|(_, _, t)| prototype.is_match(t)) {
                        continue;
                    }
                    pairs.push(format!("{r:x}\t{name}"));
                }
                pairs.sort();
                pairs.dedup();
                // (a seeded run: the seed's table plus the pairs it lacks, a source recorded or drafted since the seed's
                // cold run; none new, no relink)
                if recheck {
                    let had: Vec<String> = fs::read_to_string(std::env::var("WPL_PRIVATE").unwrap_or_default()).unwrap_or_default().lines().map(String::from).collect();
                    let new: Vec<String> = pairs.iter().filter(|p| !had.iter().any(|h| h.trim_start_matches('#') == p.as_str())).cloned().collect();
                    if new.is_empty() {
                        Vec::new()
                    } else {
                        eprintln!("{} classes newly defined differently by sources: {}", new.len(), new.iter().map(|p| p.replace('\t', ":")).collect::<Vec<_>>().join(" "));
                        let mut all = had;
                        all.extend(new);
                        all.sort();
                        all.dedup();
                        all
                    }
                } else {
                    pairs
                }
            }
        };
        if (!names.is_empty() && !recheck) || !private.is_empty() {
            eprintln!("{} names defined twice, {} classes defined differently by sources: linking again", names.len(), private.len());
            let private_path = work.join("private.tsv");
            fs::write(&private_path, private.iter().map(|p| format!("{p}\n")).collect::<String>()).unwrap();
            let private_path = private_path.to_string_lossy().into_owned();
            save_layout(&work, &[("WPL_DEDUP".to_string(), names.join(" ")), ("WPL_PRIVATE".to_string(), private_path.clone())]);
            reexec(std::process::Command::new(std::env::current_exe().unwrap())
                .env_remove("WPL_REUSE_PROBE")
                .env("WPL_DEDUP", names.join(" "))
                .env("WPL_PRIVATE", &private_path)
                .env("WPL_PRIVATE_FRESH", "1")
                .args(std::env::args().skip(1)));
        }
    }
    // strict: a probe link that made no map ended in a fatal error, most often two sources defining one decorated
    // name (LTCG's duplicate COMDAT, LNK1179), which the judge does not deduplicate (image-build.sh: WPL_DEDUP=).
    // Without the map no placed function gets the name its object defines, every one keeps its record's FUN_x, and
    // the final link reported only `unresolved external symbol FUN_82080000` (2026-11-15: a second
    // ?animation_task_submit@@ beside motor_tasks_common's; bipeds.cpp's inline body of objects.cpp's placed 0x1ba838).
    // Stop here with the probe's own error and the definitions it names, each line `wpl: ` (image-build.sh shows the
    // first three such lines of the log)
    if strict && !placed.is_empty() && !work.join("probe.map").exists() {
        let fatal: Vec<&str> = probe_log.lines().filter(|l| l.contains("fatal error LNK")).map(str::trim).collect();
        let duplicate_comdat = regex::Regex::new(r"duplicate COMDAT '([^']+)'").unwrap();
        let mut twice: Vec<String> = Vec::new();
        for f in &fatal {
            eprintln!("wpl: probe: {f}");
            if let Some(m) = duplicate_comdat.captures(f) {
                let name = format!("({})", &m[1]);
                for l in probe_log.lines().filter(|l| l.contains(&name) && l.contains("already defined")) {
                    eprintln!("wpl: probe: {}", l.trim());
                }
                twice.push(m[1].to_string());
            }
        }
        if let Some(s) = speculation {
            let _ = s.run.join();
        }
        if twice.is_empty() {
            fail("the probe link made no map (build/link/probe.log): no placed function would have its defined name");
        }
        fail(&format!("the probe link made no map (build/link/probe.log): two sources define {}; keep one definition", twice.join(", ")));
    }
    // a placed function's symbol as its object defines it: a record may name FUN_x where the source defines it
    // C++-decorated (?FUN_x@@...), which /ORDER and other sources' extern "C" references do not match (0x572058)
    let defined: HashSet<String> = fs::read_to_string(work.join("probe.map"))
        .unwrap_or_default()
        .lines()
        .filter_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            // (not a name an /alternatename resolves, listed as the "CIL library": /EXPORT does not follow it, 0x3ee228)
            (w.len() >= 3 && w[0].contains(':') && !l.contains("CIL library")).then(|| w[1].to_string())
        })
        .collect();
    // nor, in a native object (listed under its object), an /alternatename alias: the placed name is its target
    // (FUN_826fd778 for ??1THREAD_SAFE@@QAA@XZ, a Rockall source compiled native)
    let alias_of: HashMap<String, String> = {
        let pattern = regex::Regex::new(r#"/alternatename:([^=\s"]+)=([^\s"]+)"#).unwrap();
        fs::read_dir(work.join("srcs"))
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|e| fs::read_to_string(e.path()).ok())
            .flat_map(|t| pattern.captures_iter(&t).map(|c| (c[1].to_string(), c[2].to_string())).collect::<Vec<_>>())
            .collect()
    };
    let anon_ns_re = regex::Regex::new(r"@\?A0x[0-9a-fA-F]{8}@@").unwrap();
    for (r, s) in placed.iter_mut() {
        let reassigned = function_names.get(s.as_str()).is_some_and(|old_rva| old_rva != r);
        *s = preferred_placed_symbol(s, address_names.get(r).map(String::as_str), reassigned, &defined, &alias_of).to_string();
        if !defined.contains(s.as_str()) {
            if let Some(n) = address_names.get(r).filter(|n| defined.contains(n.as_str())) {
                *s = n.clone();
                continue;
            }
            if let Some(cand) = address_names.get(r).filter(|n| n.contains("@?A0x")).or_else(|| s.contains("@?A0x").then_some(s)) {
                let norm = anon_ns_re.replace_all(cand, "@?A0x________@@");
                let anon_matches: Vec<&String> = defined
                    .iter()
                    .filter(|d| d.contains("@?A0x") && anon_ns_re.replace_all(d, "@?A0x________@@") == norm)
                    .collect();
                if anon_matches.len() == 1 {
                    *s = anon_matches[0].clone();
                    continue;
                }
            }
            let prefix = format!("?{s}@");
            let decorated: Vec<&String> = defined.iter().filter(|d| d.starts_with(&prefix)).collect();
            if decorated.len() == 1 {
                *s = decorated[0].clone();
            }
        }
    }
    // a placed function no object defines, or one whose symbol another placed function shares (two records claiming
    // one name: the link keeps one definition): its retail bytes instead, so its slot moves nothing
    if !defined.is_empty() {
        let mut count: HashMap<String, usize> = HashMap::new();
        for (_, s) in &placed {
            *count.entry(s.clone()).or_default() += 1;
        }
        let before = placed.len();
        // (of a shared name, the lowest address keeps it, as the deduplication did)
        let mut lowest: HashMap<String, i64> = HashMap::new();
        for (r, s) in &placed {
            let e = lowest.entry(s.clone()).or_insert(*r);
            *e = (*e).min(*r);
        }
        placed.retain(|(r, s)| defined.contains(s.as_str()) && (count[s] == 1 || lowest[s] == *r));
        if placed.len() < before {
            eprintln!("{} placed functions left to retail's bytes (undefined, or a name two records claim)", before - placed.len());
        }
    }
    // the ICF folds (icf_folds.rs): a name a source's `// @address` puts at an rva another source's record places, a
    // name /ORDER does not place and the probe defines. The final link folds its body onto the placed function there
    // when their bytes are equal, and fails when they are not
    let icf_folds: Vec<icf_folds::Fold> = {
        let placed_at: HashMap<i64, &String> = placed.iter().map(|(r, s)| (*r, s)).collect();
        let placed_names: HashSet<&str> = placed.iter().map(|(_, s)| s.as_str()).chain(placed.iter().filter_map(|(r, _)| address_names.get(r).map(String::as_str))).collect();
        let mut by_name: BTreeMap<String, icf_folds::Fold> = BTreeMap::new();
        for s in &unique_sources {
            for (name, rva) in &prepared_sources[s].dirs {
                let (Some(kept), Some(owner), Some(&size)) = (placed_at.get(rva), functions.get(rva), extents.get(rva)) else { continue };
                if placed_names.contains(name.as_str()) || !defined.contains(name) {
                    continue;
                }
                let fold = icf_folds::Fold { name: name.clone(), rva: *rva, size, placed: (*kept).clone(), source: s.clone(), owner: owner.source.clone() };
                if let Some(other) = by_name.get(name).filter(|o| o.rva != *rva) {
                    fail(&format!("ICF fold: {name} is at {:#x} in {} and at {:#x} in {}", other.rva + BASE, other.source, rva + BASE, s));
                }
                by_name.entry(name.clone()).or_insert(fold);
            }
        }
        by_name.into_values().collect()
    };
    let placed_init_dtors: HashSet<String> = placed
        .iter()
        .map(|(_, s)| s)
        .filter(|s| s.starts_with("??__E") || s.starts_with("??__F"))
        .cloned()
        .collect();
    let unresolved: Vec<String> = {
        // C names bare; C++ names demangled in quotes, the decorated name after them in parentheses
        // (not the export file's: `probe.exp : error LNK2001` is a probe /EXPORT no object defines, an address name
        // nothing calls, which would be a placed alternate no caller needs: 461 of 1,108 at 130a30102)
        let re = regex::Regex::new(r#"unresolved external symbol (?:"[^"]*" \((\S+)\)|(\S+))"#).unwrap();
        let mut v: Vec<String> = probe_log
            .lines()
            .filter(|l| !l.split(" : ").next().is_some_and(|p| p.ends_with(".exp")))
            .filter_map(|l| re.captures(l))
            .map(|m| m.get(1).or(m.get(2)).unwrap().as_str().to_string())
            .collect();
        v.sort();
        v.dedup();
        v
    };
    let known = Known { names: &names, directives: directive_map.clone() };
    // the import thunks (__C_specific_handler, a structured-EH function's handler word)
    let import_stubs = ltcg.project.import_stubs().unwrap_or_default();
    // a record's own symbol (a record left to retail's bytes, WPL_RESIZED or WPL_EXCLUDE, is still called by it)
    let mut record_at: HashMap<String, i64> = records.iter().filter_map(|(&r, v)| v["symbol"].as_str().map(|s| (s.to_string(), r))).collect();
    // (and the names the sources' `// @address` lines give: a caller's source names its callee, ??0c_http_post_source)
    for s in &unique_sources {
        for (name, a) in &prepared_sources[s].dirs {
            record_at.entry(name.clone()).or_insert(*a);
        }
    }
    // (a record left to retail's bytes took its source's definitions along: 0x3c41f8's source defined 0x3c4130 too)
    for (r, _) in &resized {
        let text = records.get(r).and_then(|v| v["source"].as_str()).and_then(|s| fs::read_to_string(root.join(s)).ok()).unwrap_or_default();
        for (name, a) in directives(&text) {
            record_at.entry(name).or_insert(a);
        }
    }
    let anon_function_names: HashMap<String, Option<i64>> = {
        let mut m: HashMap<String, Option<i64>> = HashMap::new();
        for (fn_name, &rva) in &function_names {
            if fn_name.contains("@?A0x") {
                let norm = anon_ns_re.replace_all(fn_name, "@?A0x________@@").into_owned();
                let e = m.entry(norm).or_insert(Some(rva));
                if *e != Some(rva) {
                    *e = None;
                }
            }
        }
        m
    };
    let mut needed: BTreeMap<String, i64> = BTreeMap::new();
    let mut unaddressed: Vec<String> = Vec::new();
    let suffix_re = regex::Regex::new(r"(?:_wplr|_tu)[0-9a-f]+$").unwrap();
    for n in &unresolved {
        // the replica's accessors (it is not in the probe)
        // (and the imports the XDK import libraries define, WPL_LINK_LIBS)
        if n.starts_with("wpl_at_")
            || n.starts_with("wpl_sv_")
            || n.starts_with("wpl_v_")
            || n.starts_with("wpl_d_")
            || n.starts_with("__wpl_urd_")
            || n.starts_with("__wpl_rel_")
            || unit_rel_absolutes.iter().any(|(un, _)| un == n)
            || unit_seh_strings.iter().any(|(sn, _, _)| sn == n)
            || placed_data_syms.contains_key(n)
            || (n.starts_with("__imp_") && std::env::var("WPL_LINK_LIBS").is_ok())
        {
            continue;
        }
        // a caller's alias of a callee (callee directives) is the callee's name
        // (and a source's own name of a global it binds a reference to, DAT_x_wplr<rva>)
        // (and a translation unit's alias of a function a source declared differently, NAME_tu<rva>: tools/odin/tumerge)
        let callee = suffix_re.replace(&n.replace("_wplo", "").replace("_wplb", "").replace("_wpls", "").replace("_wpli@", "@"), "").into_owned();
        let a = n
            .strip_prefix("__wpl_icf_")
            .or_else(|| n.strip_prefix("__wpl_nrdata_"))
            .or_else(|| n.strip_prefix(lift_rs::tools::ltcg::opaque_calls::PREFIX))
            .and_then(|h| i64::from_str_radix(h, 16).ok())
            .or_else(|| native_rdata_homes.get(n.as_str()).copied())
            .or_else(|| named(&callee, &known))
            .or_else(|| record_at.get(callee.as_str()).copied())
            .or_else(|| data_names.get(n.as_str()).copied())
            .or_else(|| function_names.get(n.as_str()).copied())
            .or_else(|| {
                if n.contains("@?A0x") {
                    anon_function_names.get(anon_ns_re.replace_all(n, "@?A0x________@@").as_ref()).and_then(|&x| x)
                } else {
                    None
                }
            })
            .or_else(|| real_home(n))
            // (a datum a source owns, // @data: by its name, or its decorated name's first part)
            .or_else(|| owned_data.iter().find(|(_, d, _)| *d == callee || callee.strip_prefix('?').and_then(|c| c.split('@').next()) == Some(d.as_str())).map(|(a, _, _)| *a))
            .or_else(|| image.ladders().get(n).copied())
            .or_else(|| if n == "_tls_index" { image.tls_index() } else { None })
            .or_else(|| if n == "_fltused" { image.fltused() } else { None })
            .or_else(|| import_stubs.get(n).copied());
        match a {
            Some(a) => {
                needed.insert(n.clone(), a);
            }
            None => unaddressed.push(n.clone()),
        }
    }
    if !unaddressed.is_empty() {
        // (a unit checked alone, tu-check.sh, may call a function whose // @address directive lives in another tu/ unit)
        let mut tu_at: HashMap<String, i64> = HashMap::new();
        for lib in fs::read_dir(root.join("tu")).into_iter().flatten().flatten() {
            for f in fs::read_dir(lib.path()).into_iter().flatten().flatten() {
                if f.path().extension().is_some_and(|e| e == "cpp") {
                    if let Ok(t) = fs::read_to_string(f.path()) {
                        for (name, a) in directives(&t) {
                            tu_at.entry(name).or_insert(a);
                        }
                    }
                }
            }
        }
        let suffix_re = regex::Regex::new(r"(?:_wplr|_tu)[0-9a-f]+$").unwrap();
        unaddressed.retain(|n| {
            let callee = suffix_re.replace(&n.replace("_wplo", "").replace("_wplb", "").replace("_wpls", "").replace("_wpli@", "@"), "").into_owned();
            if let Some(&a) = tu_at.get(callee.as_str()) {
                needed.insert(n.clone(), a);
                false
            } else {
                true
            }
        });
    }
    if !unaddressed.is_empty() {
        // a private class a decorated name still carries (a cross-source reference the checks missed): that source keeps
        // the class's name, and the link runs again
        if let Ok(path) = std::env::var("WPL_PRIVATE") {
            // (the table's own entries, matched exactly: a decorated name spells a class ?AVname@ or Vname@, which a
            // word pattern read as "AVc_global_material_type", so the retry never let 0x10d6e0 keep its class)
            let bad: HashSet<String> = fs::read_to_string(&path)
                .unwrap_or_default()
                .lines()
                .filter(|l| l.split_once('\t').is_some_and(|(r, c)| unaddressed.iter().any(|n| n.contains(&format!("{c}_wpl{r}@")))))
                .map(String::from)
                .collect();
            let kept: Vec<String> = fs::read_to_string(&path).unwrap_or_default().lines().filter(|l| !bad.contains(*l)).map(String::from).collect();
            let tries: u32 = std::env::var("WPL_PRIVATE_TRY").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
            if !bad.is_empty() && tries < 3 {
                eprintln!("{} private classes still in decorated names: their sources keep the names", bad.len());
                // (the dropped pairs stay, commented out: a seeded run's recheck does not add them again)
                fs::write(&path, kept.iter().map(|l| format!("{l}\n")).chain(bad.iter().map(|l| format!("#{l}\n"))).collect::<String>()).unwrap();
                reexec(std::process::Command::new(std::env::current_exe().unwrap())
                    .env_remove("WPL_REUSE_PROBE")
                    .env("WPL_PRIVATE_TRY", (tries + 1).to_string())
                    .args(std::env::args().skip(1)));
            }
        }
        fail(&format!("no retail address for {} names: {:?}", unaddressed.len(), &unaddressed[..unaddressed.len().min(40)]));
    }
    // strict: each string literal LTCG minted for the sources (`??_C@...`, in the probe map) whose bytes retail holds at
    // exactly one of the addresses the sources' literals were found at is named at that address, as retail's linker
    // folded every object's copy of a literal into the one it kept: the source's literal, compiled as written, lands at
    // retail's address (no source rewritten)
    if strict {
        // (the name spells the literal: its length in bytes with the terminator, a hash, and its first 32 bytes mangled;
        // matched against the bytes at each address found, mangled the same way)
        let line = regex::Regex::new(r"(?m)^\s*[0-9a-f]{4}:[0-9a-f]{8}\s+(\?\?_C@_[01]([0-9]|[A-P]+@)[A-P]*@([^@\s]*)@\S*)\s").unwrap();
        let mangle = |b: &[u8]| -> String {
            let mut out = String::with_capacity(b.len() * 2);
            for &c in b {
                match c {
                    b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'$' => out.push(c as char),
                    0xe1..=0xfa => {
                        out.push('?');
                        out.push((c - 0xe1 + b'a') as char);
                    }
                    0xc1..=0xda => {
                        out.push('?');
                        out.push((c - 0xc1 + b'A') as char);
                    }
                    _ => match b",/\\:. \n\t'-".iter().position(|&x| x == c) {
                        Some(i) => {
                            out.push('?');
                            out.push((b'0' + i as u8) as char);
                        }
                        None => {
                            out.push_str("?$");
                            out.push((b'A' + (c >> 4)) as char);
                            out.push((b'A' + (c & 15)) as char);
                        }
                    },
                }
            }
            out
        };
        // (a wide literal's name spells its bytes little-endian, as cl mangles every target's wchar_t; retail holds
        // them big-endian: mangle the retail bytes with each pair swapped)
        let mangle_wide = |b: &[u8]| -> String {
            let swapped: Vec<u8> = b.chunks(2).flat_map(|p| if p.len() == 2 { vec![p[1], p[0]] } else { p.to_vec() }).collect();
            mangle(&swapped)
        };
        let mut candidates: Vec<(i64, i64)> = string_addresses.clone();
        candidates.sort();
        candidates.dedup();
        let candidates_mangled: Vec<(i64, i64, String, String)> = candidates
            .iter()
            .map(|&(a, n)| (a, n, mangle(&pe[a as usize..(a + n.min(32)) as usize]), mangle_wide(&pe[a as usize..(a + n.min(64)) as usize])))
            .collect();
        // (and the addresses the compiled functions' retail code loads: a literal the source spells through a macro,
        // zlib's ZLIB_VERSION in compress2, is no literal in its text)
        let reached_all: BTreeSet<i64> = {
            let mut seen: BTreeMap<i64, (u32, char)> = BTreeMap::new();
            for (r, _) in functions.iter().filter(|(_, f)| f.record) {
                if let Some(&n) = extents.get(r) {
                    scan_constants(pe, *r, n, &mut seen);
                    // (and the doubleword copies off a lis base: an 8-byte local array initialised from a wide
                    // literal, L"-->" in 0x4f68d8, is one ld/std)
                    scan_doubleword_loads(pe, *r, n, &mut seen);
                }
            }
            seen.into_keys().collect()
        };
        let (mut named_here, mut unplaced) = (0usize, 0usize);
        let mut seen: HashSet<String> = HashSet::new();
        let probe_map_text = fs::read_to_string(work.join("probe.map")).unwrap_or_default();
        for m in line.captures_iter(&probe_map_text) {
            let name = m[1].to_string();
            if !seen.insert(name.clone()) {
                continue;
            }
            // the length: a digit is 1..10, letters A-P are hex digits up to an `@`
            let len = match &m[2] {
                d if d.len() == 1 && d.as_bytes()[0].is_ascii_digit() => (d.as_bytes()[0] - b'0') as i64 + 1,
                h => h.trim_end_matches('@').bytes().fold(0i64, |v, c| v * 16 + (c - b'A') as i64),
            };
            let wide = m[1].starts_with("??_C@_1");
            let mangle_for = |b: &[u8]| if wide { mangle_wide(b) } else { mangle(b) };
            // (cl spells the first 32 characters of a literal: 32 bytes narrow, 64 bytes wide)
            let cap: i64 = if wide { 64 } else { 32 };
            let mut homes: Vec<i64> = candidates_mangled.iter().filter(|&&(_, n, ref mg, ref mgw)| n == len && (if wide { mgw } else { mg }) == &m[3]).map(|&(a, _, _, _)| a).collect();
            if homes.is_empty() {
                let wide = m[1].starts_with("??_C@_1");
                homes = reached_all
                    .iter()
                    .copied()
                    .filter(|&a| {
                        a >= 0 && len >= 1 && {
                            let (s, e) = (a as usize, (a + len) as usize);
                            e <= pe.len() && pe[e - 1] == 0 && (!wide || (e >= 2 && pe[e - 2] == 0)) && mangle_for(&pe[s..(a + len.min(cap)) as usize]) == m[3]
                        }
                    })
                    .collect();
            }
            // (several addresses of these first bytes and length: only when they hold the same literal)
            let mut homes: Vec<i64> = if homes.windows(2).all(|w| pe[w[0] as usize..(w[0] + len) as usize] == pe[w[1] as usize..(w[1] + len) as usize]) { homes } else { Vec::new() };
            if homes.len() != 1 {
                let base_str = &probe_map_text[m.get(1).unwrap().start()..m.get(3).unwrap().end() + 1];
                if let Some(&da) = data_names.get(name.as_str()).or_else(|| data_names.get(base_str)) {
                    let wide = name.starts_with("??_C@_1");
                    let (s, e) = (da as usize, (da + len) as usize);
                    if rdata_start <= da && da + len <= rdata_end && e <= pe.len() && pe[e - 1] == 0 && (!wide || (e >= 2 && pe[e - 2] == 0)) && mangle_for(&pe[s..(da + len.min(cap)) as usize]) == m[3] {
                        homes = vec![da];
                    }
                }
            }
            match homes.as_slice() {
                [a] => {
                    needed.entry(name).or_insert(*a);
                    named_here += 1;
                }
                _ => unplaced += 1,
            }
        }
        eprintln!("string literals: {named_here} named at retail's addresses, {unplaced} with no single retail home (left where the link puts them)");
        // the virtual function tables the units' classes make (`??_7class@@6B@`, COMDATs like literals): named at
        // retail's table where data-owners.tsv names it, so a constructor stores retail's address and
        // the unit's own copy folds into it; its entries are retail's (the tables' functions are checked as functions)
        let table = regex::Regex::new(r"(?m)^\s*[0-9a-f]{4}:[0-9a-f]{8}\s+(\?\?_7\S+)\s").unwrap();
        let mut tables = 0usize;
        for m in table.captures_iter(&probe_map_text) {
            if let Some(&a) = data_names.get(&m[1]) {
                if !needed.contains_key(&m[1]) {
                    needed.insert(m[1].to_string(), a);
                    tables += 1;
                }
            }
        }
        eprintln!("virtual function tables: {tables} named at retail's addresses");
    }
    if splice_data {
        for (sn, sa, _) in &unit_seh_strings {
            needed.entry(sn.clone()).or_insert(*sa);
        }
        for (rn, &ra) in &native_rdata_homes {
            needed.entry(rn.clone()).or_insert(ra);
        }
        for (name, &rva) in &gl_literal_homes {
            needed.insert(name.clone(), rva);
        }
        needed.retain(|n, _| !placed_data_syms.contains_key(n));
    }
    // every register save/restore entry: the final link's code generation can pick ones the probe's did not
    for (n, &a) in image.ladders() {
        needed.entry(n.clone()).or_insert(a);
    }
    // (a real link: retail's TLS directory by its real name, `_tls_used` (LIBCMT tlssup.obj,
    // .rdata$T), where retail's data directory 9 has it, so the linker points the directory at it as retail's did)
    if std::env::var("WPL_IMPORTS").is_ok() {
        let e = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
        let tls = u32::from_le_bytes(pe[e + 24 + 96 + 8 * 9..e + 24 + 96 + 8 * 9 + 4].try_into().unwrap()) as i64;
        if tls != 0 {
            needed.entry("_tls_used".into()).or_insert(tls);
        }
    }
    // a name other sources give a placed function (decorated where it is defined C, or the reverse): an alternate
    // name for the placed symbol, not a blob definition at the same address (0x108278)
    let placed_at: HashMap<i64, String> = placed.iter().map(|(r, s)| (*r, s.clone())).collect();
    let mut placed_alternates: Vec<(String, String)> = Vec::new();
    let mut bridge_rows: Vec<(i64, String, String, String)> = Vec::new();
    needed.retain(|n, a| match placed_at.get(a) {
        Some(s) if s != n => {
            placed_alternates.push((n.clone(), s.clone()));
            let same_anon = n.contains("@?A0x")
                && s.contains("@?A0x")
                && anon_ns_re.replace_all(n, "@?A0x________@@") == anon_ns_re.replace_all(s, "@?A0x________@@");
            let retail_icf = n.starts_with('?')
                && s.starts_with('?')
                && !n.starts_with("?FUN_")
                && !n.starts_with("?sub_")
                && !s.starts_with("?FUN_")
                && !s.starts_with("?sub_")
                && rva_retail_names
                    .get(a)
                    .is_some_and(|set| set.contains(n.as_str()) && set.contains(s.as_str()));
            // (nor a generated opaque-call alias: declared in opaque-calls.tsv, reported on its own line)
            if !n.starts_with("__wpl_icf_")
                && !n.starts_with(lift_rs::tools::ltcg::opaque_calls::PREFIX)
                && !s.starts_with("__wpl_init_")
                && !same_anon
                && !retail_icf
            {
                let def_src = functions.get(a).map(|f| f.source.clone()).unwrap_or_default();
                bridge_rows.push((*a, n.clone(), s.clone(), def_src));
            }
            false
        }
        _ => true,
    });
    bridge_rows.sort();
    eprintln!("placed alternates: {} (accepted-to-accepted symbol bridges)", bridge_rows.len());
    if let Some(plan) = &opaque_calls {
        eprintln!("{}", plan.summary());
    }
    {
        let alt_dir = out.as_ref().and_then(|p| p.parent()).filter(|p| !p.as_os_str().is_empty()).unwrap_or(&work);
        let alt_path = alt_dir.join("placed-alternates.tsv");
        let mut alt_tsv = String::from("rva\tcaller_symbol\tplaced_symbol\tdefining_source\n");
        for (rva, caller_sym, placed_sym, def_src) in &bridge_rows {
            alt_tsv.push_str(&format!("0x{rva:x}\t{caller_sym}\t{placed_sym}\t{def_src}\n"));
        }
        let _ = fs::write(&alt_path, restore_file_local(&alt_tsv, &file_local_names));
        // (the identical-data folds, when there are any: one line each in the log and data-folds.tsv)
        if !data_folds.is_empty() {
            data_folds.sort();
            let rel = |p: &str| Path::new(p).strip_prefix(&root).map(|r| r.to_string_lossy().into_owned()).unwrap_or_else(|_| p.to_string());
            let mut tsv = String::from("rva\tsize\tfolded_symbol\tfolded_source\tkept_symbol\tkept_source\n");
            for (rva, len, folded_sym, folded_src, kept_sym, kept_src) in &data_folds {
                let (folded_src, kept_src) = (rel(folded_src), rel(kept_src));
                eprintln!("identical-data fold: {folded_sym} ({folded_src}) is {kept_sym} ({kept_src}) at {:#x}, {len} identical bytes", rva + BASE);
                tsv.push_str(&format!("0x{:x}\t{len}\t{folded_sym}\t{folded_src}\t{kept_sym}\t{kept_src}\n", rva + BASE));
            }
            let _ = fs::write(alt_dir.join("data-folds.tsv"), restore_file_local(&tsv, &file_local_names));
        }
        if let Some(plan) = &opaque_calls {
            let _ = fs::write(alt_dir.join("opaque-call-sites.tsv"), restore_file_local(&plan.report(), &file_local_names));
        }
    }
    // (a real link, WPL_IMPORTS: a name at an import address table slot, `PTR_DAT_82000630`, is that slot's import,
    // `__imp_KeTimeStampBundle`, which the linker makes from the import libraries: an alternate name for it. Slots
    // in order are the file's lines, the table's zero separators skipped)
    if let Some(list) = std::env::var("WPL_IMPORTS").ok().and_then(|p| fs::read_to_string(p).ok()) {
        let imports: Vec<&str> = list.lines().filter(|l| !l.is_empty()).collect();
        let e = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
        let directory = e + 24 + 96 + 8 * 12;
        let (iat, size) = (u32::from_le_bytes(pe[directory..directory + 4].try_into().unwrap()) as i64, u32::from_le_bytes(pe[directory + 4..directory + 8].try_into().unwrap()) as i64);
        let mut slot: HashMap<i64, &str> = HashMap::new();
        let mut k = 0usize;
        for a in (iat..iat + size).step_by(4) {
            if u32::from_be_bytes(pe[a as usize..a as usize + 4].try_into().unwrap()) != 0 {
                if let Some(n) = imports.get(k) {
                    slot.insert(a, n);
                }
                k += 1;
            }
        }
        needed.retain(|n, a| match slot.get(a) {
            Some(i) => {
                placed_alternates.push((n.clone(), format!("__imp_{i}")));
                false
            }
            None => true,
        });
    }
    // the alias unit, as ltcg adds one to a component: the data retail's whole program takes the address of
    // (the rest of the program is retail's bytes here, which LTCG cannot see)
    let mut where_: indexmap::IndexMap<String, i64> = needed.iter().map(|(n, &a)| (n.clone(), a)).collect();
    if splice_data {
        for (n, &a) in &placed_data_syms {
            where_.entry(n.clone()).or_insert(a);
        }
    }
    let alias_names = ltcg.alias_names(&unique_texts, &where_, pe).unwrap_or_else(|e| fail(&format!("alias: {e:?}")));
    // (a real link, WPL_IMPORTS: the addresses as a data table and small frameless functions, no .pdata entry of their
    // own; kept by /INCLUDE, not exported: imagexex refuses an export table)
    let alias = if std::env::var("WPL_IMPORTS").is_ok() {
        lift_rs::tools::ltcg::alias::alias_table_source(&alias_names)
    } else {
        lift_rs::tools::ltcg::alias::alias_source(&alias_names).map(|(n, t)| (n, t, vec!["bfb_alias_keep".to_string()]))
    };
    let alias_keep: Vec<String> = alias.as_ref().map(|(_, _, k)| k.clone()).unwrap_or_default();
    if let Some((name, text, _)) = alias {
        let path = work.join("srcs").join(name);
        // (its own data at the end of the image too)
        fs::write(&path, format!("#pragma data_seg(\".wplw\")\n#pragma const_seg(\".wpld\")\n#pragma bss_seg(\".wplb\")\n#pragma code_seg(\".wplt\")\n{text}")).unwrap();
        let compiled = ltcg.compile_sources(&[path], &work).unwrap_or_else(|e| fail(&format!("alias unit: {e:?}")));
        objects.extend(compiled.values().cloned());
        eprintln!("alias unit: {} data", alias_names.len());
    }
    let e = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
    needed.insert("entry_point".into(), u32::from_le_bytes(pe[e + 40..e + 44].try_into().unwrap()) as i64);
    eprintln!("{} names defined in retail's blobs; {} functions placed at retail addresses", needed.len(), placed.len());

    // the replica
    let mut alternates: Vec<(String, String)> = placed_alternates;
    // (a folded datum is its kept datum by another name: the sources' references to it bind there)
    alternates.extend(data_folds.iter().map(|(_, _, folded_sym, _, kept_sym, _)| (folded_sym.clone(), kept_sym.clone())));
    let mut absolute_object: Option<String> = None;
    string_addresses.sort();
    string_addresses.dedup();
    string_addresses.retain(|&(a, n)| rdata_start <= a && a + n <= rdata_end);
    // each string a datum of the replica (its own symbol; inside another datum it is reached at an offset)
    for &(a, len) in &string_addresses {
        // (over a bare pointer the scan saw: `lis`/`addi` to the literal)
        if constants.get(&a).map_or(true, |&(_, k)| k == 'p') && !spans.iter().any(|(&s, &l)| s <= a && a < s + l) {
            constants.insert(a, (len as u32, 's'));
            spans.insert(a, len);
        }
    }
    add_unrepresented_owner_reals(&mut constants, &spans, rdata_start, rdata_end);
    // (WPL_RDATA_EXTRA: bytes of plain .rdata the compiler adds, measured by a first link and set by its re-exec)
    let rdata_reserve: i64 = std::env::var("WPL_RDATA_EXTRA").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let pdata_reserve: i64 = std::env::var("WPL_PDATA_EXTRA").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    // (WPL_SIZES: each placed function's linked size from its start, measured by a first link)
    let sizes_known: HashMap<i64, i64> = std::env::var("WPL_SIZES").ok().and_then(|p| fs::read_to_string(p).ok()).unwrap_or_default().lines().filter_map(|l| { let (r, n) = l.split_once('\t')?; Some((i64::from_str_radix(r, 16).ok()?, n.parse().ok()?)) }).collect();
    let mut replica_keeps: Vec<String> = Vec::new();
    let mut replica_tail_objects: Vec<PathBuf> = Vec::new();
    let replica_range = if replica && (!constants.is_empty() || !string_addresses.is_empty()) {
        let first = constants.keys().next().copied().into_iter().chain(string_addresses.first().map(|(a, _)| *a)).min().unwrap();
        let low = (first & !0xFFF).max(rdata_start);
        // the compiler's own plain .rdata (C++ exception tables, unredirected literals) lands after the retail blob and
        // in front of the replica: the blob ends that much early and the replica starts on a page past it
        // (on a page past it: a 16-aligned start, nearer, shortened the retail blob in front, and the names it defined
        // at their retail addresses below the replica, 0x82000a78 and more, lost them: union 25, 166 functions fewer)
        let low = if rdata_reserve > 0 { low.max((rdata_start + rdata_reserve + 0xFFF) & !0xFFF) } else { low };
        // (WPL_LOW: start the replica lower, for experiments)
        let low = std::env::var("WPL_LOW").ok().and_then(|v| i64::from_str_radix(v.trim_start_matches("0x"), 16).ok()).map_or(low, |l| l.min(low).max(rdata_start));
        let high = rdata_end;
        // (a real link, WPL_IMPORTS: the replica starts on the page past the linker's debug directory and stops at its
        // CodeView record, both of which the linker writes where retail has them; see the .rdata blob)
        let (low, high) = if std::env::var("WPL_IMPORTS").is_ok() {
            let (dbg, dbg_size, cv, _) = debug_records(pe);
            (low.max((dbg + dbg_size + 0xFFF) & !0xFFF), cv)
        } else {
            (low, high)
        };
        let mut active_rdata: Vec<(i64, i64, usize, PathBuf, PathBuf)> = Vec::new();
        for (s, &(rlo, rhi, pre_sec)) in &unit_rdata_sec {
            if low <= rlo && rhi <= high {
                if let Some(copy) = copied.get(s).filter(|c| !native.contains(*c)) {
                    if let Some(obj) = compiled.get(copy) {
                        active_rdata.push((rlo, rhi, pre_sec, copy.clone(), obj.clone()));
                    }
                }
            }
        }
        active_rdata.sort_by_key(|x| x.0);
        for w in active_rdata.windows(2) {
            if w[0].1 > w[1].0 {
                fail(&format!("overlapping // @rdata ranges: {:#x}..{:#x} and {:#x}..{:#x}", w[0].0 + BASE, w[0].1 + BASE, w[1].0 + BASE, w[1].1 + BASE));
            }
        }
        let active_ranges: Vec<(i64, i64)> = active_rdata.iter().map(|x| (x.0, x.1)).collect();
        let in_unit_rdata = |a: i64| active_ranges.iter().any(|&(lo, hi)| lo <= a && a < hi);
        // names inside the replica are absolute symbols at their retail addresses (in a native object), as ltcg's stubs
        // define data: the replica's datums stay internal, so literals still merge into them and LTCG pools them
        // (an external datum gets a `lis` of its own), while a source naming the address (`DAT_8202251c[7594]`)
        // reaches it as it did in its component
        let mut in_range: BTreeMap<i64, Vec<String>> = BTreeMap::new();
        // (but the TLS directory, `_tls_used`, is a replica datum of that name: the linker points data directory 9 at
        // the name only when a section defines it, not an absolute symbol (docs/attempts/tls-toy/); no
        // code loads it)
        let tls_used = needed.get("_tls_used").copied().filter(|&a| low <= a && a + 24 <= high);
        if let Some(a) = tls_used {
            in_range.insert(a, vec!["_tls_used".to_string()]);
            spans.insert(a, 24);
        }
        // (from the retail blob's end: names in the stretch the compiler's plain .rdata takes keep their addresses too)
        let blob_end = (low - rdata_reserve).max(rdata_start);
        let mut absolute: Vec<(String, i64)> = needed.iter().filter(|(n, &a)| blob_end <= a && a < high && !(tls_used.is_some() && n.as_str() == "_tls_used")).map(|(n, &a)| (n.clone(), a + BASE)).collect();
        absolute.extend(redirected.iter().filter(|(n, _, _, _)| !n.is_empty()).map(|(n, a, _, _)| (n.clone(), a + BASE)));
        absolute.sort();
        absolute.dedup();
        if !absolute.is_empty() {
            fs::write(work.join("wpl_absolute.obj"), lift_rs::tools::ltcg::add_absolute(&coff(&[], &[]), &absolute)).unwrap();
            absolute_object = Some("wpl_absolute.obj".to_string());
        }
        needed.retain(|_, a| !(blob_end <= *a && *a < high));
        // section cuts: at most WPL_SECTION bytes apart (default 0x7000), never inside a range retail's code reaches
        // off one base, nor inside a datum
        let mut intervals: Vec<(i64, i64)> = Vec::new();
        for (rva, _) in &placed {
            scan_groups(pe, *rva, extents[rva], &mut intervals);
        }
        intervals.extend(constants.iter().filter(|(_, &(n, _))| n > 0).map(|(&a, &(n, _))| (a, a + n as i64)));
        intervals.extend(spans.iter().map(|(&a, &n)| (a, a + n)));
        intervals.extend(active_rdata.iter().map(|&(lo, hi, _, _, _)| (lo & !15, (hi + 15) & !15)));
        // (a literal's own cuts stay out of the datums and the addi-formed bases only)
        let mut literal_blocks: Vec<(i64, i64)> = Vec::new();
        for (rva, _) in &placed {
            scan_addi_groups(pe, *rva, extents[rva], &mut literal_blocks);
        }
        literal_blocks.extend(constants.iter().filter(|(_, &(n, _))| n > 0).map(|(&a, &(n, _))| (a, a + n as i64)));
        literal_blocks.extend(spans.iter().map(|(&a, &n)| (a, a + n)));
        literal_blocks.extend(active_rdata.iter().map(|&(lo, hi, _, _, _)| (lo & !15, (hi + 15) & !15)));
        let limit = std::env::var("WPL_SECTION").ok().and_then(|v| i64::from_str_radix(v.trim_start_matches("0x"), 16).ok()).unwrap_or(0x7000);
        let blocked = |c: i64| intervals.iter().any(|&(a, b)| a < c && c < b);
        let mut cuts: Vec<i64> = if !active_rdata.is_empty() && (low, high) == (pre_low, pre_high) && !pre_cuts.iter().any(|&c| blocked(c)) {
            pre_cuts.clone()
        } else {
            let mut cuts: Vec<i64> = Vec::new();
            let mut start = low;
            while start + limit < high {
                let mut c = (start + limit) & !0x3F;
                while c > start && blocked(c) {
                    c -= 0x40;
                }
                if c <= start {
                    c = ((start + limit) & !0x3F) + 0x40;
                    while c < high && blocked(c) {
                        c += 0x40;
                    }
                }
                if c >= high {
                    break;
                }
                cuts.push(c);
                start = c;
            }
            cuts
        };
        cuts.extend(literal_cuts(&constants, &literal_blocks, low, high, in_unit_rdata));
        cuts.sort();
        cuts.dedup();
        // the literals the probe link minted whose values no replica datum has
        let replica_homes: HashSet<(u64, bool)> = constants
            .iter()
            .filter(|(&a, _)| a < high && !in_unit_rdata(a))
            .filter_map(|(&a, &(_, k))| match k {
                'f' | 'a' if (k == 'f' || spans.get(&a) == Some(&4)) && a % 4 == 0 => Some((u32::from_be_bytes(pe[a as usize..a as usize + 4].try_into().unwrap()) as u64, false)),
                'd' if a % 8 == 0 => Some((u64::from_be_bytes(pe[a as usize..a as usize + 8].try_into().unwrap()), true)),
                _ => None,
            })
            .collect();
        let minted = regex::Regex::new(r"__real@([0-9a-f]{16}|[0-9a-f]{8})\b").unwrap();
        let probe_map = fs::read_to_string(work.join("probe.map")).unwrap_or_default();
        let mut extras: Vec<(u64, bool)> = minted
            .captures_iter(&probe_map)
            .map(|m| (u64::from_str_radix(&m[1], 16).unwrap(), m[1].len() == 16))
            .filter(|e| !replica_homes.contains(e))
            .filter(|&(b, d)| {
                let name = if d { format!("__real@{b:016x}") } else { format!("__real@{b:08x}") };
                !gl_literal_homes.contains_key(&name)
            })
            .filter(|&(b, d)| if d { f64::from_bits(b).is_finite() } else { f32::from_bits(b as u32).is_finite() })
            .collect();
        extras.sort();
        extras.dedup();
        // (WPL_CUTS=a,b,...: these cuts instead, for experiments)
        if let Ok(v) = std::env::var("WPL_CUTS") {
            cuts = v.split(',').filter_map(|c| i64::from_str_radix(c.trim().trim_start_matches("0x"), 16).ok()).collect();
        }
        // (if a partial compile shifted `cuts` after `pre_cuts`, recompile only the affected @rdata unit with its updated section)
        let compiler = root.join(sh.settings["compilers"].as_object().unwrap().values().next().unwrap().as_str().unwrap());
        for (rlo, _, pre_sec, copy, obj) in &mut active_rdata {
            let sec_now = cuts.iter().filter(|&&c| c <= *rlo).count();
            if sec_now != *pre_sec {
                if let Ok(t) = fs::read_to_string(&*copy) {
                    let updated = t.replace(&format!("#pragma const_seg(\".rdata$a{pre_sec:05}\")"), &format!("#pragma const_seg(\".rdata$a{sec_now:05}\")"));
                    fs::write(&*copy, updated).unwrap();
                    let recomp_dir = work.join("rdata_recomp");
                    let recomp = ltcg.compile_sources(std::slice::from_ref(&*copy), &recomp_dir).unwrap_or_else(|e| fail(&format!("{} (@rdata recompile) failed: {e:?}", copy.display())));
                    let fresh_obj = recomp[&*copy].clone();
                    if let Some(slot) = objects.iter_mut().find(|o| **o == *obj) {
                        *slot = fresh_obj.clone();
                    }
                    *obj = fresh_obj;
                    *pre_sec = sec_now;
                }
            }
        }
        let string_starts: Vec<i64> = string_addresses.iter().map(|(a, _)| *a).collect();
        // of the replica's floating datums of one value, the one retail loads most is its literals' home; the others
        // (a named constant retail kept apart: 0.0f at 0x82014d10, loaded 3 times, against 0x8202251c, 858) are
        // external, so LTCG merges no literal into them (it homed every 0.0f at 0x82014d10 in the whole program)
        let apart: HashSet<i64> = {
            let gl_extents: HashMap<i64, i64> = extents.iter().filter(|(r, _)| !prebuilt_rvas.contains(r)).map(|(&r, &n)| (r, n)).collect();
            let gl_float_loads = retail_float_loads(pe, &gl_extents);
            let gl_loads: HashMap<i64, usize> = gl_float_loads.iter().map(|(a, (k, _))| (*a, *k)).collect();
            let loads: HashMap<i64, usize> = float_loads.iter().map(|(a, (k, _))| (*a, *k)).collect();
            let mut by_value: HashMap<(u64, bool), Vec<i64>> = HashMap::new();
            for (&a, &(_, k)) in constants.range(low..high) {
                if in_unit_rdata(a) {
                    continue;
                }
                let at = a as usize;
                match k {
                    // (a one-float aggregate is emitted as a read float datum too: 0x8202251c)
                    'f' | 'a' if (k == 'f' || spans.get(&a) == Some(&4)) && a % 4 == 0 => by_value.entry((u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) as u64, false)).or_default().push(a),
                    'd' if a % 8 == 0 => by_value.entry((u64::from_be_bytes(pe[at..at + 8].try_into().unwrap()), true)).or_default().push(a),
                    _ => {}
                }
            }
            let mut apart = HashSet::new();
            for (&(bits, double), list) in &by_value {
                let name = if double { format!("__real@{bits:016x}") } else { format!("__real@{bits:08x}") };
                if gl_literal_homes.contains_key(&name) {
                    apart.extend(list.iter().copied());
                    continue;
                }
                if list.len() < 2 {
                    continue;
                }
                let home = *list
                    .iter()
                    .max_by_key(|a| (gl_loads.get(a).copied().unwrap_or(0), loads.get(a).copied().unwrap_or(0), -**a))
                    .unwrap();
                apart.extend(list.iter().copied().filter(|a| *a != home));
            }
            apart
        };
        if !apart.is_empty() {
            eprintln!("replica: {} floating datums share a value with a datum retail loads more: external", apart.len());
        }
        let mut slices: Vec<(i64, i64)> = Vec::new();
        let mut cur = low;
        for &(rlo, rhi, _, _, _) in &active_rdata {
            slices.push((cur, rlo));
            cur = rhi;
        }
        slices.push((cur, high));
        let mut slice_texts: Vec<(String, String)> = Vec::new();
        let mut window_address_markers = Vec::new();
        for (idx, &(slo, shi)) in slices.iter().enumerate() {
            let suffix = if idx == 0 { String::new() } else { format!("_{idx}") };
            let stem = if slices.len() == 1 { "wpl_rdata".to_string() } else { format!("wpl_rdata_{idx}") };
            let slice_extras: &[(u64, bool)] = if idx == 0 { &extras } else { &[] };
            let (mut text, pairs) = replica_source(pe, slo, shi, &constants, &in_range, &spans, &cuts, slice_extras, &string_starts, &apart, &value_accessors, &address_aliases, &scalar_aliases, &suffix);
            let remaining: HashSet<_> = address_aliases.difference(&owned_array_addresses).copied().collect();
            let (prefix, markers) = window_address_alias_source(&remaining, &active_ranges, slo, &cuts);
            text.insert_str(0, &prefix);
            window_address_markers.extend(markers);
            alternates.extend(pairs);
            replica_keeps.push(format!("wpl_keep{suffix}"));
            replica_keeps.push(format!("wpl_keep_constants{suffix}"));
            slice_texts.push((stem, text));
        }
        for alias in &scalar_aliases {
            if slice_texts.iter().filter(|(_, text)| text.contains(&format!("static float {} =", alias.marker))).count() != 1 {
                fail(&format!("distinct scalar at {:#x} must name a scalar replica slot outside owned rdata windows", alias.address + BASE));
            }
        }
        // an accessor of an address the replica does not hold (below a start the layout raised: 0x820018ec in the
        // whole program, or inside an @rdata unit block): its retail address as a constant
        let mut fallback_at = String::new();
        for n in unresolved.iter().filter(|n| n.starts_with("wpl_at_")) {
            let sig = format!("{n}(");
            if !slice_texts.iter().any(|(_, t)| t.contains(&sig)) {
                fallback_at.push_str(&format!("extern \"C\" const void *{n}() {{ return (const void *)0x{}; }}\n", &n["wpl_at_".len()..]));
            }
        }
        // (and a unit constant's by-value accessor: a load from its retail address)
        for (&address, &double) in &value_accessors {
            let n = format!("wpl_v_{:08x}", address + BASE);
            if !slice_texts.iter().any(|(_, t)| t.contains(&format!("{n}("))) {
                let ty = if double { "double" } else { "float" };
                if let Some((sym_name, _, _, _)) = redirected.iter().find(|(sn, a, k, _)| *a == address && *k == 'v' && !sn.is_empty()) {
                    fallback_at.push_str(&format!("extern \"C\" const {ty} {sym_name};\nextern \"C\" {ty} {n}() {{ return {sym_name}; }}\n"));
                } else {
                    fallback_at.push_str(&format!("extern \"C\" {ty} {n}() {{ return *(const {ty} *)0x{:08x}; }}\n", address + BASE));
                }
            }
        }
        if !fallback_at.is_empty() {
            slice_texts[0].1.push_str(&format!("#pragma code_seg(\".wplt\")\n{fallback_at}#pragma code_seg()\n"));
        }
        eprintln!("replica sections: {} ({} slices, {} @rdata unit blocks)", cuts.len() + 1, slices.len(), active_rdata.len());
        let compile_env = compile_environment(&sh);
        let rdata_base_flags: Vec<String> = sh.settings["base_flags"].as_array().unwrap().iter().map(|f| f.as_str().unwrap().to_string()).collect();
        let compiler_str = compiler.to_string_lossy().into_owned();
        let (work_win, root_win) = (windows(&work), windows(&root));
        let do_spec = spec_enabled();
        let rdata_cache_dir = root.join("local/wpl/spec/rdata");
        if do_spec {
            let _ = fs::create_dir_all(&rdata_cache_dir);
        }
        let rdata_results: Vec<Result<(PathBuf, bool), String>> = slice_texts
            .par_iter()
            .enumerate()
            .map(|(sidx, (stem, text))| {
                let cpp_path = work.join(format!("{stem}.cpp"));
                let obj_path = work.join(format!("{stem}.obj"));
                fs::write(&cpp_path, text).unwrap();
                let mut compile = vec!["wine".to_string(), compiler_str.clone()];
                compile.extend(rdata_base_flags.iter().cloned());
                compile.extend(["/TP", "/O2", "/Oc", "/GL"].iter().map(|s| s.to_string()));
                compile.push(format!("/Fo{work_win}\\"));
                compile.push(windows(&cpp_path));
                let _ = fs::remove_file(&obj_path);
                // (the object of this exact source and command line from an earlier run, as the compile cache serves units'
                // objects: then the speculative final link can find it byte-identical; not in cold builds)
                let cached = do_spec.then(|| {
                    let mut data = text.as_bytes().to_vec();
                    data.push(0);
                    data.extend(compile.iter().map(|a| a.replace(&work_win, "{WORK}").replace(&root_win, "{ROOT}")).collect::<Vec<_>>().join("\n").into_bytes());
                    rdata_cache_dir.join(lift_rs::tools::shell::sha256::sha256_hex(&data) + ".obj")
                });
                let (output, wrote_cache) = match &cached {
                    Some(c) if fs::copy(c, &obj_path).is_ok() => (String::new(), false),
                    _ => {
                        let out = wine_run(&compile, &work, &compile_env);
                        let mut wrote = false;
                        if obj_path.exists() {
                            if let Some(c) = cached.as_ref().filter(|c| !c.exists()) {
                                let fresh = c.with_extension(format!("new-{}-{sidx}", std::process::id()));
                                if fs::copy(&obj_path, &fresh).is_ok() {
                                    if fs::rename(&fresh, c).is_ok() {
                                        wrote = true;
                                    } else {
                                        let _ = fs::remove_file(&fresh);
                                    }
                                }
                            }
                        }
                        (out, wrote)
                    }
                };
                if !obj_path.exists() {
                    return Err(format!("{stem}.cpp does not compile:\n{output}"));
                }
                let markers: Vec<_> = scalar_aliases.iter().chain(window_address_markers.iter())
                    .filter(|alias| text.contains(&format!("static float {} =", alias.marker))).collect();
                if !markers.is_empty() {
                    // The cache contains cl.exe's original object. Patch only
                    // this build's private copy, preserving cached CIL inputs.
                    let object = fs::read(&obj_path).map_err(|e| e.to_string())?;
                    let object = scalar_aliases::markers(&object, &markers)?;
                    fs::write(&obj_path, object).map_err(|e| e.to_string())?;
                }
                Ok((obj_path, wrote_cache))
            })
            .collect();
        let mut rdata_objs: Vec<PathBuf> = Vec::with_capacity(rdata_results.len());
        let mut any_rdata_cached = false;
        for res in rdata_results {
            match res {
                Ok((obj_path, wrote)) => {
                    rdata_objs.push(obj_path);
                    any_rdata_cached |= wrote;
                }
                Err(msg) => fail(&msg),
            }
        }
        if any_rdata_cached {
            // (the newest 256 objects kept: ~11 slices per layout across concurrent lanes)
            let mut cached_objs: Vec<(std::time::SystemTime, PathBuf)> = fs::read_dir(&rdata_cache_dir)
                .into_iter()
                .flatten()
                .flatten()
                .filter(|e| e.path().extension().is_some_and(|x| x == "obj"))
                .filter_map(|e| Some((e.metadata().ok()?.modified().ok()?, e.path())))
                .collect();
            cached_objs.sort_by(|a, b| b.0.cmp(&a.0));
            for (_, o) in cached_objs.iter().skip(256) {
                let _ = fs::remove_file(o);
            }
        }
        let moved_unit_objs: HashSet<PathBuf> = active_rdata.iter().map(|x| x.4.clone()).collect();
        objects.retain(|o| !moved_unit_objs.contains(o));
        // LIFO link-argument order across .rdata$aNNNNN: c2.dll lays out /GL contributions to a named const_seg in
        // reverse link order, so `[rdata_M.obj, unit_{M-1}.obj, ..., rdata_1.obj, unit_0.obj, rdata_0.obj]` places
        // `[rdata_0, unit_0, rdata_1, ..., rdata_M]` at their exact retail .rdata addresses while keeping rdata_0 last.
        for idx in (0..slices.len()).rev() {
            replica_tail_objects.push(rdata_objs[idx].clone());
            if idx > 0 {
                replica_tail_objects.push(active_rdata[idx - 1].4.clone());
            }
        }
        eprintln!("replica of .rdata {:#x}..{:#x}: {} constants", low + BASE, high + BASE, constants.len());
        Some((low, high))
    } else {
        None
    };

    // a literal whose retail home lies below the replica, in the native objects' part of
    // .rdata, named there `__real@<bits>` as the native copies the linker folded LTCG's into were: LTCG's literal folds
    // into it (+45 in the whole program); WPL_NO_LOW_REAL=1 to leave them
    if std::env::var("WPL_NO_LOW_REAL").is_err() {
        if let Some((low, _)) = replica_range {
            let mut k = 0;
            for (&(bits, double), &a) in &homes {
                if a < low {
                    let name = if double { format!("__real@{bits:016x}") } else { format!("__real@{bits:08x}") };
                    needed.entry(name).or_insert(a);
                    k += 1;
                }
            }
            eprintln!("{k} literal homes below the replica named __real@ there");
        }
    }
    // (with link libraries, WPL_LINK_LIBS: every XDK library function's retail name at its retail address, from the
    // stubs, unless the library is to define it (WPL_LIB_FUNCS): else a library function's call into its own library
    // pulled the callee's object in as well, appended after .text (ReadFile -> RtlSetLastNTError))
    if std::env::var("WPL_LINK_LIBS").is_ok() {
        let library: HashSet<i64> = fs::read_to_string(root.join("metadata/matching/library.tsv"))
            .unwrap_or_default()
            .lines()
            .skip(1)
            .filter_map(|l| i64::from_str_radix(l.split('\t').next()?.trim_start_matches("0x"), 16).ok())
            .collect();
        let compiled: HashSet<i64> = placed.iter().map(|(r, _)| *r).collect();
        let mut k = 0;
        for l in fs::read_to_string(root.join("local/debugnames/retail-names.tsv")).unwrap_or_default().lines().skip(1) {
            let c: Vec<&str> = l.split('\t').collect();
            let (Some(r), Some(name)) = (c.first().and_then(|r| i64::from_str_radix(r.trim_start_matches("0x"), 16).ok()), c.get(6)) else { continue };
            if library.contains(&r) && !compiled.contains(&r) && !name.is_empty() {
                needed.entry(name.to_string()).or_insert(r);
                k += 1;
            }
        }
        let mut stub_k = 0;
        for (name, &r) in &import_stubs {
            if !compiled.contains(&r) && !name.is_empty() {
                needed.entry(name.clone()).or_insert(r);
                stub_k += 1;
            }
        }
        eprintln!("{k} XDK library functions and {stub_k} import thunks named at their retail addresses in the stubs");
    }
    // (a real link, WPL_IMPORTS: retail's .pdata entries of the functions not compiled here, each against a symbol at
    // its function's start, defined in the code blobs: wpl_fn_<va>)
    let mut pdata_entries: Vec<(i64, usize)> = Vec::new();
    if std::env::var("WPL_IMPORTS").is_ok() {
        if let Some(p) = image.sections.iter().find(|s| s.name == ".pdata") {
            let mut compiled: HashSet<i64> = placed.iter().map(|(r, _)| *r).collect();
            // (a placed function's funclets too: its object has their entries, and no blob names them, 0x1b6054)
            let mut placed_funclets: Vec<i64> = funclets.iter().filter(|(_, p)| compiled.contains(p)).map(|(&f, _)| f).collect();
            placed_funclets.extend(seh_funclets.iter().copied());
            // (and a funclet with no record: retail's entries from the body's end exactly to where a first link measured
            // the placed function's code to end (WPL_SIZES), 0x1b6234 after 0x1b61b0)
            for (r, _) in &placed {
                let (Some(&n), Some(&body)) = (sizes_known.get(r), extents.get(r)) else { continue };
                let (end, mut at, mut run) = (begin[r] + n, r + body, Vec::new());
                while at < end {
                    match extents.get(&at).copied().or_else(|| retail_pdata_lens.get(&at).copied()) {
                        Some(k) if k > 0 => {
                            run.push(at);
                            at += k;
                        }
                        _ => break,
                    }
                }
                if at == end {
                    placed_funclets.extend(run);
                }
            }
            compiled.extend(placed_funclets);
            let n = (p.rsize.min(p.vsize) / 8) as usize;
            for k in 0..n {
                let at = p.va as usize + 8 * k;
                let b = u32::from_be_bytes(pe[at..at + 4].try_into().unwrap()) as i64;
                if b == 0 {
                    continue;
                }
                if compiled.contains(&(b - BASE)) {
                    continue;
                }
                needed.entry(format!("wpl_fn_{b:08x}")).or_insert(b - BASE);
                pdata_entries.push((b, k));
            }
        }
    }
    // blobs and /ORDER, as the shell lays them out
    let mut blobs: Vec<String> = Vec::new();
    let mut slice_absolute: Vec<(String, i64)> = unit_rel_absolutes.clone();
    let mut order: Vec<String> = Vec::new();
    // (a real link: each retail .pdata entry goes with the code gap its function starts in, as an associative COMDAT
    // section beside the gap, as the compiler emits a function's entry: the linker then lays .pdata out in code order,
    // the compiled functions' entries among them, which is retail's order (docs/attempts/2026-10-28T0033Z-pdata-order-
    // toy.md); an entry whose function starts in no gap stays in the plain .pdata blob, written after the code blobs)
    let pdata_section = image.sections.iter().find(|s| s.name == ".pdata");
    let pdata_at: BTreeMap<i64, (i64, usize)> = pdata_entries.iter().map(|&(b, k)| (b - BASE, (b, k))).collect();
    let mut pdata_kept: HashSet<usize> = HashSet::new();
    let mut pdata_blob: Option<(String, u32)> = None;
    for s in &image.sections {
        // (WPL_NO_RELOC_BLOB=1, experiment: no blob for .reloc, .idata or .XBLD: imagexex discards them and lays the
        // resources there; retail's were linker-made)
        if std::env::var("WPL_NO_RELOC_BLOB").is_ok() && matches!(s.name.as_str(), ".reloc" | ".idata" | ".XBLD") {
            continue;
        }
        let (mut start, mut size) = (s.va, s.rsize.min(s.vsize));
        let extra_size = (s.vsize - size).max(0);
        if s.name == ".rdata" {
            start += rdata_skip(pe);
            size -= rdata_skip(pe);
            if let Some((low, _)) = replica_range {
                // (short of the reserve the compiler's own plain .rdata takes after it: exception tables, literals)
                size = (low - start - rdata_reserve).max(0);
            }
        }
        if s.name == ".pdata" {
            // (short of the compiled functions' own entries, which come after it)
            size = (size - pdata_reserve).max(0);
        }
        let inside: Vec<(&String, i64)> = needed.iter().filter(|(_, &a)| start <= a && a < s.va + s.vsize).map(|(n, &a)| (n, a)).collect();
        let name = format!("blob_{:08x}.obj", s.va);
        if s.flags & CODE != 0 {
            // a placed function ends where a first link measured it (WPL_SIZES), so the gap after it starts there and
            // its retail successor stays at its retail address
            let mut cuts: Vec<(i64, i64, Option<&String>, i64)> = placed
                .iter()
                .filter(|(r, _)| s.va <= *r && *r < s.va + s.vsize)
                .map(|(r, sym)| (begin[r], sizes_known.get(r).map_or(reach[r], |n| begin[r] + n), Some(sym), reach[r]))
                .collect();
            cuts.sort();
            cuts.push((start + size, start + size, None, start + size));
            let (mut cursor, mut parts, mut symbols) = (start, Vec::<Part>::new(), Vec::<(String, usize, u32)>::new());
            let mut retail_end = start;
            let mut pending: Vec<String> = Vec::new();
            let mut last_gap: Option<usize> = None;
            for (low, high, symbol, retail_high) in cuts {
                // names in bytes a longer placed function now covers: at the start of the next gap (defined and in
                // branch range; an absolute symbol is no branch target, REL24 overflow)
                for &(n, a) in &inside {
                    if retail_end <= a && a < cursor.min(low) {
                        pending.push(n.clone());
                    }
                }
                if low > cursor {
                    let gap = format!("gap_{:08x}", cursor + BASE);
                    parts.push(Part {
                        name: s.name.clone(),
                        data: pe[cursor as usize..low as usize].to_vec(),
                        uninitialized: 0,
                        flags: (s.flags & !ALIGN_MASK) | COMDAT | ALIGN_4,
                        comdat: Some(gap.clone()),
                        relocations: Vec::new(),
                        associative: None,
                    });
                    for p in pending.drain(..) {
                        symbols.push((p, parts.len() - 1, 0));
                    }
                    for &(n, a) in &inside {
                        if cursor <= a && a < low {
                            symbols.push((n.clone(), parts.len() - 1, (a - cursor) as u32));
                        }
                    }
                    last_gap = Some(parts.len() - 1);
                    if let Some(p) = pdata_section {
                        let (mut data, mut relocations) = (Vec::new(), Vec::new());
                        for (_, &(b, k)) in pdata_at.range(cursor..low) {
                            let at = p.va as usize + 8 * k;
                            // (the begin word zeroed: the relocation adds the function's address, as pdata_object's)
                            relocations.push((data.len() as u32, format!("wpl_fn_{b:08x}"), ADDR32));
                            data.extend_from_slice(&[0, 0, 0, 0]);
                            data.extend_from_slice(&pe[at + 4..at + 8]);
                            pdata_kept.insert(k);
                        }
                        if !data.is_empty() {
                            let flags = (p.flags & !ALIGN_MASK) | COMDAT | ALIGN_4;
                            parts.push(Part { name: ".pdata".into(), data, uninitialized: 0, flags, comdat: None, relocations, associative: last_gap });
                        }
                    }
                    order.push(gap);
                }
                if let Some(symbol) = symbol {
                    order.push(symbol.clone());
                }
                // where it lands (after a longer neighbour with no gap between them, later than retail) plus its
                // size: the next gap starts there, so it takes up the drift (0x993f0, 8 bytes longer, moved 0x995c8)
                cursor = if symbol.is_some() { cursor.max(low) + (high - low) } else { cursor.max(high) };
                retail_end = retail_end.max(retail_high);
            }
            if let Some(g) = last_gap {
                for p in pending.drain(..) {
                    symbols.push((p, g, 0));
                }
            }
            fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
        } else {
            // (a real link: .pdata as relocatable entries, the compiled functions' own left to their objects)
            if s.name == ".pdata" && std::env::var("WPL_IMPORTS").is_ok() {
                // (written after the code blobs, with the entries they did not take)
                pdata_blob = Some((name.clone(), s.flags));
                blobs.push(name);
                continue;
            }
            // (a real link, WPL_IMPORTS, with no replica: .rdata as retail's link laid it out around the linker's own
            // records: .qdata up to the debug directory (data directory 6), plain .rdata up to its CodeView record,
            // .rdata$r after it; the linker writes those two records where retail has them. docs/PLAN-clean-decomp.md)
            if s.name == ".rdata" && std::env::var("WPL_IMPORTS").is_ok() {
                let (dbg, dbg_size, cv, cv_size) = debug_records(pe);
                if splice_data {
                    let plain_hi = if replica_range.is_some() { start + size } else { cv };
                    let mut part_ranges: Vec<(i64, i64)> = Vec::new();
                    let mut parts: Vec<Part> = Vec::new();
                    for p in &qdata_partition {
                        if matches!(p.kind, RegionKind::Gap) {
                            let align_f = if p.idx == 0 { 0x0050_0000 } else { min_align_flag(p.lo, ALIGN_4) };
                            parts.push(Part {
                                name: format!(".qdata$g{:05}", p.idx),
                                data: pe[p.lo as usize..p.hi as usize].to_vec(),
                                uninitialized: 0,
                                flags: (s.flags & !ALIGN_MASK) | align_f,
                                comdat: None,
                                relocations: Vec::new(),
                                associative: None,
                            });
                            part_ranges.push((p.lo, p.hi));
                        }
                    }
                    parts.push(Part {
                        name: ".rdata".into(),
                        data: pe[(dbg + dbg_size) as usize..plain_hi as usize].to_vec(),
                        uninitialized: 0,
                        flags: (s.flags & !ALIGN_MASK) | ALIGN_4,
                        comdat: None,
                        relocations: Vec::new(),
                        associative: None,
                    });
                    part_ranges.push((dbg + dbg_size, plain_hi));
                    for p in &rdata_x_partition {
                        if matches!(p.kind, RegionKind::Gap) {
                            let align_f = min_align_flag(p.lo, ALIGN_4);
                            parts.push(Part {
                                name: format!(".rdata$x{:05}", p.idx),
                                data: pe[p.lo as usize..p.hi as usize].to_vec(),
                                uninitialized: 0,
                                flags: (s.flags & !ALIGN_MASK) | align_f,
                                comdat: None,
                                relocations: Vec::new(),
                                associative: None,
                            });
                            part_ranges.push((p.lo, p.hi));
                        }
                    }
                    let mut symbols: Vec<(String, usize, u32)> = Vec::new();
                    for &(n, a) in &inside {
                        if let Some(k) = part_ranges.iter().position(|&(lo, hi)| lo <= a && a < hi) {
                            symbols.push((n.clone(), k, (a - part_ranges[k].0) as u32));
                        } else {
                            slice_absolute.push((n.clone(), a + BASE));
                        }
                    }
                    eprintln!(
                        "rdata (spliced): {} gap parts (.qdata {:#x}..{:#x}, .rdata ..{:#x}, CodeView {:#x}, .rdata$x {:#x}..{:#x})",
                        parts.len(),
                        start + BASE,
                        dbg + BASE,
                        plain_hi + BASE,
                        cv + BASE,
                        cv + cv_size + BASE,
                        s.va + s.rsize.min(s.vsize) + BASE
                    );
                    fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
                    blobs.push(name);
                    continue;
                }
                // (with a replica, the plain .rdata blob ends where the compiler's own .rdata and the replica begin, and
                // .rdata$r runs from the CodeView record's end to the section's end)
                let sec_end = s.va + s.rsize.min(s.vsize);
                let pieces = if replica_range.is_some() {
                    [(".qdata", start, dbg), (".rdata", dbg + dbg_size, start + size), (".rdata$r", cv + cv_size, sec_end)]
                } else {
                    [(".qdata", start, dbg), (".rdata", dbg + dbg_size, cv), (".rdata$r", cv + cv_size, start + size)]
                };
                let parts: Vec<Part> = pieces
                    .iter()
                    // (.qdata 16-aligned after the import address table, as retail's: 8 zero bytes after 0x820008b8)
                    .map(|&(n, a, b)| Part { name: n.into(), data: pe[a as usize..b as usize].to_vec(), uninitialized: 0, flags: (s.flags & !ALIGN_MASK) | if n == ".qdata" { 0x0050_0000 } else { ALIGN_4 }, comdat: None, relocations: Vec::new(), associative: None })
                    .collect();
                let symbols: Vec<(String, usize, u32)> = inside
                    .iter()
                    .filter_map(|&(n, a)| pieces.iter().position(|&(_, lo, hi)| lo <= a && a < hi).map(|k| (n.clone(), k, (a - pieces[k].1) as u32)))
                    .collect();
                eprintln!("rdata: .qdata {:#x}..{:#x}, debug directory {:#x}, .rdata ..{:#x}, CodeView {:#x}, .rdata$r ..{:#x}", start + BASE, dbg + BASE, dbg + BASE, cv + BASE, cv + BASE, start + size + BASE);
                fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
                blobs.push(name);
                continue;
            }
            // retail's thread-local template, cut around the sources' own thread-local datums: each gap a .tls$gNNNNN
            // piece of retail's bytes, each source datum (unit_data, renamed .tls$gNNNNN) between, so the linker's
            // grouped .tls holds every name at its retail offset (SECREL16 is relative to the output .tls, retail's va)
            if splice_data && s.name == ".tls" && tls_partition.iter().any(|p| matches!(p.kind, RegionKind::UnitData(..))) {
                let mut part_ranges: Vec<(i64, i64)> = Vec::new();
                let mut parts: Vec<Part> = Vec::new();
                for p in tls_partition.iter().filter(|p| matches!(p.kind, RegionKind::Gap)) {
                    let align_f = if p.lo == s.va { 0x0050_0000 } else { min_align_flag(p.lo, ALIGN_4) };
                    parts.push(Part {
                        name: format!(".tls$g{:05}", p.idx),
                        data: pe[p.lo as usize..p.hi as usize].to_vec(),
                        uninitialized: 0,
                        flags: (s.flags & !ALIGN_MASK & !UNINITIALIZED) | INITIALIZED | align_f,
                        comdat: None,
                        relocations: Vec::new(),
                        associative: None,
                    });
                    part_ranges.push((p.lo, p.hi));
                }
                let mut symbols: Vec<(String, usize, u32)> = Vec::new();
                for &(n, a) in &inside {
                    match part_ranges.iter().position(|&(lo, hi)| lo <= a && a < hi) {
                        Some(k) => symbols.push((n.clone(), k, (a - part_ranges[k].0) as u32)),
                        // (an absolute symbol would give SECREL16 a wrong offset: a name inside a source's datum is
                        // an error, not a fallback)
                        None => {
                            let owner = tls_partition.iter().find(|p| p.lo <= a && a < p.hi).map(|p| format!("{:?}", p.kind)).unwrap_or_default();
                            fail(&format!("wpl: .tls name {n} at {:#x} lies inside a source's thread-local datum ({owner}): give it that datum's name or its own // @address", a + BASE));
                        }
                    }
                }
                eprintln!("tls (spliced): {} gap parts, {} retail names", parts.len(), symbols.len());
                fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
                blobs.push(name);
                continue;
            }
            if splice_data && s.name == ".data" {
                let mut part_ranges: Vec<(i64, i64)> = Vec::new();
                let mut parts: Vec<Part> = Vec::new();
                for p in &data_partition {
                    if matches!(p.kind, RegionKind::Gap) {
                        let align_f = if p.idx == 0 { 0x0050_0000 } else { min_align_flag(p.lo, ALIGN_4) };
                        parts.push(Part {
                            name: format!(".data$g{:05}", p.idx),
                            data: pe[p.lo as usize..p.hi as usize].to_vec(),
                            uninitialized: 0,
                            flags: (s.flags & !ALIGN_MASK & !UNINITIALIZED) | INITIALIZED | align_f,
                            comdat: None,
                            relocations: Vec::new(),
                            associative: None,
                        });
                        part_ranges.push((p.lo, p.hi));
                    }
                }
                for (prefix, pieces) in [(".abss$g", &abss_partition), (".bss$g", &bss_partition)] {
                    for p in pieces {
                        if matches!(p.kind, RegionKind::Gap) {
                            let align_f = min_align_flag(p.lo, ALIGN_4);
                            parts.push(Part {
                                name: format!("{prefix}{:05}", p.idx),
                                data: Vec::new(),
                                uninitialized: (p.hi - p.lo) as u32,
                                flags: (s.flags & !ALIGN_MASK & !INITIALIZED) | UNINITIALIZED | align_f,
                                comdat: None,
                                relocations: Vec::new(),
                                associative: None,
                            });
                            part_ranges.push((p.lo, p.hi));
                        }
                    }
                }
                let mut symbols: Vec<(String, usize, u32)> = Vec::new();
                for &(n, a) in &inside {
                    if let Some(k) = part_ranges.iter().position(|&(lo, hi)| lo <= a && a < hi) {
                        symbols.push((n.clone(), k, (a - part_ranges[k].0) as u32));
                    } else {
                        slice_absolute.push((n.clone(), a + BASE));
                    }
                }
                eprintln!("data/bss (spliced): {} gap parts", parts.len());
                fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
                blobs.push(name);
                continue;
            }
            // (WPL_SLICE_DATA=lo-hi: a hole in retail's zeroed data, rvas, for a slice's own zeroed globals: the blob's
            // .bss ends at lo and resumes at hi as .bss$z, so the slice's compiled .bss, linked after the blobs, lands
            // between them; names retail has inside the hole are absolute symbols)
            let hole: Option<(i64, i64)> = std::env::var("WPL_SLICE_DATA").ok().and_then(|v| {
                let (a, b) = v.split_once('-')?;
                Some((i64::from_str_radix(a.trim_start_matches("0x"), 16).ok()?, i64::from_str_radix(b.trim_start_matches("0x"), 16).ok()?))
            });
            let bss_start = start + size;
            let mut parts = vec![Part { name: s.name.clone(), data: pe[start as usize..(start + size) as usize].to_vec(), uninitialized: 0, flags: s.flags, comdat: None, relocations: Vec::new(), associative: None }];
            let mut bss_pieces: Vec<(i64, i64, &str)> = Vec::new();
            if extra_size > 0 {
                match hole.filter(|&(lo, hi)| s.name == ".data" && bss_start <= lo && hi <= bss_start + extra_size) {
                    Some((lo, hi)) => {
                        bss_pieces.push((bss_start, lo, ".bss"));
                        bss_pieces.push((hi, bss_start + extra_size, ".bss$z"));
                    }
                    None => bss_pieces.push((bss_start, bss_start + extra_size, if s.name == ".data" { ".bss" } else { s.name.as_str() })),
                }
                for &(lo, hi, n) in &bss_pieces {
                    parts.push(Part { name: n.into(), data: Vec::new(), uninitialized: (hi - lo) as u32, flags: (s.flags & !INITIALIZED) | UNINITIALIZED, comdat: None, relocations: Vec::new(), associative: None });
                }
            }
            let mut symbols: Vec<(String, usize, u32)> = Vec::new();
            for &(n, a) in &inside {
                if a < bss_start {
                    symbols.push((n.clone(), 0, (a - start) as u32));
                } else if let Some(k) = bss_pieces.iter().position(|&(lo, hi, _)| lo <= a && a < hi) {
                    symbols.push((n.clone(), 1 + k, (a - bss_pieces[k].0) as u32));
                } else {
                    slice_absolute.push((n.clone(), a + BASE));
                }
            }
            if let Some((lo, hi)) = hole {
                eprintln!("slice: zeroed data {:#x}..{:#x} left to the slice's sources ({} retail names inside are absolute)", lo + BASE, hi + BASE, slice_absolute.len());
            }
            fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
        }
        blobs.push(name);
    }
    if let (Some((name, flags)), Some(p)) = (pdata_blob, pdata_section) {
        let mut data = Vec::new();
        let mut targets = Vec::new();
        for &(b, k) in pdata_entries.iter().filter(|(_, k)| !pdata_kept.contains(k)) {
            let at = p.va as usize + 8 * k;
            data.extend_from_slice(&pe[at..at + 8]);
            targets.push(format!("wpl_fn_{b:08x}"));
        }
        eprintln!(".pdata: {} retail entries with their code gaps, {} in the plain .pdata blob", pdata_kept.len(), targets.len());
        fs::write(work.join(&name), pdata_object(&data, &targets, flags)).unwrap();
    }
    fs::write(work.join("order.txt"), order.join("\n") + "\n").unwrap();

    // the program
    for stale in ["wpl.xex", "wpl.pe", "wpl.map", "wpl.xdb"] {
        let _ = fs::remove_file(work.join(stale));
    }
    let mut arguments: Vec<String> = [
        // (retail's stack reserve and commit, 0x10000 each; the linker's default is 0x40000)
        "/NOLOGO", "/LTCG", "/XEX:NO", "/OUT:wpl.pe", "/MAP:wpl.map", "/ENTRY:entry_point", "/NODEFAULTLIB", "/FIXED", "/STACK:0x10000,0x10000",
        "/BASE:0x82000000", "/ORDER:@order.txt", "/OPT:REF", "/OPT:NOICF", "/MERGE:.xedata=.XBLD", "/MERGE:.edata=.XBLD", "/MERGE:.wplt=.XBLD", "/MERGE:.CRT=.XBLD", "/MERGE:.xdata=.XBLD", "/MERGE:.wpld=.XBLD", "/MERGE:.wplw=.XBLD", "/MERGE:.wplb=.XBLD", "/INCLUDE:entry_point",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    arguments.push(format!("/PDBALTPATH:{PDB}"));
    for k in &replica_keeps {
        arguments.push(format!("/INCLUDE:{k}"));
    }
    for k in &hole_keeps {
        arguments.push(format!("/INCLUDE:{k}"));
    }
    if splice_holes.rm_plain_hi > 0 || !abss_partition.is_empty() {
        arguments.push("/MERGE:.abss=.bss".into());
    }
    arguments.extend(alternates.iter().map(|(a, b)| format!("/ALTERNATENAME:{a}={b}")));
    // (a placed name only when the probe map defines it, as for the exports)
    arguments.extend(order.iter().filter(|o| o.starts_with("gap_") || defined.is_empty() || defined.contains(o.as_str())).map(|o| format!("/INCLUDE:{o}")));
    // exported, as ltcg exports a component's callees: the rest of retail's program calls them too, so LTCG may not
    // specialize them for the callers it sees here (0x992b8 changed under 0x211ea8's calls)
    // (a name the probe map shows defined: an export of an undefined one is fatal, FUN_824831c0)
    // (not in a real link, WPL_IMPORTS: retail exports nothing, and imagexex refuses an image with an export table)
    if std::env::var("WPL_IMPORTS").is_err() {
        arguments.extend(placed.iter().filter(|(_, s)| defined.is_empty() || defined.contains(s.as_str())).map(|(_, s)| format!("/EXPORT:{s}")));
    }
    if objects.iter().any(|o| o.file_stem().is_some_and(|s| s == "bfb_alias")) {
        arguments.extend(alias_keep.iter().map(|k| format!("/INCLUDE:{k}")));
    }
    arguments.extend(blobs.iter().cloned());
    arguments.extend(absolute_object.iter().cloned());
    if !slice_absolute.is_empty() {
        slice_absolute.sort();
        slice_absolute.dedup();
        fs::write(work.join("wpl_slice_absolute.obj"), lift_rs::tools::ltcg::add_absolute(&coff(&[], &[]), &slice_absolute)).unwrap();
        arguments.push("wpl_slice_absolute.obj".into());
    }
    // a function some other source defines too (a helper or member a source carries for itself, 0x417c10 and
    // 0x417568 in the union): /FORCE:MULTIPLE keeps the first definition, so the owning record's object goes first
    // (the replica stays last)
    let duplicate = regex::Regex::new(r#"(?m)^(\S+\.obj) : error LNK2005: (?:"[^"]*" \((\S+)\)|(\S+)) already defined in (\S+\.obj)"#).unwrap();
    let mut owners: HashSet<String> = HashSet::new();
    for m in duplicate.captures_iter(&probe_log) {
        let name = m.get(2).or(m.get(3)).unwrap().as_str();
        if placed_data_syms.contains_key(name) {
            continue;
        }
        let owner = placed.iter().find(|(r, s)| s == name || address_names.get(r).is_some_and(|n| n == name)).map(|(r, _)| *r);
        if let Some(copy) = owner.and_then(|r| copy_of.get(&r)) {
            owners.insert(copy.file_stem().unwrap().to_string_lossy().to_string() + ".obj");
        }
    }
    if !owners.is_empty() {
        eprintln!("{} names defined twice; their owners' objects first: {:?}", duplicate.captures_iter(&probe_log).count(), owners);
        let (first, rest): (Vec<PathBuf>, Vec<PathBuf>) = objects.iter().cloned().partition(|o| o.file_name().is_some_and(|n| owners.contains(&*n.to_string_lossy())));
        objects = first.into_iter().chain(rest).collect();
    }
    // (WPL_OBJECTS_LAST=stem,..: these objects linked last, experiment: LTCG reads modules in link order, and a
    // scheduler tie in 0x941f0 flipped with one empty module more, 0x3da470's)
    if let Ok(v) = std::env::var("WPL_OBJECTS_FIRST") {
        let first: HashSet<String> = v.split(',').map(|s| format!("{s}.obj")).collect();
        let (head, rest): (Vec<PathBuf>, Vec<PathBuf>) = objects.iter().cloned().partition(|o| o.file_name().is_some_and(|n| first.contains(&*n.to_string_lossy())));
        objects = head.into_iter().chain(rest).collect();
    }
    if let Ok(v) = std::env::var("WPL_OBJECTS_LAST") {
        let last: HashSet<String> = v.split(',').map(|s| format!("{s}.obj")).collect();
        let (rest, tail): (Vec<PathBuf>, Vec<PathBuf>) = objects.iter().cloned().partition(|o| !o.file_name().is_some_and(|n| last.contains(&*n.to_string_lossy())));
        objects = rest.into_iter().chain(tail).collect();
    }
    // (WPL_LINK_LIBS=a.lib,b.lib: libraries on the link line, the XDK import libraries for real imports; full-image
    // build, docs/PLAN-clean-decomp.md)
    // (a real link, WPL_IMPORTS: .qdata in .rdata, as retail's link merged it)
    if std::env::var("WPL_IMPORTS").is_ok() {
        arguments.push("/MERGE:.qdata=.rdata".into());
    }
    if let Ok(v) = std::env::var("WPL_LINK_LIBS") {
        arguments.extend(v.split(',').filter(|l| !l.is_empty()).map(|l| windows(Path::new(l))));
    }
    arguments.push("/FORCE:MULTIPLE".into());
    // (WPL_IMPORTS=FILE: one import name a line, retail's import address table order; their __imp_ symbols first)
    if let Ok(p) = std::env::var("WPL_IMPORTS") {
        let names: Vec<String> = fs::read_to_string(p).unwrap_or_default().lines().filter(|l| !l.is_empty()).map(|l| format!("__imp_{l}")).collect();
        fs::write(work.join("wpl_imports.obj"), undefined_object(&names)).unwrap();
        arguments.push("wpl_imports.obj".into());
        // (each import kept by name: with no source referencing them, /OPT:REF dropped them all; a support function
        // referencing them added its own .pdata entry)
        arguments.extend(names.iter().map(|n| format!("/INCLUDE:{n}")));
    }
    if splice_data {
        let special: HashSet<PathBuf> = unit_data_objs
            .iter()
            .chain(unit_seh_objs.iter())
            .chain(unit_init_objs.iter())
            .cloned()
            .collect();
        let mut rest: Vec<PathBuf> = objects.into_iter().filter(|o| !special.contains(o)).collect();
        reorder_gl_objs(&mut rest, &sf_front_objs, &sf_bip_order, &tp_bridge_group);
        let mut ordered: Vec<PathBuf> = Vec::new();
        ordered.extend(unit_data_objs);
        ordered.extend(unit_seh_objs);
        ordered.extend(unit_init_objs);
        ordered.extend(rest);
        objects = ordered;
    }
    let nl_in_rdata_tail = replica_tail_objects.iter().any(|o| o.file_name().is_some_and(|n| n == "network_leaderboard.obj"));
    objects.extend(replica_tail_objects);
    if splice_holes.shared_bss_composed {
        for (group, late) in &shared_gl_order {
            if !late { continue; }
            let group: Vec<PathBuf> = group.iter().flat_map(|path| {
                if path == Path::new("@tp_vx_qos") { tp_bridge_group.clone() } else { vec![path.clone()] }
            }).collect();
            shared_bss::reorder_at_end(&mut objects, &group);
        }
    }
    // A sparse pool also constrains modules moved late for replica .rdata.
    for group in shared_gl_groups.iter().skip(splice_holes.shared_bss_source_order.len()) {
        shared_bss::reorder_at_last(&mut objects, group);
    }
    if nl_in_rdata_tail {
        for dep in ["online_service_record.obj", "saved_film.obj"] {
            if let Some(pos) = objects.iter().position(|o| {
                o.file_name().is_some_and(|n| n == dep)
                    && !o.parent().is_some_and(|p| p.ends_with("unit_data") || p.ends_with("unit_seh") || p.ends_with("unit_init"))
            }) {
                let moved = objects.remove(pos);
                objects.push(moved);
            }
        }
    }
    arguments.extend(objects.iter().map(|o| windows(o)));
    let linker = if !splice_holes.sparse_overlays.is_empty() || !icf_folds.is_empty() || !placed_init_dtors.is_empty() {
        // (the speculative link is the first step, LTCG's code generation; the split and the native relink follow
        // either way)
        match speculation {
            Some(s) => match spec_check(&s, &work, &root, &arguments, &probed) {
                Ok(()) => {
                    let log = s.run.join().unwrap_or_default();
                    let _ = fs::remove_file(work.join("sparse-ltcg.obj"));
                    let first = spec_adopt_sparse(&s.dir, &log, &work, &arguments);
                    match &first {
                        Some(_) => eprintln!("speculative final link: kept (started {:.1} s before this point)", s.started.elapsed().as_secs_f64()),
                        None => eprintln!("speculative final link: discarded (it made no object)"),
                    }
                    link_sparse_bss(&sh, &work, &arguments, &splice_holes.sparse_overlays, first, &gl_comdat_owners, &icf_folds, &placed_init_dtors, pe)
                }
                Err(why) => {
                    eprintln!("speculative final link: discarded ({why})");
                    let log = link_sparse_bss(&sh, &work, &arguments, &splice_holes.sparse_overlays, None, &gl_comdat_owners, &icf_folds, &placed_init_dtors, pe);
                    let _ = s.run.join();
                    log
                }
            },
            None => link_sparse_bss(&sh, &work, &arguments, &splice_holes.sparse_overlays, None, &gl_comdat_owners, &icf_folds, &placed_init_dtors, pe),
        }
    } else { match speculation {
        Some(s) => match spec_check(&s, &work, &root, &arguments, &probed) {
            Ok(()) => {
                let log = s.run.join().unwrap_or_default();
                match spec_adopt(&s.dir, &log, &work, &arguments) {
                    Some(log) => {
                        eprintln!("speculative final link: kept (started {:.1} s before this point)", s.started.elapsed().as_secs_f64());
                        log
                    }
                    None => {
                        eprintln!("speculative final link: discarded (it made no image)");
                        link(&sh, &work, "link.rsp", &arguments)
                    }
                }
            }
            Err(why) => {
                eprintln!("speculative final link: discarded ({why})");
                let log = link(&sh, &work, "link.rsp", &arguments);
                let _ = s.run.join();
                log
            }
        },
        None => link(&sh, &work, "link.rsp", &arguments),
    } };
    // (a fatal linker error can leave a partial image behind: the link failed all the same, LNK1000 in the full program)
    if linker.lines().any(|l| l.contains(" fatal error ")) {
        let errors: Vec<&str> = linker.lines().filter(|l| l.contains(" error ")).take(20).collect();
        fail(&format!("link failed: {}", errors.join("\n")));
    }
    let built = fs::read(work.join("wpl.pe")).unwrap_or_else(|_| fail(&format!("link failed:\n{}", linker.lines().filter(|l| !l.contains("warning C474")).take(40).collect::<Vec<_>>().join("\n"))));
    if spec_enabled() {
        spec_remember(&work, &root, &spec_entry, &arguments, &probed);
    }
    // the build stamp (WPL_STAMP=<tsv>: timestamp, pdb_guid, pdb_age): the link time and the PDB's identity, which no
    // build reproduces, set after the link as release builds set them (metadata, not code): the PE header's and each
    // debug directory entry's timestamp, and the CodeView record's GUID and age
    let built = match std::env::var("WPL_STAMP").ok().and_then(|p| fs::read_to_string(p).ok()) {
        Some(stamp) => {
            let field = |k: &str| stamp.lines().find_map(|l| l.strip_prefix(k).and_then(|v| v.strip_prefix('\t'))).map(|v| v.trim().to_string());
            let time = field("timestamp").and_then(|v| u32::from_str_radix(&v, 16).ok()).unwrap_or_else(|| fail("stamp: no timestamp"));
            let guid: Vec<u8> = field("pdb_guid").map(|v| (0..v.len() / 2).filter_map(|i| u8::from_str_radix(&v[2 * i..2 * i + 2], 16).ok()).collect()).unwrap_or_default();
            let age: u32 = field("pdb_age").and_then(|v| v.parse().ok()).unwrap_or_else(|| fail("stamp: no pdb_age"));
            if guid.len() != 16 {
                fail("stamp: pdb_guid is not 16 bytes");
            }
            let mut b = built;
            let e = u32::from_le_bytes(b[0x3c..0x40].try_into().unwrap()) as usize;
            b[e + 8..e + 12].copy_from_slice(&time.to_le_bytes());
            let directories = e + 24 + 96;
            let (rva, size) = (u32::from_le_bytes(b[directories + 48..directories + 52].try_into().unwrap()) as i64, u32::from_le_bytes(b[directories + 52..directories + 56].try_into().unwrap()) as usize);
            let raw = lift_rs::pe::pe_sections(&b).into_iter().find(|s| s.va <= rva && rva < s.va + s.rsize).map(|s| (rva - s.va + s.raw) as usize);
            for k in (0..size / 28).filter(|_| raw.is_some()) {
                let d = raw.unwrap() + 28 * k;
                b[d + 4..d + 8].copy_from_slice(&time.to_le_bytes());
                let pointer = u32::from_le_bytes(b[d + 24..d + 28].try_into().unwrap()) as usize;
                if u32::from_le_bytes(b[d + 12..d + 16].try_into().unwrap()) == 2 && &b[pointer..pointer + 4] == b"RSDS" {
                    b[pointer + 4..pointer + 20].copy_from_slice(&guid);
                    b[pointer + 20..pointer + 24].copy_from_slice(&age.to_le_bytes());
                }
            }
            fs::write(work.join("wpl.pe"), &b).unwrap();
            b
        }
        None => built,
    };
    // an @rdata unit's named constant LTCG kept as its value's datum (redirect_unit_constants): a placed function loads
    // a candidate's value from outside retail's .rdata, at an address its retail copy does not load. The units'
    // constants of that value then read the replica's datums, on a relink of their own (not a layout try: a judge
    // allows one of those; WPL_UNIT_CONSTANTS only grows, so this ends)
    if !unit_constants.is_empty() {
        let linked_image = mapped(&built);
        let rdata_range = image.sections.iter().find(|s| s.name == ".rdata").map(|s| (s.va, s.va + s.vsize));
        let values: HashSet<(u64, bool)> = unit_constants.iter().map(|(_, _, bits, double, _)| (*bits, *double)).collect();
        // (only a function the map puts at its retail address: behind one linked at another size the rest is shifted,
        // and its loads compared at retail's addresses are another function's)
        let linked_at: HashMap<String, i64> = {
            let map = fs::read_to_string(work.join("wpl.map")).unwrap_or_default();
            let mut at: HashMap<String, i64> = HashMap::new();
            for l in map.lines() {
                let w: Vec<&str> = l.split_whitespace().collect();
                if let Some(a) = (w.len() >= 3 && w[0].contains(':')).then(|| i64::from_str_radix(w[2], 16).ok()).flatten() {
                    let e = at.entry(w[1].to_string()).or_insert(a - BASE);
                    *e = (*e).min(a - BASE);
                }
            }
            at
        };
        let mut moved: HashSet<(u64, bool)> = HashSet::new();
        for (r, s) in &placed {
            if linked_at.get(s.as_str()) != Some(r) {
                continue;
            }
            let Some(&n) = extents.get(r) else { continue };
            let (mut ours, mut theirs) = (BTreeMap::new(), BTreeMap::new());
            scan_constants(&linked_image, *r, n, &mut ours);
            scan_constants(pe, *r, n, &mut theirs);
            for (&a, &(_, k)) in &ours {
                if !matches!(k, 'f' | 'd') || theirs.contains_key(&a) || rdata_range.is_some_and(|(lo, hi)| lo <= a && a < hi) {
                    continue;
                }
                let at = a as usize;
                let value = if k == 'd' {
                    linked_image.get(at..at + 8).map(|b| (u64::from_be_bytes(b.try_into().unwrap()), true))
                } else {
                    linked_image.get(at..at + 4).map(|b| (u32::from_be_bytes(b.try_into().unwrap()) as u64, false))
                };
                if let Some(v) = value.filter(|v| values.contains(v)) {
                    moved.insert(v);
                }
            }
        }
        let known: HashSet<String> = std::env::var("WPL_UNIT_CONSTANTS").unwrap_or_default().split(' ').filter(|k| !k.is_empty()).map(String::from).collect();
        // (of a moved value's candidates, the one c2 meets first: the lowest unit, last in link order. The others of the
        // value stay as written (most such constants are not kept, and rewriting one changes its unit's code); the
        // next link names another only if the value still moves)
        let mut fresh: Vec<String> = Vec::new();
        for value in &moved {
            let first = unit_constants
                .iter()
                .filter(|(k, _, bits, double, _)| (*bits, *double) == *value && !known.contains(k))
                .min_by_key(|(k, _, _, _, unit_lo)| (*unit_lo, k.clone()));
            if let Some((k, ..)) = first {
                fresh.push(k.clone());
            }
        }
        fresh.sort();
        fresh.dedup();
        if !fresh.is_empty() {
            eprintln!("layout: {} @rdata unit constants took their value's literals out of retail's .rdata: read from the replica next ({})", fresh.len(), fresh.join(" "));
            eprintln!("layout: this costs one more whole link on every build; when a build that passes names the same constants each time, write `pooled` after the address on their `// @rdata 0xADDR` lines");
            let mut all: Vec<String> = known.into_iter().chain(fresh).collect();
            all.sort();
            let mut command = std::process::Command::new(std::env::current_exe().unwrap());
            command.args(std::env::args().skip(1)).env("WPL_UNIT_CONSTANTS", all.join(" "));
            // (the sources changed: the probe runs again)
            command.env_remove("WPL_REUSE_PROBE");
            reexec(&mut command);
        }
    }
    // retail's layout, measured on this link and corrected by a re-exec (at most three links): the replica where
    // retail's bytes are (the compiler's own plain .rdata and more section headers move it: WPL_RDATA_EXTRA reserves
    // that much), .pdata no longer than retail's (the compiled functions' entries come on top of retail's:
    // WPL_PDATA_EXTRA shortens retail's), and each placed function's retail successor where retail has it (a placed
    // function longer or shorter than retail's moves everything after it: WPL_SIZES gives the next gap its start)
    {
        let tries: u32 = std::env::var("WPL_LAYOUT_TRY").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
        let map = fs::read_to_string(work.join("wpl.map")).unwrap_or_default();
        let ours_sections = lift_rs::pe::pe_sections(&built);
        let mut envs: Vec<(String, String)> = Vec::new();
        if let Some((low, _)) = replica_range {
            let rdata_va = ours_sections.iter().find(|s| s.name == ".rdata").map(|s| s.va);
            let first = map.lines().find_map(|l| {
                let w: Vec<&str> = l.split_whitespace().collect();
                (w.len() >= 3 && w[2] == ".rdata$a00000").then(|| i64::from_str_radix(w[0].split(':').nth(1)?, 16).ok()).flatten()
            });
            if let (Some(va), Some(offset)) = (rdata_va, first) {
                let shift = va + offset - low;
                if shift != 0 {
                    eprintln!("layout: the replica at {:#x}, retail {:#x} (reserve {rdata_reserve})", va + offset + BASE, low + BASE);
                    if rdata_reserve + shift > 0 {
                        envs.push(("WPL_RDATA_EXTRA".into(), (rdata_reserve + shift).to_string()));
                    }
                }
            }
        }
        if std::env::var("WPL_IMPORTS").is_err() {
            if let (Some(o), Some(r)) = (ours_sections.iter().find(|s| s.name == ".pdata"), image.sections.iter().find(|s| s.name == ".pdata")) {
                if o.vsize != r.vsize {
                    eprintln!("layout: .pdata {:#x} bytes, retail {:#x} (reserve {pdata_reserve})", o.vsize, r.vsize);
                    envs.push(("WPL_PDATA_EXTRA".into(), (pdata_reserve + o.vsize - r.vsize).max(0).to_string()));
                }
            }
        }
        // a placed function retail's copy of which has an exception prefix, compiled without one (its handler word
        // is not in front of it here): it starts at its symbol in the next link (0x1b61b0 linked 8 bytes early)
        {
            let linked_image = mapped(&built);
            let mut missing: Vec<i64> = noprefix.iter().copied().collect();
            let symbol_at: HashMap<&str, i64> = map.lines().filter_map(|l| { let w: Vec<&str> = l.split_whitespace().collect(); (w.len() >= 3 && w[0].contains(':')).then(|| Some((w[1], i64::from_str_radix(w[2], 16).ok()? - BASE))).flatten() }).collect();
            for (r, s) in &placed {
                if begin[r] != r - 8 {
                    continue;
                }
                let Some(&at) = symbol_at.get(s.as_str()) else { continue };
                // (without a prefix of its own the 8 bytes in front of it are the gap's last, retail's at rva-16: a
                // prefix has some handler word, retail's 0x8270d644 or another, 0x8270d64c at 0x1b61b0)
                let bytes8 = |m: &[u8], a: i64| m.get(a as usize..a as usize + 8).map(|w| w.to_vec());
                if bytes8(&linked_image, at - 8) == bytes8(pe, r - 16) && bytes8(pe, r - 16) != bytes8(pe, r - 8) {
                    missing.push(*r);
                }
            }
            if missing.len() > noprefix.len() {
                eprintln!("layout: {} placed functions compiled without retail's exception prefix", missing.len() - noprefix.len());
                envs.push(("WPL_NOPREFIX".into(), missing.iter().map(|r| format!("{r:x}")).collect::<Vec<_>>().join(",")));
            }
        }
        // each placed function's linked size from its start (exception prefix included) to the next item in order
        // (a name at two addresses, a static copy at the image's end besides the placed one: the lower, the placed)
        let mut addresses: HashMap<&str, i64> = HashMap::new();
        for l in map.lines() {
            let w: Vec<&str> = l.split_whitespace().collect();
            if let Some(a) = (w.len() >= 3 && w[0].contains(':')).then(|| i64::from_str_radix(w[2], 16).ok()).flatten() {
                let e = addresses.entry(w[1]).or_insert(a - BASE);
                *e = (*e).min(a - BASE);
            }
        }
        let placed_by_symbol: HashMap<&str, i64> = placed.iter().map(|(r, s)| (s.as_str(), *r)).collect();
        // a placed function's name the map lists at two addresses: another source's copy the probe did not report
        // (native COMDATs raise no duplicate warning; 0x5dce20 carried png_crc_finish, linked after .text's end): deduplicated
        // on the next link, whose probe runs again
        let mut seen_at: HashMap<&str, HashSet<i64>> = HashMap::new();
        for l in map.lines() {
            let w: Vec<&str> = l.split_whitespace().collect();
            if w.len() >= 3 && w[0].contains(':') && placed_by_symbol.contains_key(w[1]) {
                if let Ok(a) = i64::from_str_radix(w[2], 16) {
                    seen_at.entry(w[1]).or_default().insert(a);
                }
            }
        }
        let known_dedup: HashSet<String> = std::env::var("WPL_DEDUP").unwrap_or_default().split(' ').filter(|n| !n.is_empty()).map(String::from).collect();
        let mut twice: Vec<String> = seen_at.iter().filter(|(n, a)| a.len() > 1 && !known_dedup.contains(**n)).map(|(n, _)| n.to_string()).collect();
        twice.sort();
        if !twice.is_empty() {
            eprintln!("layout: {} placed names defined twice: deduplicated", twice.len());
            let mut all: Vec<String> = known_dedup.iter().cloned().collect();
            all.extend(twice.iter().cloned());
            all.sort();
            envs.push(("WPL_DEDUP".into(), all.join(" ")));
        }
        let mut sizes: Vec<(i64, i64)> = Vec::new();
        let mut differ = 0;
        let mut bumped: Vec<i64> = Vec::new();
        // each function's own length as .pdata gives it (begin rva -> bytes), ours and retail's: a size measured to the
        // next item counts the alignment padding, which moves with the function, so a neighbour moved by a too-long
        // function measured too long itself and went to retail's bytes too, a cascade that depended on the seed
        let pdata_lengths = |image: &[u8]| -> HashMap<i64, i64> {
            let mm = mapped(image);
            let m = &mm;
            lift_rs::pe::pe_sections(image)
                .iter()
                .filter(|s| s.name == ".pdata")
                .flat_map(|s| {
                    let (a, n) = (s.va as usize, s.vsize.min(s.rsize) as usize);
                    (0..n / 8).filter_map(move |k| {
                        let e = a + 8 * k;
                        let begin = u32::from_be_bytes(m.get(e..e + 4)?.try_into().ok()?) as i64 - BASE;
                        let packed = u32::from_be_bytes(m.get(e + 4..e + 8)?.try_into().ok()?);
                        (begin > 0).then_some((begin, (((packed >> 8) & 0x3f_ffff) * 4) as i64))
                    }).collect::<Vec<_>>()
                })
                .collect()
        };
        let ours_len = pdata_lengths(&built);
        let retail_len = pdata_lengths(pe);
        for (k, item) in order.iter().enumerate() {
            let Some(r) = placed_by_symbol.get(item.as_str()) else { continue };
            let (Some(&at), Some(&next)) = (addresses.get(item.as_str()), order.get(k + 1).and_then(|n| addresses.get(n.as_str()))) else { continue };
            // (to where the next item starts: a placed function with an exception prefix starts 8 bytes before its
            // symbol, so 0x1b5ef8 measured 8 too long and moved everything after 0x1b61b0)
            let next = next - order.get(k + 1).and_then(|n| placed_by_symbol.get(n.as_str())).map_or(0, |q| q - begin[q]);
            let size = next - (at - (r - begin[r]));
            // (the next item of the same section: the last function of a section is followed by the next section's)
            if size <= 0 || (size - (reach[r] - begin[r])).abs() > 0x1000 {
                continue;
            }
            // (against the size this link assumed: retail's, or what an earlier link measured)
            if size != sizes_known.get(r).copied().unwrap_or(reach[r] - begin[r]) {
                differ += 1;
            }
            // (whatever follows: a gap of retail's bytes moves too, and the functions in it with it, calls to 0x501138 went 8
            // bytes late behind a too-long 0x5010xx)
            let own = match (addresses.get(item.as_str()).and_then(|a| ours_len.get(a)), retail_len.get(r)) {
                (Some(&o), Some(&t)) => o != t,
                _ => size != reach[r] - begin[r],
            };
            if own {
                bumped.push(*r);
            }
            sizes.push((*r, size));
        }
        if !bumped.is_empty() {
            eprintln!("layout: {} placed functions at another size than retail's move what follows them: retail's bytes instead", bumped.len());
            let mut all: Vec<String> = std::env::var("WPL_RESIZED").unwrap_or_default().split(',').filter(|s| !s.is_empty()).map(String::from).collect();
            all.extend(bumped.iter().map(|r| format!("{r:x}")));
            envs.push(("WPL_RESIZED".into(), all.join(",")));
        }
        // functions past retail's .text end (copies, out-of-line inline members): they move BINK and every Bink function
        // with it; the next link wraps their definitions for after the image (WPL_TAIL, stem:name)
        if let (Some(o), Some(r)) = (ours_sections.iter().find(|s| s.name == ".text"), image.sections.iter().find(|s| s.name == ".text")) {
            let (end, ours_end) = (r.va + r.vsize, o.va + o.vsize);
            if ours_end > end && std::env::var("WPL_NO_TAIL").is_err() {
                let known: HashSet<String> = std::env::var("WPL_TAIL").unwrap_or_default().split(' ').filter(|e| !e.is_empty()).map(String::from).collect();
                let mut found: Vec<String> = Vec::new();
                for l in map.lines() {
                    let w: Vec<&str> = l.split_whitespace().collect();
                    if w.len() < 5 || !w[0].contains(':') || !w[3..w.len() - 1].contains(&"f") {
                        continue;
                    }
                    let Ok(a) = i64::from_str_radix(w[2], 16) else { continue };
                    let obj = w[w.len() - 1];
                    if a - BASE < end || a - BASE >= ours_end || obj.starts_with("blob_") || !obj.ends_with(".obj") {
                        continue;
                    }
                    let e = format!("{}:{}", obj.trim_end_matches(".obj"), w[1]);
                    if !known.contains(&e) {
                        found.push(e);
                    }
                }
                if !found.is_empty() {
                    eprintln!("layout: .text {:#x} bytes past retail's end: {} functions there wrapped for after the image next", ours_end - end, found.len());
                    let mut all: Vec<String> = known.into_iter().collect();
                    all.extend(found);
                    all.sort();
                    envs.push(("WPL_TAIL".into(), all.join(" ")));
                }
            }
        }
        if differ > 0 {
            eprintln!("layout: {differ} placed functions linked at another size than this link assumed");
            let path = work.join("sizes.tsv");
            let mut all = sizes_known.clone();
            all.extend(sizes.iter().copied());
            fs::write(&path, all.iter().map(|(r, n)| format!("{r:x}\t{n}\n")).collect::<String>()).unwrap();
            envs.push(("WPL_SIZES".into(), path.to_string_lossy().into_owned()));
        }
        // (at most WPL_LAYOUT_TRIES relinks, default 10: the whole program converged 195, 37, 17, 9, 8, 5 sizes)
        let most: u32 = std::env::var("WPL_LAYOUT_TRIES").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
        // (a layout still changing at the last try: the rows are not the layout's fixed point; said in the rows' summary)
        if !envs.is_empty() && tries >= most {
            eprintln!("layout: NOT CONVERGED after {most} relinks ({} changes pending): rows from an unsettled layout", envs.len());
        }
        if !envs.is_empty() && tries < most {
            save_layout(&work, &envs);
            let mut command = std::process::Command::new(std::env::current_exe().unwrap());
            command.env("WPL_LAYOUT_TRY", (tries + 1).to_string()).args(std::env::args().skip(1));
            // (functions newly left to retail's bytes change what the program defines: the probe runs again)
            if bumped.is_empty() && twice.is_empty() {
                command.env("WPL_REUSE_PROBE", "1");
            } else {
                // (and not inherited from the run that re-executed this one)
                command.env_remove("WPL_REUSE_PROBE");
            }
            for (k, v) in &envs {
                command.env(k, v);
            }
            reexec(&mut command);
        }
    }
    // retail's sections where retail has them: a section that moved shifts everything in it (e.g. sources' own data
    // in .rdata$cwpl past .rdata's end moves .text by 64 KB, 0x19dd48)
    {
        let ours_sections = lift_rs::pe::pe_sections(&built);
        for s in &image.sections {
            if let Some(o) = ours_sections.iter().find(|o| o.name == s.name) {
                if o.va != s.va {
                    eprintln!("layout: {} at {:#x}, retail {:#x}", s.name, o.va + BASE, s.va + BASE);
                }
            }
            if s.name == ".rdata" {
                if let Some(o) = ours_sections.iter().find(|o| o.name == ".rdata").filter(|o| o.vsize > s.vsize) {
                    eprintln!("layout: .rdata {:#x} bytes longer than retail's", o.vsize - s.vsize);
                }
            }
        }
    }
    for l in linker.lines().filter(|l| l.contains(" error ") || l.contains("LNK")) {
        eprintln!("linker: {l}");
    }

    // Native SEH entries share their parent's section: never order or cut them separately.
    // Report their real map symbols only after layout has converged, with the usual byte checks.
    // (also listed in native-seh-funclets.tsv beside the per-function table: compiler-emitted entries, not source
    // functions, which census does not count as unnamed definitions)
    let native_seh_rows: String = std::iter::once("rva\tsymbol\n".to_string())
        .chain(native_seh_funclets.iter().map(|(r, s)| format!("0x{r:x}\t{s}\n")))
        .collect();
    placed.extend(native_seh_funclets);
    placed.sort_by_key(|(rva, _)| *rva);

    // compare raw
    let ours = mapped(&built);
    // the image against retail's, section by section (WPL_IMAGE_REPORT=1 or --stubs-only): differing bytes of each
    // section's initialized part and whether its address and size agree
    if stubs_only || std::env::var("WPL_IMAGE_REPORT").is_ok() {
        let theirs = pe;
        let ours_sections = lift_rs::pe::pe_sections(&built);
        let mut total = 0usize;
        for s in &image.sections {
            let Some(o) = ours_sections.iter().find(|o| o.name == s.name) else {
                eprintln!("image: {} missing", s.name);
                continue;
            };
            let n = s.rsize.min(s.vsize) as usize;
            let (a, b) = (s.va as usize, o.va as usize);
            let differ = (0..n).filter(|&k| theirs.get(a + k) != ours.get(b + k)).count();
            total += differ;
            eprintln!("image: {:<9} va {:#x}{} size {:#x}{} {} bytes differ", s.name, s.va + BASE, if o.va != s.va { format!(" (ours {:#x})", o.va + BASE) } else { String::new() }, s.vsize, if o.vsize != s.vsize { format!(" (ours {:#x})", o.vsize) } else { String::new() }, differ);
        }
        eprintln!("image: {total} bytes differ in all");
    }
    let at = |m: &[u8], a: i64, n: i64| -> Vec<u8> { m.get(a as usize..(a + n) as usize).map(|s| s.to_vec()).unwrap_or_default() };
    let mut linked: HashMap<String, i64> = HashMap::new();
    for line in fs::read_to_string(work.join("wpl.map")).unwrap_or_default().lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() >= 3 && w[0].contains(':') {
            if let Ok(v) = i64::from_str_radix(w[2], 16) {
                linked.insert(w[1].to_string(), v - BASE);
            }
        }
    }
    // immediate_only: differing words whose opcode and registers agree (a base or offset, e.g. the pool base LTCG picks)
    // scaffolding: the transformations its source needed (none: "-"; see `scaffold`)
    let tags = |rva: i64| functions.get(&rva).and_then(|f| scaffold.get(&f.source)).filter(|t| !t.is_empty()).map(|t| t.iter().copied().collect::<Vec<_>>().join(",")).unwrap_or_else(|| "-".into());
    let mut rows = String::from("rva\tsymbol\tlinked\tdiffering_words\tfirst\timmediate_only\tscaffolding\town_data_refs\n");
    let (mut identical, mut moved) = (0, 0);
    // A unit's own data (globals it defines) is linked at the end of the image (merged into .XBLD) until the final link
    // lays data out (docs/PLAN-clean-decomp.md): a differing word is explained when it is part of an address formed by
    // `lis` plus a D-form (addi, load, store) that reaches the unit's data in our image and retail's data in retail's,
    // and our address maps to the same retail address wherever it is formed (one mapping for the whole build). Nothing
    // else is forgiven; the position itself is checked by the final link.
    let own_region: Option<(i64, i64)> = lift_rs::pe::pe_sections(&built).into_iter().find(|s| s.name == ".XBLD").map(|s| (s.va, s.va + s.vsize.max(s.rsize)));
    let code_ranges: Vec<(i64, i64)> = image.sections.iter().filter(|s| s.flags & CODE != 0).map(|s| (s.va, s.va + s.vsize)).collect();
    let mut own_map: HashMap<i64, i64> = HashMap::new();
    let mut own_back: HashMap<i64, i64> = HashMap::new();
    let mut explain = |a: &[u8], b: &[u8], diffs: &[i64]| -> Option<usize> {
        let (lo, hi) = own_region?;
        let word = |m: &[u8], k: usize| u32::from_be_bytes(m[4 * k..4 * k + 4].try_into().unwrap());
        let n = a.len().min(b.len()) / 4;
        let (mut hi_a, mut hi_b): (HashMap<u32, (usize, i64)>, HashMap<u32, (usize, i64)>) = (HashMap::new(), HashMap::new());
        let mut explained: HashSet<usize> = HashSet::new();
        let mut refs = 0usize;
        for k in 0..n {
            let (wa, wb) = (word(a, k), word(b, k));
            let (op, rt, ra) = (wa >> 26, (wa >> 21) & 31, (wa >> 16) & 31);
            // the same instruction shape on both sides, or nothing to explain here
            if op == 18 {
                if (wa & 1) != 0 || (wb & 1) != 0 {
                    for v in [0u32, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] {
                        hi_a.remove(&v);
                        hi_b.remove(&v);
                    }
                }
                continue;
            }
            if wb >> 26 != op || (wb >> 21) & 31 != rt || (wb >> 16) & 31 != ra {
                if !matches!(op, 10 | 11 | 16 | 19 | 36 | 38 | 44 | 52 | 54) {
                    hi_a.remove(&rt);
                    hi_b.remove(&rt);
                }
                continue;
            }
            if op == 15 && ra == 0 {
                hi_a.insert(rt, (k, ((wa & 0xffff) as i64) << 16));
                hi_b.insert(rt, (k, ((wb & 0xffff) as i64) << 16));
                continue;
            }
            let dform = op == 14 || (32..=55).contains(&op);
            if dform && ra != 0 {
                if let (Some(&(ja, ha)), Some(&(_, hb))) = (hi_a.get(&ra), hi_b.get(&ra)) {
                    let sx = |w: u32| ((w & 0xffff) as i16) as i64;
                    let (ea, eb) = ((ha + sx(wa)) & 0xffff_ffff, (hb + sx(wb)) & 0xffff_ffff);
                    let (ra_, rb_) = (ea - BASE, eb - BASE);
                    if ea != eb {
                        let ours_own = lo <= ra_ && ra_ < hi;
                        let retail_data = rb_ >= 0 && rb_ < 0x0130_0000 && !code_ranges.iter().any(|&(s, e)| s <= rb_ && rb_ < e);
                        let consistent = own_map.get(&ra_).map_or(true, |&r| r == rb_) && own_back.get(&rb_).map_or(true, |&o| o == ra_);
                        if !(ours_own && retail_data && consistent) {
                            return None;
                        }
                        own_map.insert(ra_, rb_);
                        own_back.insert(rb_, ra_);
                        explained.insert(k);
                        explained.insert(ja);
                        refs += 1;
                    }
                }
            }
            // anything but a store/branch/compare may write rt: what we knew of it is gone
            if !matches!(op, 10 | 11 | 16 | 19 | 36 | 38 | 44 | 52 | 54) {
                hi_a.remove(&rt);
                hi_b.remove(&rt);
            }
        }
        diffs.iter().all(|&k| explained.contains(&(k as usize))).then_some(refs)
    };
    for (rva, symbol) in &placed {
        let size = extents[rva];
        let (a, b) = (at(&ours, *rva, size), at(pe, *rva, size));
        let mut words: Vec<i64> = (0..size / 4).filter(|k| a.get(4 * *k as usize..4 * *k as usize + 4) != b.get(4 * *k as usize..4 * *k as usize + 4)).collect();
        let own_refs = if words.is_empty() { 0 } else { explain(&a, &b, &words).unwrap_or(0) };
        if own_refs > 0 {
            words.clear();
        }
        let where_linked = linked.get(symbol).copied();
        if where_linked != Some(*rva) {
            moved += 1;
        }
        if words.is_empty() && where_linked == Some(*rva) {
            identical += 1;
        }
        rows.push_str(&format!(
            "0x{rva:x}\t{symbol}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            where_linked.map(|v| format!("0x{v:x}")).unwrap_or("?".into()),
            words.len(),
            words.first().map(|k| format!("0x{:x}", BASE + rva + 4 * k)).unwrap_or_default(),
            words.iter().filter(|&&k| a.get(4 * k as usize..4 * k as usize + 2) == b.get(4 * k as usize..4 * k as usize + 2)).count(),
            tags(*rva),
            own_refs
        ));
    }
    // the units' own data the code reaches: each datum that starts at a named symbol, over the bytes up to the next
    // symbol of the map, against retail's at the mapped address; a word pointing into the units' own data counts as equal
    // when the mapping takes it to retail's word (a file-local datum has no symbol in the map: counted, not checked)
    if !own_map.is_empty() {
        let mut starts: Vec<i64> = linked.values().copied().filter(|&v| own_region.is_some_and(|(lo, hi)| lo <= v && v < hi)).collect();
        starts.sort();
        starts.dedup();
        let (mut checked, mut bytes, mut differ, mut unnamed) = (0usize, 0i64, 0usize, 0usize);
        for (&l, &r) in &own_map {
            let Ok(k) = starts.binary_search(&l) else {
                unnamed += 1;
                continue;
            };
            let end = starts.get(k + 1).copied().unwrap_or(l + 4).min(own_region.unwrap().1);
            let n = (end - l).min(0x10000);
            let (ours_d, theirs) = (at(&ours, l, n), at(pe, r, n));
            let mut bad = 0usize;
            for w in (0..n.min(ours_d.len() as i64).min(theirs.len() as i64)).step_by(4) {
                let (x, y) = (&ours_d[w as usize..(w as usize + 4).min(ours_d.len())], &theirs[w as usize..(w as usize + 4).min(theirs.len())]);
                if x == y {
                    continue;
                }
                let (xv, yv) = (u32::from_be_bytes(x.try_into().unwrap_or([0; 4])) as i64 - BASE, u32::from_be_bytes(y.try_into().unwrap_or([0; 4])) as i64 - BASE);
                if own_map.get(&xv) == Some(&yv) {
                    continue;
                }
                bad += 1;
            }
            checked += 1;
            bytes += n;
            if bad > 0 {
                differ += 1;
                eprintln!("own data: {:#x} (ours {:#x}): {bad} words differ from retail", r + BASE, l + BASE);
            }
        }
        eprintln!("own data: {checked} datums checked ({bytes} bytes), {differ} differ; {unnamed} referenced addresses not at a named datum (unchecked)");
    }
    // a funclet: its bytes where its parent's code put them (linked: the parent's address plus its offset)
    for (&f, p) in &funclets {
        let (Some(size), Some((_, parent))) = (extents.get(&f).copied().or_else(|| records[&f]["size"].as_i64()), placed.iter().find(|(r, _)| r == p)) else { continue };
        let (a, b) = (at(&ours, f, size), at(pe, f, size));
        let words: Vec<i64> = (0..size / 4).filter(|k| a.get(4 * *k as usize..4 * *k as usize + 4) != b.get(4 * *k as usize..4 * *k as usize + 4)).collect();
        let where_linked = linked.get(parent).map(|v| v + f - p);
        rows.push_str(&format!(
            "0x{f:x}\t{parent}+0x{:x}\t{}\t{}\t{}\n",
            f - p,
            where_linked.map(|v| format!("0x{v:x}")).unwrap_or("?".into()),
            words.len(),
            words.first().map(|k| format!("0x{:x}", BASE + f + 4 * k)).unwrap_or_default()
        ));
    }
    // a record not placed (its source did not compile, or no extent): reported, not silently left out
    for (r, f) in functions.iter().filter(|(r, f)| f.record && !funclets.contains_key(r) && !placed.iter().any(|(p, _)| p == *r)) {
        rows.push_str(&format!("0x{r:x}\t{}\tunplaced\t?\t\n", f.symbol.clone().unwrap_or_default()));
    }
    // the owned datums: the copy's bytes (NAME_wpldef_<va>, at the end of the image) against retail's at va, over the
    // size the directive gives, else up to the next symbol the map lists
    {
        let map = fs::read_to_string(work.join("wpl.map")).unwrap_or_default();
        let linked = mapped(&built);
        let mut at: Vec<(i64, String)> = map
            .lines()
            .filter_map(|l| {
                let w: Vec<&str> = l.split_whitespace().collect();
                (w.len() >= 3 && w[0].contains(':')).then(|| Some((i64::from_str_radix(w[2], 16).ok()? - BASE, w[1].to_string()))).flatten()
            })
            .collect();
        at.sort();
        for (rva, name, size) in &owned_data {
            let tag = format!("{name}_wpldef_{:x}", rva + BASE);
            let Some(k) = at.iter().position(|(_, n)| n.contains(&tag)) else {
                rows.push_str(&format!("0x{rva:x}\t{name}\tdata: no copy\t?\t\n"));
                continue;
            };
            let a = at[k].0;
            let n = size.unwrap_or_else(|| at.iter().map(|(x, _)| *x).find(|&x| x > a).map_or(4, |x| x - a));
            let ours = linked.get(a as usize..(a + n) as usize);
            let theirs = pe.get(*rva as usize..(rva + n) as usize);
            let differing = match (ours, theirs) {
                (Some(o), Some(t)) => o.iter().zip(t).filter(|(x, y)| x != y).count().to_string(),
                _ => "?".to_string(),
            };
            rows.push_str(&format!("0x{rva:x}\t{name}\tdata {n} bytes\t{differing}\t\n"));
        }
    }
    for (r, s) in &uncompiled {
        rows.push_str(&format!("0x{r:x}\t{s}\tuncompiled\t?\t\n"));
    }
    for (r, s) in &resized {
        rows.push_str(&format!("0x{r:x}\t{s}\tresized\t?\t\n"));
    }
    // the layout this run used, for a later --seed (a run that needed no re-exec wrote none, and the next started cold)
    save_layout(&work, &[]);
    let out = out.unwrap_or_else(|| work.join("wpl.tsv"));
    let rows = restore_file_local(&rows, &file_local_names);
    fs::write(&out, &rows).unwrap();
    fs::write(out.with_file_name("native-seh-funclets.tsv"), &native_seh_rows).unwrap();
    if let Some((low, high)) = replica_range {
        let (a, b) = (at(&ours, low, high - low), at(pe, low, high - low));
        let differing = a.iter().zip(&b).filter(|(x, y)| x != y).count() + a.len().abs_diff(b.len());
        eprintln!("replica .rdata {:#x}..{:#x}: {differing} bytes differ from retail", low + BASE, high + BASE);
    }
    let seeds_identical = seeds.iter().filter(|r| rows.contains(&format!("0x{:x}\t", r))).count();
    let _ = seeds_identical;
    eprintln!("{identical}/{} placed functions identical, {moved} not at their retail address; per function: {}", placed.len(), out.display());
    // the retry: plain-compile records that differ at their own address, again with all their callees unknown to
    // LTCG (as a native copy's would be); the better program's rows stand (WPL_NO_RETRY=1: none)
    let identical_rows = |rows: &str| rows.lines().skip(1).filter(|l| {
        let w: Vec<&str> = l.split('\t').collect();
        w.len() >= 4 && w[3] == "0" && w[2] == w[0]
    }).count();
    let candidates: Vec<String> = rows
        .lines()
        .skip(1)
        .filter_map(|l| {
            let w: Vec<&str> = l.split('\t').collect();
            let r = i64::from_str_radix(w.first()?.trim_start_matches("0x"), 16).ok()?;
            (w.len() >= 4 && w[2] == w[0] && w[3] != "0" && w[3] != "?" && records.get(&r).is_some_and(|v| v["comparison"] == "anchored_relocation"))
                .then(|| w[0].to_string())
        })
        .collect();
    if !candidates.is_empty() && std::env::var("WPL_UNKNOWN_CALLEES").is_err() && std::env::var("WPL_NO_RETRY").is_err() {
        // two retries: their callees unknown (0x482a48), and compiled native as their records were verified
        // (0xa8730); the program with the most identical rows stands
        let mut best = (identical_rows(&rows), None::<(String, &str)>);
        for mode in ["unknown", "native"] {
            let retry_out = work.join(format!("retry-{mode}.tsv"));
            let mut command = std::process::Command::new(std::env::current_exe().unwrap());
            command.env("WPL_UNKNOWN_CALLEES", candidates.join(",")).env("WPL_RETRY_MODE", mode).arg("--work").arg(work.join(format!("retry-{mode}"))).arg("--out").arg(&retry_out);
            if clean {
                command.arg("--clean");
            }
            if !replica {
                command.arg("--no-replica");
            }
            if all {
                command.arg("--all");
            }
            // (the drafts too: without them the retry judged the records' sources and left a draft's row out, 0x4e4cb0)
            for (r, p) in &overrides {
                command.arg("--source").arg(format!("0x{r:x}={p}"));
            }
            for p in &data_sources {
                command.arg("--data-source").arg(p);
            }
            command.args(&args).stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null());
            match command.status().is_ok_and(|s| s.success()).then(|| fs::read_to_string(&retry_out).ok()).flatten() {
                Some(r) => {
                    // (merged over this run's rows: a row the retry lacks keeps this run's verdict)
                    let r = merge_rows(&rows, &r);
                    eprintln!("retry ({mode}) with {} plain records: {} rows identical", candidates.len(), identical_rows(&r));
                    if identical_rows(&r) > best.0 {
                        best = (identical_rows(&r), Some((r, mode)));
                    }
                }
                None => eprintln!("retry ({mode}) with {} plain records failed", candidates.len()),
            }
        }
        if let (n, Some((r, mode))) = best {
            fs::write(&out, &r).unwrap();
            let placed_rows = r.lines().skip(1).filter(|l| l.split('\t').nth(2).is_some_and(|x| x.starts_with("0x"))).count();
            eprintln!("{n}/{placed_rows} placed functions identical (retry {mode}: {}); per function: {}", candidates.join(","), out.display());
        }
    }
    // --clean: the blobs, the linked image and the probe's outputs go (each blob holds a retail section)
    if clean {
        for b in &blobs {
            let _ = fs::remove_file(work.join(b));
        }
        for f in ["wpl.pe", "wpl.xex", "wpl.xdb", "wpl.lib", "wpl.exp", "probe.pe", "probe.xdb", "probe.lib", "probe.exp", "wpl.map", "probe.map"] {
            let _ = fs::remove_file(work.join(f));
        }
    }
}

fn window_address_alias_source(
    addresses: &HashSet<i64>, windows: &[(i64, i64)], boundary: i64, cuts: &[i64],
) -> (String, Vec<scalar_aliases::Alias>) {
    let mut targets: Vec<_> = addresses.iter().copied().filter(|&address| {
        windows.iter().any(|&(lo, hi)| hi == boundary && lo <= address && address < hi)
    }).collect();
    targets.sort_unstable();
    let section = cuts.iter().filter(|&&cut| cut <= boundary).count();
    let mut source = String::new();
    let mut markers = Vec::new();
    if !targets.is_empty() {
        source.push_str(&format!("#pragma section(\".rdata$a{section:05}\", read)\n"));
    }
    for address in targets {
        // The owned aggregate supplies the bytes. A zero-extent initialized
        // marker at its end retains a real section-relative address in CIL,
        // allowing c2 to share the replica's base without duplicating storage
        // or making this address-only view a home for equal float literals.
        let marker = format!("__wpl_window_at_{:08x}", address + BASE);
        let accessor = format!("wpl_at_{:08x}", address + BASE);
        source.push_str(&format!("__declspec(allocate(\".rdata$a{section:05}\")) static float {marker} = 1e0f;\n"));
        source.push_str(&format!("extern \"C\" const void *{accessor}() {{ return (const unsigned char *)&{marker} - {}; }}\n", boundary - address));
        markers.push(scalar_aliases::Alias { address: boundary, marker, accessor, bits: 1.0f32.to_bits() });
    }
    (source, markers)
}

fn unit_rdata_contains_literal(windows: &HashMap<String, (i64, i64, usize)>, owner: &str, rva: i64, size: i64) -> bool {
    windows.iter().any(|(source, &(lo, hi, _))| {
        Path::new(source).file_stem().is_some_and(|stem| stem == owner)
            && lo <= rva && rva.checked_add(size).is_some_and(|end| end <= hi)
    })
}

#[cfg(test)]
mod unit_rdata_literal_tests {
    use super::{replica_source, unit_rdata_contains_literal, window_address_alias_source};
    use std::collections::{BTreeMap, HashMap, HashSet};

    #[test]
    fn explicit_scalar_address_views_do_not_require_an_owned_window() {
        let mut pe = vec![0; 0x500];
        pe[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        pe[0x86..0x88].copy_from_slice(&1u16.to_le_bytes());
        pe[0x98..0xa0].copy_from_slice(b".rdata\0\0");
        for (offset, value) in [(8, 0x100u32), (12, 0x400), (16, 0x100), (20, 0x400)] {
            pe[0x98 + offset..0x9c + offset].copy_from_slice(&value.to_le_bytes());
        }
        pe[0x400..0x404].copy_from_slice(&0.2f32.to_bits().to_be_bytes());
        let source = "// @rdata 0x82000400 alias\nstatic const float value = 0.2f;\n";
        let (text, found, _) = super::redirect_unit_constants("tu/lib/example.cpp", source, &pe, true);
        assert!(text.contains("#define value (*(const float *)wpl_at_82000400())"));
        assert_eq!(found, vec![(String::new(), 0x400, 'r', 4)]);
        let ordinary = source.replace(" alias", "");
        assert_eq!(super::redirect_unit_constants("tu/lib/example.cpp", &ordinary, &pe, true).0, ordinary);
        // `pooled`: rewritten at once to the by-value accessor the layout re-exec would choose, and not a candidate;
        // without the word the constant is left as written and is the one candidate
        let block = "// @rdata 0x82000480..0x82000490\n// @rdata-end\n";
        let pooled = format!("{block}// @rdata 0x82000400 pooled\nstatic const float value = 0.2f;\n");
        let (text, found, candidates) = super::redirect_unit_constants("tu/lib/example.cpp", &pooled, &pe, true);
        assert!(text.contains("extern \"C\" float wpl_v_82000400();\n#define value (wpl_v_82000400()) /* wpl: was static const float value = 0.2f; */"));
        assert_eq!(found, vec![(String::new(), 0x400, 'v', 4)]);
        assert!(candidates.is_empty());
        let unmarked = pooled.replace(" pooled", "");
        let (text, found, candidates) = super::redirect_unit_constants("tu/lib/example.cpp", &unmarked, &pe, true);
        assert_eq!(text, unmarked);
        assert!(found.is_empty());
        assert_eq!(candidates.len(), 1);
        assert_eq!(candidates[0].0, "example:value");
    }

    #[test]
    fn interior_address_views_use_zero_extent_markers_after_the_owned_window() {
        let addresses = HashSet::from([0x25498, 0x2549c, 0x254a0, 0x249c8]);
        let windows = [(0x25088, 0x254a0)];
        let (source, markers) = window_address_alias_source(&addresses, &windows, 0x254a0, &[0x22000]);
        assert_eq!(markers.len(), 2);
        assert!(source.contains("allocate(\".rdata$a00001\")"));
        assert!(source.contains("wpl_at_82025498() { return (const unsigned char *)&__wpl_window_at_82025498 - 8; }"));
        assert!(source.contains("wpl_at_8202549c() { return (const unsigned char *)&__wpl_window_at_8202549c - 4; }"));
        assert!(markers.iter().all(|marker| marker.address == 0x254a0 && marker.bits == 1.0f32.to_bits()));
        assert!(!source.contains("wpl_at_820254a0"));
        assert!(!source.contains("wpl_at_820249c8"));
        assert_eq!(window_address_alias_source(&addresses, &windows, 0x25088, &[]).0, "");
    }

    #[test]
    fn distinct_scalar_views_keep_the_original_literal_home() {
        let bytes = 0.2f32.to_bits().to_be_bytes();
        let aliases: Vec<_> = ["first", "second"].into_iter().map(|name| super::scalar_aliases::Alias {
            address: 0, marker: name.into(), accessor: format!("get_{name}"), bits: 0.2f32.to_bits(),
        }).collect();
        let (source, _) = replica_source(&bytes, 0, 4, &BTreeMap::from([(0, (4, 'f'))]),
            &BTreeMap::new(), &BTreeMap::new(), &[], &[], &[], &HashSet::new(),
            &BTreeMap::new(), &HashSet::new(), &aliases, "");
        let home = source.find("const float wpl_c_82000000 =").unwrap();
        for alias in &aliases {
            assert!(source.find(&format!("static float {} =", alias.marker)).unwrap() < home);
            assert!(source.contains(&format!("{}() {{ return &{}; }}", alias.accessor, alias.marker)));
        }
        assert!(source.contains("f[0] = wpl_c_82000000;"));
        let (raw, _) = replica_source(&bytes, 0, 4, &BTreeMap::from([(0, (4, 'a'))]),
            &BTreeMap::new(), &BTreeMap::from([(0, 4)]), &[], &[], &[], &HashSet::new(),
            &BTreeMap::new(), &HashSet::new(), &aliases, "");
        assert!(raw.contains("extern \"C\" const unsigned char wpl_a_82000000[4]"));
        assert!(raw.contains("static float first ="));
        assert!(raw.contains("get_first() { return &first; }"));
        assert!(!raw.contains("    f["));
    }

    #[test]
    fn address_alias_keeps_exact_bytes_without_homing_equal_literals() {
        for bytes in [0x41200000u32.to_be_bytes().to_vec(), 0x3ff000007fc00000u64.to_be_bytes().to_vec()] {
            let size = bytes.len() as i64;
            let constants = BTreeMap::from([(0, (size as u32, 'a'))]);
            let spans = BTreeMap::from([(0, size)]);
            let aliases = HashSet::from([0]);
            let (source, _) = replica_source(&bytes, 0, size, &constants, &BTreeMap::new(), &spans,
                &[], &[], &[], &aliases, &BTreeMap::new(), &aliases, &[], "");
            assert!(source.contains(&format!("const unsigned char wpl_a_82000000[{size}]")));
            let initializer = bytes.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(",");
            assert!(source.contains(&format!("= {{{initializer}}};")));
            assert!(source.contains("wpl_at_82000000() { return wpl_a_82000000; }"));
            assert!(!source.contains("extern \"C\" const float"));
            assert!(!source.contains("    f["));
            assert!(!source.contains("    d["));
        }
    }

    #[test]
    fn bundles_only_an_unnamed_duplicate_float_with_a_small_alias() {
        let bytes = 0x4120000040c90fdbu64.to_be_bytes();
        let constants = BTreeMap::from([(0, (4, 'a')), (4, (4, 'f'))]);
        let spans = BTreeMap::from([(0, 4)]);
        let aliases = HashSet::from([0]);
        let apart = HashSet::from([4]);
        for (names, cuts, size) in [
            (BTreeMap::new(), vec![], 8),
            (BTreeMap::from([(4, vec!["public_neighbor".to_string()])]), vec![], 4),
            (BTreeMap::new(), vec![4], 4),
        ] {
            let (source, _) = replica_source(&bytes, 0, 8, &constants, &names, &spans,
                &cuts, &[], &[], &apart, &BTreeMap::new(), &aliases, &[], "");
            assert!(source.contains(&format!("wpl_a_82000000[{size}]")));
            assert_eq!(source.contains("extern \"C\" const unsigned char wpl_a_82000000"), size == 4);
            if size == 8 {
                assert!(!source.contains("wpl_c_82000004"));
                assert!(source.contains("{0x41,0x20,0x00,0x00,0x40,0xc9,0x0f,0xdb}"));
            }
        }
    }

    #[test]
    fn accepts_only_literals_wholly_inside_the_owners_window() {
        let windows = HashMap::from([("tu/graphicslibxbox/render_water.cpp".to_string(), (0x25088, 0x254a0, 0))]);
        assert!(unit_rdata_contains_literal(&windows, "render_water", 0x25498, 4));
        assert!(unit_rdata_contains_literal(&windows, "render_water", 0x2549c, 4));
        assert!(!unit_rdata_contains_literal(&windows, "render_water", 0x2549c, 8));
        assert!(!unit_rdata_contains_literal(&windows, "render_water", 0x254a0, 4));
        assert!(!unit_rdata_contains_literal(&windows, "render_objects_static_lighting", 0x25498, 4));
        assert!(!unit_rdata_contains_literal(&windows, "render_water", i64::MAX - 3, 8));
    }
}

/// A retry's rows over a first run's, by rva: the retry's where it has one, the first's otherwise (header first).
fn merge_rows(first: &str, retry: &str) -> String {
    let key = |l: &str| l.split('\t').next().unwrap_or("").to_string();
    let theirs: HashMap<String, &str> = retry.lines().skip(1).map(|l| (key(l), l)).collect();
    let mut out: Vec<String> = vec![first.lines().next().unwrap_or("").to_string()];
    let mut seen: HashSet<String> = HashSet::new();
    for l in first.lines().skip(1) {
        let k = key(l);
        out.push(theirs.get(&k).map_or(l.to_string(), |t| t.to_string()));
        seen.insert(k);
    }
    out.extend(retry.lines().skip(1).filter(|l| !seen.contains(&key(l))).map(String::from));
    out.join("\n") + "\n"
}

#[cfg(test)]
mod placed_symbol_tests {
    use super::preferred_placed_symbol;
    use std::collections::{HashMap, HashSet};

    #[test]
    fn current_binding_wins_when_another_function_defines_the_old_record_name() {
        let old = "?render_setup@c_texture_camera_view@@UAAXXZ";
        let current = "FUN_82466650";
        let defined = HashSet::from([old.to_string(), current.to_string()]);
        assert_eq!(preferred_placed_symbol(old, Some(current), true, &defined, &HashMap::new()), current);
        assert_eq!(preferred_placed_symbol(old, Some(current), false, &defined, &HashMap::new()), old);
    }

    #[test]
    fn resolves_the_current_bindings_native_alias() {
        let defined = HashSet::from(["old".to_string(), "body".to_string()]);
        let aliases = HashMap::from([("current".to_string(), "body".to_string())]);
        assert_eq!(preferred_placed_symbol("old", Some("current"), true, &defined, &aliases), "body");
    }

    #[test]
    fn missing_current_binding_preserves_the_record_and_its_alias() {
        let defined = HashSet::from(["body".to_string()]);
        let aliases = HashMap::from([("old".to_string(), "body".to_string())]);
        assert_eq!(preferred_placed_symbol("old", Some("missing"), true, &defined, &aliases), "body");
        assert_eq!(preferred_placed_symbol("old", None, false, &defined, &HashMap::new()), "old");
    }
}

#[cfg(test)]
mod placed_constant_tests {
    use super::externalize_data_definition;

    #[test]
    fn retains_external_constant_value_and_address_uses() {
        let input = "extern \"C\" { extern const float DAT_827c6054 = 0.375f; }\nconst float *get_scale() { return &DAT_827c6054; }\n";
        let output = externalize_data_definition(input, "DAT_827c6054").unwrap();
        assert_eq!(output, input);
        assert!(output.contains("return &DAT_827c6054;"));
    }

    #[test]
    fn retains_single_declaration_c_linkage() {
        let input = "extern \"C\" const double gain = -1.25e-3;\n";
        let output = externalize_data_definition(input, "gain").unwrap();
        assert_eq!(output, input);
    }

    #[test]
    fn externalizes_mutable_and_dynamic_initializers() {
        for (input, expected) in [
            ("extern float gain = 0.375f;\n", "extern float gain;\n"),
            ("extern const float gain = read_gain();\n", "extern const float gain;\n"),
        ] {
            assert_eq!(externalize_data_definition(input, "gain").unwrap(), expected);
        }
    }

    #[test]
    fn leaves_bodyless_declarations_alone() {
        assert!(externalize_data_definition("extern const float gain;\n", "gain").is_none());
    }

    #[test]
    fn externalizes_ctor_and_static_member_definitions() {
        assert_eq!(
            externalize_data_definition(
                "c_spectral_curve cie_cmf_curve_X(k_x, k_y, 90);\n",
                "?cie_cmf_curve_X@@3Vc_spectral_curve@@A",
            )
            .unwrap(),
            "extern c_spectral_curve cie_cmf_curve_X;\n",
        );
        assert_eq!(
            externalize_data_definition(
                "static t_alloc<3, 0> g_alloc;\n",
                "?g_alloc@@3V?$t_alloc@$02$0A@@@A",
            )
            .unwrap(),
            "extern t_alloc<3, 0> g_alloc;\n",
        );
        assert_eq!(
            externalize_data_definition(
                "struct hkThreadMemory { static hkThreadLocalData s_instance; };\nhkThreadLocalData hkThreadMemory::s_instance(0);\n",
                "?s_instance@hkThreadMemory@@2UhkThreadLocalData@@A",
            )
            .unwrap(),
            "struct hkThreadMemory { static hkThreadLocalData s_instance; };\n",
        );
    }
}

#[cfg(test)]
mod externalize_statics_tests {
    use super::{externalize_statics, restore_file_local};

    #[test]
    fn tables_carry_the_units_names() {
        let names = vec![("f_wpl10".to_string(), "f".to_string()), ("g_wpl20".to_string(), "g".to_string())];
        let rows = "rva\tsymbol\n0x10\t?f_wpl10@@YAHH@Z\t0x10\t0\n0x20\tg_wpl20\t0x20\t0\n0x30\tf_wpl10x\t0x30\t0\n";
        assert_eq!(restore_file_local(rows, &names), "rva\tsymbol\n0x10\t?f@@YAHH@Z\t0x10\t0\n0x20\tg\t0x20\t0\n0x30\tf_wpl10x\t0x30\t0\n");
        assert_eq!(restore_file_local(rows, &[]), rows);
    }

    const UNIT: &str = "// @address 0x382850 ?animation_task_submit@@YA?AW4e_motor_result@@JPBVc_motor_request@@@Z\n\
static e_motor_result animation_task_submit(long object_index, const c_motor_request *motor_request);\n\
// match: animation_task_submit keeps its name in comments\n\
static e_motor_result animation_task_submit(long object_index, const c_motor_request *motor_request)\n\
{\n\
    static long calls = animation_task_submit_count(0);\n\
    log(\"animation_task_submit\", 'a');\n\
    return request->animation_task_submit(object_index) + ::animation_task_submit(0, 0);\n\
}\n\
void *table[] = { animation_task_submit };\n";

    #[test]
    fn a_placed_static_gets_external_linkage_under_its_own_name() {
        let (text, renamed) = externalize_statics(UNIT, &[0x382850]);
        assert_eq!(renamed, vec![("animation_task_submit".to_string(), "animation_task_submit_wpl382850".to_string(), 0x382850)]);
        assert!(text.contains("// @address 0x382850 ?animation_task_submit_wpl382850@@YA?AW4e_motor_result@@JPBVc_motor_request@@@Z\n"));
        assert!(text.contains("\ne_motor_result animation_task_submit_wpl382850(long object_index, const c_motor_request *motor_request);\n"));
        assert!(text.contains("\ne_motor_result animation_task_submit_wpl382850(long object_index, const c_motor_request *motor_request)\n{"));
        assert!(text.contains("// match: animation_task_submit keeps"));
        assert!(text.contains("static long calls = animation_task_submit_count(0);"));
        assert!(text.contains("log(\"animation_task_submit\", 'a');"));
        assert!(text.contains("request->animation_task_submit(object_index) + ::animation_task_submit_wpl382850(0, 0);"));
        assert!(text.contains("table[] = { animation_task_submit_wpl382850 };"));
        assert!(!text.contains("static e_motor_result"));
    }

    #[test]
    fn leaves_other_definitions_alone() {
        // (not this unit's placed rva)
        assert_eq!(externalize_statics(UNIT, &[0x3954f8]).0, UNIT);
        // (external, inline or __declspec'd static heads)
        let external = UNIT.replace("static e_motor_result", "e_motor_result");
        assert_eq!(externalize_statics(&external, &[0x382850]).0, external);
        let inline = UNIT.replace("static e_motor_result", "static inline e_motor_result");
        assert_eq!(externalize_statics(&inline, &[0x382850]).0, inline);
        let declspec = "// @address 0x10 f\nstatic __declspec(noinline) int f(int x) { return x; }\nint g() { return f(1); }\n";
        assert_eq!(
            externalize_statics(declspec, &[0x10]).0,
            "// @address 0x10 f_wpl10\n__declspec(noinline) int f_wpl10(int x) { return x; }\nint g() { return f_wpl10(1); }\n"
        );
        // (a declaration only: nothing to place)
        let declared = "// @address 0x10 f\nstatic int f(int x);\nint g() { return f(1); }\n";
        assert_eq!(externalize_statics(declared, &[0x10]).0, declared);
        // (a member or class-qualified name: not a free function)
        let member = "// @address 0x10 ?f@c@@QAAHH@Z\nstatic int f(int x) { return x; }\n";
        assert_eq!(externalize_statics(member, &[0x10]).0, member);
    }
}
