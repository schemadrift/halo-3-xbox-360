//! Opt-in section sharing for adjacent, already placed file-static BSS groups.
//! The compiler still lays out every datum; the ordinary image judge checks it.

use super::{RegionKind, BASE};
use std::collections::{BTreeMap, HashSet};

/// Byte scalars give a public zero-filled prefix the same storage while keeping
/// it ahead of one-byte statics in c2's size-sorted BSS queue.
pub(super) fn prefix_idents(index: usize, size: i64) -> Option<Vec<String>> {
    (size > 0 && size <= 256 && size % 4 == 0).then(|| {
        (0..size).map(|offset| format!("__wpl_prefix_{index}_{offset}")).collect()
    })
}

/// A standalone public prefix must not move its owner's function object into
/// the shared pool: doing so can select a foreign inline COMDAT body in /LTCG.
pub(super) fn prefix_source(index: usize, size: i64, section: &str) -> Option<String> {
    let idents = prefix_idents(index, size)?;
    let aliases = super::ordered_static_bss_aliases(&idents, index)?;
    let storage: String = idents.iter().map(|id| format!("static unsigned char {id};\n")).collect();
    let references = idents.iter().rev().map(|id| format!("(void *)&{id}")).collect::<Vec<_>>().join(", ");
    Some(format!("// @flags /TP /O2 /Oc\n{aliases}#pragma bss_seg(\"{section}\")\n{storage}#pragma bss_seg(\".wplb\")\n#pragma data_seg(\".wplw\")\nextern \"C\" void *__wpl_keep_pre_bss_{index}[{size}] = {{ {references} }};\n#pragma data_seg()\n"))
}

pub(super) fn public_marker(name: &str, address: i64) -> Vec<u8> {
    use lift_rs::tools::shell::coff::coff;
    // The compiler owns the bytes, while public callers retain the retail ABI.
    // An absolute alias also works when this contribution is inside a shared
    // subsection: a zero-size section marker would bind to its outer edge.
    lift_rs::tools::ltcg::add_absolute(&coff(&[], &[]), &[(name.into(), address)])
}

/// Address-only uses can bind directly without introducing a runtime call.
pub(super) fn constant_view_symbol(address: i64) -> String {
    format!("__wpl_bss_constant_{address:x}")
}

/// A public array needs one typed /GL owner: byte-prefix storage would leave
/// its inline users bound to an opaque absolute symbol outside the pool.
#[derive(Clone, Debug)]
pub(super) struct PublicArray {
    pub ident: String,
    pub address: i64,
    ty: String,
    dimensions: String,
    span: (usize, usize),
}

impl PublicArray {
    pub fn parse(text: &str, ident: &str, address: i64) -> Option<Self> {
        let spans = super::find_bss_definition_spans(text, &[ident.to_string()], true)?;
        let &[(lo, hi)] = spans.as_slice() else { return None };
        let bytes = text.as_bytes();
        let code = super::in_code(bytes);
        let lo = (lo..hi).find(|&at| code[at] && !bytes[at].is_ascii_whitespace())?;
        let declaration = regex::Regex::new(&format!(
            r#"(?s)^\s*(?:extern\s+"C"\s+)?([\w :]+?)\s+{}\s*((?:\[[^\]]+\]\s*)+)\s*;$"#, regex::escape(ident)
        )).ok()?;
        let capture = declaration.captures(&text[lo..hi])?;
        let ty = capture[1].trim();
        if ty.split_whitespace().any(|word| matches!(word, "static" | "extern" | "const")) { return None; }
        Some(Self { ident: ident.into(), address, ty: ty.into(), dimensions: capture[2].trim().into(), span: (lo, hi) })
    }

    pub fn storage(&self) -> String { format!("__wpl_bss_storage_{:x}", self.address) }

    pub fn own(&self, text: &str) -> String {
        let mut result = text.to_string();
        result.replace_range(self.span.0..self.span.1, &format!(
            "extern {} {}{};\nstatic {} {}{};", self.ty, self.ident, self.dimensions, self.ty, self.storage(), self.dimensions
        ));
        self.redirect(&result, Some(&self.storage()))
    }

    pub fn import(&self, text: &str) -> String { self.redirect(text, None) }

    fn redirect(&self, text: &str, storage: Option<&str>) -> String {
        let bytes = text.as_bytes();
        let body = super::in_body(bytes);
        let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(&self.ident))).unwrap();
        let mut spans = Vec::new();
        for found in word.find_iter(text) {
            if !body[found.start()] { continue; }
            let prefix = text[..found.start()].trim_end();
            if prefix.ends_with('.') || prefix.ends_with("->") || prefix.ends_with("::") { continue; }
            spans.push(found.range());
        }
        if spans.is_empty() { return text.into(); }
        let accessor = format!("__wpl_bss_address_{:x}", self.address);
        let replacement = storage.map(str::to_string).unwrap_or_else(|| format!(
            "(*static_cast<{} (*){}>({accessor}()))", self.ty, self.dimensions
        ));
        let mut result = text.to_string();
        for span in spans.into_iter().rev() { result.replace_range(span, &replacement); }
        if storage.is_none() { result.insert_str(0, &format!("extern \"C\" void *{accessor}();\n")); }
        result
    }
}

/// Keep a foreign type view connected to the original /GL static, rather than
/// an opaque absolute alias that loses shared-base and memory summaries.
pub(super) fn typed_view(text: &str, ident: &str, address: i64) -> Option<String> {
    let spans = super::find_static_definition_spans(text, &[ident.to_string()])?;
    let &[(lo, hi)] = spans.as_slice() else { return None };
    let bytes = text.as_bytes();
    let code = super::in_code(bytes);
    let lo = (lo..hi).find(|&at| code[at] && !bytes[at].is_ascii_whitespace())?;
    let declaration = regex::Regex::new(&format!(
        r"(?s)^\s*static\s+(.+?)\b{}\b(\s*(?:\[[^\]]+\]\s*)*)\s*;$", regex::escape(ident)
    )).ok()?;
    let capture = declaration.captures(&text[lo..hi])?;
    let accessor = format!("__wpl_bss_address_{address:x}");
    let view = format!("__wpl_bss_view_{address:x}");
    let constant = constant_view_symbol(address);
    let replacement = format!("\nextern \"C\" void *{accessor}();\ntypedef {} {view}{};\nextern \"C\" {{ extern {view} {constant}; }}\n#define {ident} (*static_cast<{view} *>({accessor}()))\n", capture[1].trim(), capture[2].trim());
    let mut result = text.to_string();
    result.replace_range(lo..hi, &replacement);
    // A file-scope pointer initializer needs an address constant. Calling the
    // accessor here would introduce a dynamic initializer and extra .text.
    // Function bodies continue through the owner's /GL accessor.
    let bytes = result.as_bytes();
    let depth = super::depths(bytes);
    let code = super::in_code(bytes);
    let word = regex::Regex::new(&format!(r"\b{}\b", regex::escape(ident))).ok()?;
    let extern_c = regex::Regex::new(r#"extern\s+"C"\s*$"#).ok()?;
    let mut initializers = Vec::new();
    for m in word.find_iter(&result) {
        if !code[m.start()] { continue; }
        let file_scope = depth[m.start()] == 0 || depth[m.start()] == 1
            && (0..m.start()).rev().find(|&p| bytes[p] == b'{' && depth[p] == 0 && code[p])
                .is_some_and(|open| extern_c.is_match(&result[..open]));
        if !file_scope { continue; }
        let line = result[..m.start()].rfind('\n').map_or(0, |p| p + 1);
        let Some((declaration, _)) = result[line..m.start()].split_once('=') else { continue; };
        if declaration.contains('*') && !declaration.contains([';', '{', '}', '(']) {
            initializers.push(m.range());
        }
    }
    for span in initializers.into_iter().rev() { result.replace_range(span, &constant); }
    Some(result)
}

pub(super) fn view_accessor(ident: &str, address: i64) -> String {
    format!("\n#pragma code_seg(\".wplt\")\nextern \"C\" void *__wpl_bss_address_{address:x}() {{ return (void *)&{ident}; }}\n#pragma code_seg()\n")
}

/// Public BSS stays compiler-owned only when its entire contribution was opted in.
pub(super) fn contains(ranges: &[(i64, i64)], start: i64, size: i64) -> bool {
    size > 0 && start.checked_add(size).is_some_and(|end| {
        ranges.iter().any(|&(lo, hi)| lo <= start && end <= hi)
    })
}

pub(super) fn ranges(text: &str) -> Result<Vec<(i64, i64)>, String> {
    let mut result = Vec::new();
    for item in text.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let (lo, hi) = item.split_once("..").ok_or_else(|| format!("bad shared BSS range {item:?}"))?;
        let address = |s: &str| {
            let digits = s.trim().strip_prefix("0x").or_else(|| s.trim().strip_prefix("0X")).unwrap_or(s.trim());
            u32::from_str_radix(digits, 16).map(i64::from)
                .map_err(|_| format!("bad shared BSS address {s:?}"))
        };
        let (lo, hi) = (address(lo)?, address(hi)?);
        if lo < BASE || hi <= lo {
            return Err(format!("invalid shared BSS range {item:?}"));
        }
        result.push((lo - BASE, hi - BASE));
    }
    result.sort_unstable();
    // Independent units can opt into overlapping parts of the same pool.
    // Validate and place their union once, leaving adjacent pools separate.
    let mut merged: Vec<(i64, i64)> = Vec::new();
    for (lo, hi) in result {
        if let Some(previous) = merged.last_mut() {
            if lo < previous.1 {
                previous.1 = previous.1.max(hi);
                continue;
            }
        }
        merged.push((lo, hi));
    }
    Ok(merged)
}

pub(super) fn merge(
    items: &mut Vec<(i64, i64, RegionKind)>,
    ranges: &[(i64, i64)],
) -> Result<BTreeMap<String, Vec<String>>, String> {
    merge_impl(items, ranges, None)
}

/// Explicitly reconstruct retail-zero spans between compiler-owned groups.
/// Existing native contributions remain protected. The transport prefix is
/// already compiler-owned and retains its existing objects and their order.
pub(super) fn merge_zeroed(
    items: &mut Vec<(i64, i64, RegionKind)>,
    ranges: &[(i64, i64)],
    retail: &[u8],
) -> Result<BTreeMap<String, Vec<String>>, String> {
    merge_impl(items, ranges, Some(retail))
}

pub(super) fn gap(source: &str) -> Option<(i64, i64)> {
    let (lo, hi) = source.strip_prefix("@gap:")?.split_once(':')?;
    Some((lo.parse().ok()?, hi.parse().ok()?))
}

fn merge_impl(
    items: &mut Vec<(i64, i64, RegionKind)>,
    ranges: &[(i64, i64)],
    retail: Option<&[u8]>,
) -> Result<BTreeMap<String, Vec<String>>, String> {
    // Validate the whole request before replacing any regions.
    let mut groups = Vec::new();
    let mut seen = HashSet::new();
    for &(lo, hi) in ranges {
        let mut covered: Vec<_> = items.iter().filter(|(a, b, _)| *a < hi && lo < *b).collect();
        covered.sort_by_key(|(a, _, _)| *a);
        let mut cursor = lo;
        let mut sources = Vec::new();
        for (a, b, kind) in covered {
            if *a > cursor && retail.is_some_and(|bytes| {
                cursor >= 0 && bytes.get(cursor as usize..*a as usize).is_some_and(|span| span.iter().all(|&b| b == 0))
            }) {
                sources.push(format!("@gap:{cursor}:{a}"));
                cursor = *a;
            }
            if *a != cursor || *b > hi {
                return Err(format!("shared BSS range {:#x}..{:#x} is not exactly covered by adjacent static groups", lo + BASE, hi + BASE));
            }
            let RegionKind::Hole(tag) = kind else {
                return Err(format!("shared BSS range contains native data at {:#x}", a + BASE));
            };
            let source = match tag.strip_prefix("auto_bss:") {
                Some(source) => source,
                None if retail.is_some() && tag == "tp_vx_qos" => "@tp_vx_qos",
                None => return Err(format!("shared BSS range contains unsupported hole {tag:?}")),
            };
            if !seen.insert(source.to_string()) {
                return Err(format!("shared BSS source appears more than once: {source}"));
            }
            sources.push(source.to_string());
            cursor = *b;
        }
        if cursor < hi && retail.is_some_and(|bytes| {
            cursor >= 0 && bytes.get(cursor as usize..hi as usize).is_some_and(|span| span.iter().all(|&b| b == 0))
        }) {
            sources.push(format!("@gap:{cursor}:{hi}"));
            cursor = hi;
        }
        if cursor != hi {
            return Err(format!("shared BSS range ends in an unowned gap at {:#x}", cursor + BASE));
        }
        if sources.is_empty() {
            return Err(format!("shared BSS range {:#x}..{:#x} contains no compiler-owned group", lo + BASE, hi + BASE));
        }
        groups.push((lo, hi, sources));
    }
    let mut members = BTreeMap::new();
    for (lo, hi, mut sources) in groups {
        let primary = sources.remove(0);
        items.retain(|(a, b, _)| !(*a < hi && lo < *b));
        items.push((lo, hi, RegionKind::Hole(format!("auto_bss:{primary}"))));
        members.insert(primary, sources);
    }
    Ok(members)
}

/// Keep contributions to a shared subsection together in retail RVA order.
/// Unrelated objects retain their relative order; a partial group is untouched.
pub(super) fn compose<T: Clone + Eq>(groups: &[Vec<T>]) -> Result<Vec<Vec<T>>, String> {
    let mut objects = Vec::new();
    for object in groups.iter().flatten() {
        if !objects.contains(object) { objects.push(object.clone()); }
    }
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); objects.len()];
    let mut neighbors = edges.clone();
    for group in groups {
        let mut unique = Vec::new();
        for object in group {
            let index = objects.iter().position(|value| value == object).unwrap();
            if !unique.contains(&index) { unique.push(index); }
        }
        for pair in unique.windows(2) {
            let (from, to) = (pair[0], pair[1]);
            if !edges[from].contains(&to) {
                edges[from].push(to);
                neighbors[from].push(to);
                neighbors[to].push(from);
            }
        }
    }
    let mut visited = vec![false; objects.len()];
    let mut result = Vec::new();
    for root in 0..objects.len() {
        if visited[root] { continue; }
        let mut component = vec![root];
        visited[root] = true;
        let mut cursor = 0;
        while cursor < component.len() {
            for &next in &neighbors[component[cursor]] {
                if !visited[next] { visited[next] = true; component.push(next); }
            }
            cursor += 1;
        }
        component.sort_unstable();
        let mut degrees = vec![0; objects.len()];
        for &from in &component {
            for &to in &edges[from] { degrees[to] += 1; }
        }
        let mut placed = vec![false; objects.len()];
        let mut ordered = Vec::new();
        for _ in 0..component.len() {
            let &next = component.iter().find(|&&index| !placed[index] && degrees[index] == 0)
                .ok_or("conflicting shared BSS module orders")?;
            ordered.push(objects[next].clone());
            placed[next] = true;
            for &to in &edges[next] { degrees[to] -= 1; }
        }
        result.push(ordered);
    }
    Ok(result)
}

/// Preserve shared anchors, insert new prefixes before them, and defer only
/// an exclusive suffix. Other sections can lie between pool contributions.
pub(super) fn defer_shared_suffixes<T: Clone + Eq>(groups: &[Vec<T>]) -> Result<Vec<(Vec<T>, bool)>, String> {
    compose(groups)?;
    let mut seen: Vec<T> = Vec::new();
    let mut result = Vec::new();
    for group in groups {
        let mut unique = Vec::new();
        for object in group {
            if !unique.contains(object) { unique.push(object.clone()); }
        }
        let mut pending = Vec::new();
        let mut shared = false;
        for object in &unique {
            if seen.contains(object) {
                shared = true;
                if !pending.is_empty() {
                    pending.push(object.clone());
                    result.push((std::mem::take(&mut pending), false));
                }
            } else {
                pending.push(object.clone());
            }
        }
        if !pending.is_empty() { result.push((pending, shared)); }
        for object in unique {
            if !seen.contains(&object) { seen.push(object); }
        }
    }
    Ok(result)
}

pub(super) fn reorder<T: Clone + Eq>(objects: &mut Vec<T>, group: &[T]) {
    reorder_at(objects, group, false);
}

pub(super) fn reorder_at_last<T: Clone + Eq>(objects: &mut Vec<T>, group: &[T]) {
    reorder_at(objects, group, true);
}

pub(super) fn reorder_at_end<T: Clone + Eq>(objects: &mut Vec<T>, group: &[T]) {
    let mut unique = Vec::new();
    for object in group {
        if !unique.contains(object) { unique.push(object.clone()); }
    }
    if unique.is_empty() || !unique.iter().all(|object| objects.contains(object)) { return; }
    objects.retain(|object| !unique.contains(object));
    objects.extend(unique);
}

fn reorder_at<T: Clone + Eq>(objects: &mut Vec<T>, group: &[T], last: bool) {
    // Several split groups can resolve to the same /GL object. Link it once.
    let mut unique = Vec::new();
    for object in group {
        if !unique.contains(object) { unique.push(object.clone()); }
    }
    let group = unique.as_slice();
    if group.len() < 2 || !group.iter().all(|p| objects.contains(p)) {
        return;
    }
    let anchor = if last {
        objects.iter().rposition(|object| group.contains(object))
    } else {
        objects.iter().position(|object| group.contains(object))
    }.unwrap();
    let mut next = Vec::with_capacity(objects.len());
    for (index, object) in objects.iter().enumerate() {
        if index == anchor { next.extend_from_slice(group); }
        if !group.contains(object) {
            next.push(object.clone());
        }
    }
    *objects = next;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_sparse_modules_at_their_late_rdata_member() {
        let mut objects = vec!["head", "vip", "middle", "filter", "tail", "sound", "end"];
        reorder_at_last(&mut objects, &["vip", "sound", "filter"]);
        assert_eq!(objects, ["head", "middle", "tail", "vip", "sound", "filter", "end"]);
    }

    #[test]
    fn composes_interdependent_pools_before_moving_their_modules_late() {
        let groups = vec![vec!["gap0", "globals", "controller", "transport"], vec!["globals", "life_cycle", "gap1"], vec!["shell"]];
        let combined = compose(&groups).unwrap();
        assert_eq!(combined, [vec!["gap0", "globals", "controller", "transport", "life_cycle", "gap1"], vec!["shell"]]);
        let mut objects = vec!["controller", "session", "globals", "observer", "life_cycle", "transport", "gap0", "gap1", "shell"];
        for group in &combined { reorder_at_last(&mut objects, group); }
        assert_eq!(objects, ["session", "observer", "gap0", "globals", "controller", "transport", "life_cycle", "gap1", "shell"]);
        for group in groups {
            let positions: Vec<_> = group.iter().map(|item| objects.iter().position(|object| object == item).unwrap()).collect();
            assert!(positions.windows(2).all(|pair| pair[0] < pair[1]));
        }
        let session = objects.remove(objects.iter().position(|object| *object == "session").unwrap());
        objects.push(session); // Replica .rdata owners are appended after the first ordering pass.
        for group in &combined { reorder_at_end(&mut objects, group); }
        assert!(objects.iter().position(|object| *object == "session").unwrap()
            < objects.iter().position(|object| *object == "globals").unwrap());
        assert!(compose(&[vec!["a", "b"], vec!["b", "a"]]).is_err());
        assert_eq!(compose(&[vec!["a", "b", "a"]]).unwrap(), [vec!["a", "b"]]);
    }

    #[test]
    fn defers_only_the_exclusive_suffix_after_replica_owners() {
        let groups = vec![vec!["gap0", "globals", "controller", "transport"], vec!["gap_prefix", "globals", "life_cycle", "gap1"]];
        let order = defer_shared_suffixes(&groups).unwrap();
        assert_eq!(order, [(groups[0].clone(), false), (vec!["gap_prefix", "globals"], false), (vec!["life_cycle", "gap1"], true)]);
        let mut objects = vec!["controller", "session", "globals", "observer", "life_cycle", "transport", "gap0", "gap1", "gap_prefix"];
        for (group, late) in &order {
            if !late { reorder(&mut objects, group); }
        }
        let session = objects.remove(objects.iter().position(|object| *object == "session").unwrap());
        objects.push(session);
        for (group, late) in &order {
            if *late { reorder_at_end(&mut objects, group); }
        }
        let position = |name| objects.iter().position(|object| *object == name).unwrap();
        assert!(position("globals") < position("session"));
        assert!(position("session") < position("life_cycle"));
        for group in groups {
            assert!(group.windows(2).all(|pair| position(pair[0]) < position(pair[1])));
        }
        assert_eq!(defer_shared_suffixes(&[vec!["a", "b"], vec!["a", "b", "c"]]).unwrap(),
            [(vec!["a", "b"], false), (vec!["c"], true)]);
        assert_eq!(defer_shared_suffixes(&[vec!["b"], vec!["a", "b"]]).unwrap(),
            [(vec!["b"], false), (vec!["a", "b"], false)]);
    }

    fn hole(source: &str) -> RegionKind { RegionKind::Hole(format!("auto_bss:{source}")) }

    #[test]
    fn public_bss_requires_an_explicit_complete_range() {
        assert!(contains(&[(16, 40)], 16, 16));
        assert!(contains(&[(16, 40)], 32, 8));
        for (start, size) in [(15, 4), (32, 9), (16, 0), (16, -1), (i64::MAX, 1)] {
            assert!(!contains(&[(16, 40)], start, size));
        }
        assert!(!contains(&[], 16, 16));
    }

    #[test]
    fn wraps_a_public_prefix_without_changing_its_linkage() {
        let source = "extern long prefix;\nlong prefix;\n";
        let output = crate::wrap_static_bss_definitions(source, &[("prefix".into(), 4)], ".bss$g00001", 0, 7, true, false).unwrap();
        assert_eq!(output.matches("extern long prefix;").count(), 2);
        assert!(!output.lines().any(|line| line == "long prefix;"));
        assert_eq!(output.matches("static unsigned char __wpl_prefix_").count(), 4);
        assert!(!output.contains("static long prefix"));
        assert!(!output.contains("(void *)&prefix"));
        assert!(output.contains("(void *)&__wpl_prefix_7_0"));
        assert!(crate::wrap_static_bss_definitions("extern long prefix;\n", &[("prefix".into(), 4)], ".bss$g00001", 0, 7, true, false).is_none());
        let ordered = crate::wrap_static_bss_definitions(source, &[("prefix".into(), 4)], ".bss$g00001", 0, 7, true, true).unwrap();
        assert!(!ordered.contains("#define prefix"));
    }

    #[test]
    fn public_prefix_has_bounded_zero_storage_and_an_absolute_public_alias() {
        use lift_rs::tools::shell::coff::read_coff;
        assert_eq!(prefix_idents(3, 16).unwrap().len(), 16);
        for size in [0, -4, 3, 257] { assert!(prefix_idents(3, size).is_none()); }
        let marker = read_coff(&public_marker("public_name", 0x8280877c));
        assert!(marker.sections.is_empty());
        let symbol = marker.symbols.values().find(|s| s.name == "public_name").unwrap();
        assert_eq!((symbol.storage, symbol.section, symbol.value), (2, -1, 0x8280877c));
    }

    #[test]
    fn standalone_public_prefix_retains_its_extent_subsection_and_root() {
        let source = prefix_source(89, 44, ".abss$g00031").unwrap();
        assert!(source.contains("#pragma bss_seg(\".abss$g00031\")"));
        assert_eq!(source.matches("static unsigned char __wpl_prefix_89_").count(), 44);
        assert_eq!(source.matches("#define __wpl_prefix_89_").count(), 44);
        assert!(source.contains("extern \"C\" void *__wpl_keep_pre_bss_89[44] = {"));
        assert_eq!(source.matches("(void *)&__wpl_prefix_89_").count(), 44);
        assert!(!source.contains("= 0"));
        assert!(prefix_source(89, 257, ".abss$g00031").is_none());
    }

    #[test]
    fn typed_views_reuse_the_owner_without_allocating_or_changing_the_view_type() {
        let source = "struct view { char data[72]; };\nextern \"C\" {\nstatic view DAT_82806460[4];\n}\nbool read() { return DAT_82806460[0].data[0] != 0; }\n";
        let output = typed_view(source, "DAT_82806460", 0x82806460).unwrap();
        assert!(output.contains("typedef view __wpl_bss_view_82806460[4];"));
        assert!(output.contains("#define DAT_82806460 (*static_cast<__wpl_bss_view_82806460 *>(__wpl_bss_address_82806460()))"));
        assert!(!output.contains("static view"));
        assert!(output.contains("bool read() { return DAT_82806460[0].data[0] != 0; }"));
        assert!(view_accessor("DAT_82806460", 0x82806460).contains("return (void *)&DAT_82806460;"));
        let qualified = typed_view(&source.replace("static view", "static volatile view"), "DAT_82806460", 0x82806460).unwrap();
        assert!(qualified.contains("typedef volatile view __wpl_bss_view_82806460[4];"));
        assert!(typed_view(&source.replace("static view", "extern view"), "DAT_82806460", 0x82806460).is_none());
        assert!(typed_view(&source.replace("[4];", "[4] = {};"), "DAT_82806460", 0x82806460).is_none());
    }

    #[test]
    fn typed_view_pointer_initializers_keep_constant_addresses() {
        let source = "struct view { char data[72]; };\nextern \"C\" {\nstatic volatile view DAT_82806460[4];\nconst volatile void *anchor = DAT_82806460;\n}\nconst volatile void *element = &DAT_82806460[1];\nvoid read() { const volatile void *local = DAT_82806460; }\nstruct member { void read() { const volatile void *local = DAT_82806460; } };\n";
        let output = typed_view(source, "DAT_82806460", 0x82806460).unwrap();
        assert!(output.contains("extern __wpl_bss_view_82806460 __wpl_bss_constant_82806460;"));
        assert!(output.contains("const volatile void *anchor = __wpl_bss_constant_82806460;"));
        assert!(output.contains("const volatile void *element = &__wpl_bss_constant_82806460[1];"));
        assert_eq!(output.matches("const volatile void *local = DAT_82806460;").count(), 2);
        assert!(output.contains("#define DAT_82806460 (*static_cast<__wpl_bss_view_82806460 *>(__wpl_bss_address_82806460()))"));
    }

    #[test]
    fn typed_views_preserve_comments_before_the_static_declaration() {
        let source = "extern \"C\" {\nextern long allocation; // preceding declaration\n/* storage view */ static unsigned long DAT_828c46c0[4];\n}\n";
        let output = typed_view(source, "DAT_828c46c0", 0x828c46c0).unwrap();
        assert!(output.contains("// preceding declaration\n/* storage view */"));
        assert!(output.contains("typedef unsigned long __wpl_bss_view_828c46c0[4];"));
        assert!(!output.contains("static unsigned long DAT_828c46c0"));
    }

    #[test]
    fn public_array_keeps_one_typed_owner_and_constant_public_addresses() {
        let source = "struct user { char data[72]; };\nextern \"C\" {\nuser cache[4];\nvoid *root = &cache;\n}\nvoid clear() { cache[0].data[0] = 0; }\n";
        let array = PublicArray::parse(source, "cache", 0x82800000).unwrap();
        let owned = array.own(source);
        assert!(owned.contains("extern user cache[4];"));
        assert_eq!(owned.matches("static user __wpl_bss_storage_82800000[4];").count(), 1);
        assert!(owned.contains("void *root = &cache;"));
        assert!(owned.contains("void clear() { __wpl_bss_storage_82800000[0].data[0] = 0; }"));
        let wrapped = crate::wrap_static_bss_definitions(&owned,
            &[(array.storage(), 288)], ".abss$g00057", 0, 292, true, false).unwrap();
        assert!(wrapped.contains("#pragma bss_seg(\".abss$g00057\")\nstatic user __wpl_bss_storage_82800000[4];"));
        assert!(wrapped.contains("(void *)&__wpl_bss_storage_82800000"));
        assert!(!wrapped.contains("__wpl_prefix_"));
    }

    #[test]
    fn public_array_imports_keep_the_header_abi_and_use_address_identity() {
        let array = PublicArray::parse("user cache[4];\n", "cache", 0x82800000).unwrap();
        let source = "#include \"users.h\"\nextern \"C\" { extern user cache[4]; }\nvoid *root = &cache;\nstruct other { long cache; };\n// cache[0]\nbool read(long i) { return cache[i].data[0] != 0; }\nlong member(other *p) { return p->cache; }\n";
        let imported = array.import(source);
        assert!(imported.starts_with("extern \"C\" void *__wpl_bss_address_82800000();\n"));
        assert!(imported.contains("extern user cache[4];"));
        assert!(imported.contains("void *root = &cache;"));
        assert!(imported.contains("// cache[0]"));
        assert!(imported.contains("struct other { long cache; };"));
        assert!(imported.contains("return p->cache;"));
        assert!(imported.contains("(*static_cast<user (*)[4]>(__wpl_bss_address_82800000()))[i]"));
        assert!(!imported.contains("static user"));
        for declaration in ["static user cache[4];", "extern user cache[4];", "user cache[4] = {};", "user cache;"] {
            assert!(PublicArray::parse(declaration, "cache", 0x82800000).is_none(), "{declaration}");
        }
    }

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
    fn rejects_unsupported_and_empty_requests() {
        for mut items in [vec![], vec![(4, 12, hole("a")), (12, 24, RegionKind::Hole("legacy".into()))]] {
            assert!(merge(&mut items, &[(4, 24)]).is_err());
        }
    }

    #[test]
    fn an_exact_single_group_can_opt_public_bss_into_compiler_ownership() {
        let mut items = vec![(4, 24, hole("a"))];
        let members = merge(&mut items, &[(4, 24)]).unwrap();
        assert!(members["a"].is_empty());
        assert!(matches!(&items[..], [(4, 24, RegionKind::Hole(tag))] if tag == "auto_bss:a"));
    }

    #[test]
    fn validates_all_ranges_before_mutating_and_rejects_repeated_sources() {
        let mut items = vec![(4, 12, hole("a")), (12, 24, hole("b")), (32, 40, hole("c"))];
        let before = format!("{items:?}");
        assert!(merge(&mut items, &[(4, 24), (32, 48)]).is_err());
        assert_eq!(format!("{items:?}"), before);
        assert!(merge(&mut vec![(4, 12, hole("a")), (12, 24, hole("a"))], &[(4, 24)]).is_err());
    }

    #[test]
    fn preserves_rva_order_for_multiple_groups_in_unsorted_input() {
        let mut items = vec![(40, 48, hole("d")), (12, 24, hole("b")), (32, 40, hole("c")), (4, 12, hole("a"))];
        let members = merge(&mut items, &[(4, 24), (32, 48)]).unwrap();
        assert_eq!(members["a"], ["b"]);
        assert_eq!(members["c"], ["d"]);
        assert_eq!(items.len(), 2);
    }

    #[test]
    fn orders_shared_contributions_without_reordering_unrelated_objects() {
        let mut objects = vec!["x", "b", "y", "a", "z", "c", "end"];
        reorder(&mut objects, &["a", "b", "c"]);
        assert_eq!(objects, ["x", "a", "b", "c", "y", "z", "end"]);
        let before = objects.clone();
        reorder(&mut objects, &["a", "missing"]);
        reorder(&mut objects, &[]);
        assert_eq!(objects, before);
    }

    #[test]
    fn split_members_never_duplicate_a_compiled_object() {
        let mut objects = vec!["x", "gap", "y", "unit", "z"];
        reorder(&mut objects, &["unit", "gap", "unit"]);
        assert_eq!(objects, ["x", "unit", "gap", "y", "z"]);
        reorder(&mut objects, &["unit", "unit"]);
        assert_eq!(objects, ["x", "unit", "gap", "y", "z"]);
        let mut objects = vec!["x", "gap", "y", "unit", "z"];
        reorder_at_last(&mut objects, &["unit", "gap", "unit"]);
        assert_eq!(objects, ["x", "y", "unit", "gap", "z"]);
    }

    #[test]
    fn validates_absolute_ranges() {
        assert_eq!(ranges("0x828c4448..0x828c4470").unwrap(), [(0x8c4448, 0x8c4470)]);
        for bad in ["bad", "0x20..0x30", "0x100000000..0x100000004", "0x0x828c4448..0x828c4470", "0x828c4470..0x828c4448"] {
            assert!(ranges(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn combines_overlapping_unit_opt_ins_without_joining_adjacent_pools() {
        let combined = ranges(concat!(
            "0x82806460..0x8280a3b8,0x828c4448..0x828c4470,",
            "0x82806458..0x828086b8,0x82806460..0x8280a3b8,",
            "0x82806500..0x82806600,0x8280a3b8..0x8280a3c0"
        )).unwrap();
        assert_eq!(combined, [
            (0x806458, 0x80a3b8), (0x80a3b8, 0x80a3c0), (0x8c4448, 0x8c4470)
        ]);
        assert_eq!(ranges("0x828c4460..0x828c4480,0x828c4448..0x828c4470,0x828c4478..0x828c4490").unwrap(),
            [(0x8c4448, 0x8c4490)]);

        let combined = ranges("0x82000004..0x82000010,0x8200000c..0x82000018").unwrap();
        let mut items = vec![(4, 12, hole("a")), (12, 24, hole("b"))];
        assert_eq!(merge(&mut items, &combined).unwrap()["a"], ["b"]);
        let mut native = vec![(4, 12, hole("a")), (12, 24, RegionKind::UnitData("native.obj".into(), 0))];
        let before = format!("{native:?}");
        assert!(merge_zeroed(&mut native, &combined, &[0; 24]).is_err());
        assert_eq!(format!("{native:?}"), before);
    }

    #[test]
    fn explicitly_recreates_only_verified_zero_spans_in_rva_order() {
        let input = vec![(4, 12, RegionKind::Hole("tp_vx_qos".into())), (12, 16, hole("bandwidth")), (24, 32, hole("broadcast"))];
        let mut items = input.clone();
        let result = merge_zeroed(&mut items, &[(4, 32)], &[0; 32]).unwrap();
        assert_eq!(result["@tp_vx_qos"], ["bandwidth", "@gap:16:24", "broadcast"]);
        assert_eq!(gap(&result["@tp_vx_qos"][1]), Some((16, 24)));
        assert_eq!(items.len(), 1);
        assert!(merge(&mut input.clone(), &[(4, 32)]).is_err());
        let mut nonzero = [0; 32];
        nonzero[18] = 1;
        assert!(merge_zeroed(&mut input.clone(), &[(4, 32)], &nonzero).is_err());
        assert!(merge_zeroed(&mut input.clone(), &[(4, 32)], &[0; 18]).is_err());
    }

    #[test]
    fn zero_span_mode_cannot_absorb_native_data() {
        let mut items = vec![(4, 12, hole("a")), (12, 24, RegionKind::UnitData("native.obj".into(), 0)), (24, 32, hole("b"))];
        let before = format!("{items:?}");
        assert!(merge_zeroed(&mut items, &[(4, 32)], &[0; 32]).is_err());
        assert_eq!(format!("{items:?}"), before);
    }

    #[test]
    fn shared_singletons_keep_their_addresses_like_other_pool_members() {
        let text = "static int bandwidth;\n";
        let idents = vec![("bandwidth".into(), 4)];
        let ordinary = crate::wrap_static_bss_definitions(text, &idents, ".bss$g00001", 0, 7, false, false).unwrap();
        let shared = crate::wrap_static_bss_definitions(text, &idents, ".bss$g00001", 0, 7, true, false).unwrap();
        assert!(!ordinary.contains("__wpl_keep_pre_bss_7"));
        assert!(shared.contains("__wpl_keep_pre_bss_7[1] = { (void *)&bandwidth }"));
    }
}
