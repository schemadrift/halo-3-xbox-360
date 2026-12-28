//! A component's sources as tools/ltcg.py rewrites and reads them: their directives (flags, compiler, exports,
//! inlinable names), every member definition marked __declspec(noinline), exported callees, the target's
//! linker name, and floating-point literals pooled as constants.

use super::py::{PyErr, R};
use fancy_regex::{Captures, Regex as Fancy, RegexBuilder};
use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

// A comment may sit between the parameters and the brace (IJG's style).
const BODY: &str = r"\s*\([^;{}]*\)(?:\s*/\*(?:[^*]|\*(?!/))*\*/)*\s*\n?\s*\{";
// (noinline only: a member function's cv-qualifiers or exception specification may follow its parameters,
// `T *C::get() const {`: BODY skipped every const member, so LTCG inlined const callees retail calls, 0x88c60)
const BODY_QUALIFIED: &str = r"\s*\([^;{}]*\)(?:\s*\b(?:const|volatile)\b)*(?:\s*throw\s*\([^;{}()]*\))?(?:\s*/\*(?:[^*]|\*(?!/))*\*/)*\s*\n?\s*\{";

fn fancy(pattern: &str) -> Fancy {
    RegexBuilder::new(pattern).backtrack_limit(usize::MAX).build().unwrap()
}

/// walls1 (WALLS1_NOINLINE: a comma list of const, qual, mixed; both = all three; off = none; default both): `const` marks cv-qualified member definitions too;
/// `qual` matches a qualified definition (`C::f`) against the never-called records' qualified names.
fn walls1(mode: &str) -> bool {
    let v = std::env::var("WALLS1_NOINLINE").unwrap_or_else(|_| "both".into());
    v == "both" || v.split(',').any(|m| m == mode)
}

fn definition_q() -> &'static Fancy {
    static RE: OnceLock<Fancy> = OnceLock::new();
    RE.get_or_init(|| fancy(&format!(r"(?m)^(?!\s)(?!(?:if|while|for|switch|return|else|do)\b)(?!.*__declspec\(noinline\))([^;{{}}\n#/]*?\b(FUN_[0-9a-f]{{8}}){})", BODY_QUALIFIED)))
}

fn named_definition_q() -> &'static Fancy {
    static RE: OnceLock<Fancy> = OnceLock::new();
    RE.get_or_init(|| {
        fancy(&format!(
            r"(?m)^(?!\s)(?!(?:if|while|for|switch|return|else|do)\b)(?!.*__declspec\(noinline\))([^;{{}}\n#/]*?\b(?!(?:GLOBAL|LOCAL|METHODDEF|EXTERN)\s*\()([A-Za-z_]\w*){})",
            BODY_QUALIFIED
        ))
    })
}

fn named_definition_q_tmpl() -> &'static Fancy {
    static RE: OnceLock<Fancy> = OnceLock::new();
    RE.get_or_init(|| {
        fancy(&format!(
            r"(?m)^(?!\s)(?!(?:if|while|for|switch|return|else|do)\b)(?!.*__declspec\(noinline\))([^;{{}}\n#/]*?\b(?!(?:GLOBAL|LOCAL|METHODDEF|EXTERN)\s*\()([A-Za-z_]\w*)(?:\s*<[^;{{}}()<>]*(?:<[^;{{}}()<>]*>[^;{{}}()<>]*)*>)?{})",
            BODY_QUALIFIED
        ))
    })
}

/// The innermost class a definition's head qualifies its name with (`c_area_set<t, n>::find` -> c_area_set).
fn qualifier(head_before_name: &str) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"\b([A-Za-z_]\w*)\s*(?:<[^;{}()<>]*(?:<[^;{}()<>]*>[^;{}()<>]*)*>)?\s*::\s*~?\s*$").unwrap());
    re.captures(head_before_name).map(|m| m[1].to_string())
}

fn definition() -> &'static Fancy {
    static RE: OnceLock<Fancy> = OnceLock::new();
    RE.get_or_init(|| fancy(&format!(r"(?m)^(?!\s)(?!(?:if|while|for|switch|return|else|do)\b)(?!.*__declspec\(noinline\))([^;{{}}\n#/]*?\b(FUN_[0-9a-f]{{8}}){})", BODY)))
}

fn named_definition() -> &'static Fancy {
    static RE: OnceLock<Fancy> = OnceLock::new();
    RE.get_or_init(|| {
        fancy(&format!(
            r"(?m)^(?!\s)(?!(?:if|while|for|switch|return|else|do)\b)(?!.*__declspec\(noinline\))([^;{{}}\n#/]*?\b(?!(?:GLOBAL|LOCAL|METHODDEF|EXTERN)\s*\()([A-Za-z_]\w*){})",
            BODY
        ))
    })
}

fn regex_error(e: fancy_regex::Error) -> PyErr {
    PyErr::new("RuntimeError", format!("regular expression failed: {}", e))
}

/// re.sub(pattern, function, text) for a pattern with lookaround.
fn sub(re: &Fancy, text: &str, mut f: impl FnMut(&Captures, &str) -> R<String>) -> R<String> {
    let mut out = String::with_capacity(text.len() + 64);
    let mut last = 0;
    for caps in re.captures_iter(text) {
        let caps = caps.map_err(regex_error)?;
        let m = caps.get(0).unwrap();
        out.push_str(&text[last..m.start()]);
        out.push_str(&f(&caps, text)?);
        last = m.end();
    }
    out.push_str(&text[last..]);
    Ok(out)
}

/// The names each match of ``re`` defines (group 2).
fn defined_by(re: &Fancy, text: &str) -> R<Vec<String>> {
    let mut out = Vec::new();
    for caps in re.captures_iter(text) {
        let caps = caps.map_err(regex_error)?;
        out.push(caps.get(2).unwrap().as_str().to_string());
    }
    Ok(out)
}

/// ltcg.flags_of.
pub fn flags_of(text: &str) -> Vec<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"//\s*@flags\s+(.+)").unwrap());
    match re.captures(text) {
        Some(m) => m[1].split_whitespace().map(String::from).collect(),
        None => vec!["/TP".into(), "/O2".into()],
    }
}

/// ltcg.compiler_of (``default``: the first compiler bfb.json lists).
pub fn compiler_of(text: &str, default: &str) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"//\s*@compiler\s+(\S+)").unwrap());
    match re.captures(text) {
        Some(m) => m[1].to_string(),
        None => default.to_string(),
    }
}

/// ltcg.inlinable: the names listed after ``// @ltcg-inline``.
pub fn inlinable(texts: &[String]) -> HashSet<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?m)^//\s*@ltcg-inline\s+(.+)$").unwrap());
    let mut out = HashSet::new();
    for text in texts {
        for m in re.captures_iter(text) {
            out.extend(m[1].split_whitespace().map(String::from));
        }
    }
    out
}

/// ltcg.exported: the names listed after ``// @ltcg-export`` (in order of appearance).
pub fn exported(texts: &[String]) -> Vec<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"//\s*@ltcg-export\s+([^\n]+)").unwrap());
    let mut out: Vec<String> = Vec::new();
    for text in texts {
        for m in re.captures_iter(text) {
            for name in m[1].split_whitespace() {
                if !out.iter().any(|n| n == name) {
                    out.push(name.to_string());
                }
            }
        }
    }
    out
}

/// ltcg.noinline(text, keep): member definitions marked __declspec(noinline).
pub fn noinline(text: &str, keep: &HashSet<String>, identifiers: &HashSet<String>) -> R<String> {
    noinline_impl(text, keep, identifiers, &HashSet::new(), true)
}

/// noinline, except a definition that only the walls1 rules (const, qual) would newly mark and whose record `exempt`
/// names (`C::name`, `~name` or a bare name: retail inlined it somewhere in the compiled program) stays unmarked.
pub fn noinline_w1(text: &str, keep: &HashSet<String>, identifiers: &HashSet<String>, exempt: &HashSet<String>) -> R<String> {
    noinline_impl(text, keep, identifiers, exempt, false)
}

fn noinline_impl(
    text: &str,
    keep: &HashSet<String>,
    identifiers: &HashSet<String>,
    exempt: &HashSet<String>,
    tmpl_spec: bool,
) -> R<String> {
    static ALIASES: OnceLock<Regex> = OnceLock::new();
    static LINKAGE: OnceLock<Regex> = OnceLock::new();
    static FUN: OnceLock<Regex> = OnceLock::new();
    static LOCALS: OnceLock<Regex> = OnceLock::new();
    let aliases_re = ALIASES.get_or_init(|| Regex::new(r"(?m)^#\s*define\s+(\w+)\s+FUN_[0-9a-f]{8}\b").unwrap());
    let linkage_re = LINKAGE.get_or_init(|| Regex::new(r#"^(\s*extern\s+"C"\s+)"#).unwrap());
    let fun_re = FUN.get_or_init(|| Regex::new(r"^FUN_[0-9a-f]{8}$").unwrap());
    let locals_re = LOCALS.get_or_init(|| Regex::new(r"\b(static|inline|__inline|__forceinline|LOCAL|METHODDEF)\b").unwrap());
    let aliases: HashSet<&str> = aliases_re.captures_iter(text).map(|m| m.get(1).unwrap().as_str()).collect();

    let qual = walls1("qual");
    let mark = |caps: &Captures| -> String {
        let whole = caps.get(0).unwrap().as_str();
        let name = caps.get(2).unwrap().as_str();
        if keep.contains(name) {
            return whole.to_string();
        }
        // (qual: keep holds `C::name` and `~name` for never-called members; a definition qualified by C is kept only
        // by its own class's entry, an unqualified one by any member of that name, as before)
        if qual {
            let g1 = caps.get(1).unwrap();
            let before = &whole[..caps.get(2).unwrap().start() - g1.start()];
            let is_dtor = before.trim_end().ends_with('~');
            let kept = match qualifier(before) {
                Some(c) => keep.contains(&format!("{c}::{name}")) || (is_dtor && keep.contains(&format!("{c}::~{name}"))),
                None => keep.contains(&format!("~{name}")),
            };
            if kept {
                return whole.to_string();
            }
        }
        // (walls1 mixed: a mark the old rules would not make, on a record retail inlined somewhere, is not made)
        if !exempt.is_empty() {
            let g1 = caps.get(1).unwrap();
            let before = &whole[..caps.get(2).unwrap().start() - g1.start()];
            let old_form = if name.starts_with("FUN_") { definition().is_match(whole).unwrap_or(false) } else { named_definition().is_match(whole).unwrap_or(false) };
            let old_marked = old_form && !keep.contains(&format!("~{name}"));
            let ex = match qualifier(before) {
                Some(c) => exempt.contains(&format!("{c}::{name}")) || exempt.contains(name),
                None => exempt.contains(&format!("~{name}")) || exempt.contains(name),
            };
            if !old_marked && ex {
                return whole.to_string();
            }
        }
        let head = caps.get(1).unwrap().as_str();
        // (after a template's parameter list: `__declspec(noinline) template <...>` does not compile, 0x65b6d0)
        if head.starts_with("template") {
            let mut depth = 0;
            for (i, c) in head.char_indices() {
                match c {
                    '<' => depth += 1,
                    '>' => {
                        depth -= 1;
                        if depth == 0 {
                            return format!("{} __declspec(noinline) {}", &head[..=i], head[i + 1..].trim_start());
                        }
                    }
                    _ => {}
                }
            }
        }
        if let Some(l) = linkage_re.captures(head) {
            let g = l.get(1).unwrap();
            return format!("{}__declspec(noinline) {}", g.as_str(), &head[g.end()..]);
        }
        format!("__declspec(noinline) {}", head)
    };
    let cq = walls1("const");
    let first = sub(if cq { definition_q() } else { definition() }, text, |caps, _| Ok(mark(caps)))?;
    let named_re = if cq {
        if tmpl_spec { named_definition_q_tmpl() } else { named_definition_q() }
    } else {
        named_definition()
    };
    let marked = sub(named_re, &first, |caps, string| {
        let g1 = caps.get(1).unwrap();
        let g2 = caps.get(2).unwrap();
        let mut head: &str = &g1.as_str()[..g2.start() - g1.start()];
        if head.trim().is_empty() {
            // the name starts its line: its type is on the line above
            let start = g1.start();
            let above: i64 = if start == 0 {
                // rfind("\n", 0, -1): the slice that follows starts past index 0, so it is empty
                -2
            } else {
                string[..start - 1].rfind('\n').map_or(-1, |i| i as i64)
            };
            head = if above == -2 { "" } else { &string[(above + 1) as usize..start] };
        }
        let name = g2.as_str();
        let member = aliases.contains(name) || identifiers.contains(name) || fun_re.is_match(name);
        if !member || locals_re.is_match(head) {
            return Ok(caps.get(0).unwrap().as_str().to_string());
        }
        Ok(mark(caps))
    })?;
    // (and a return type spelled by a macro on its own line, `GLOBAL(void FAR *)` above `alloc_large(...)`: libjpeg's
    // sources did not compile in the whole program and went to retail's bytes, 0x5d5120)
    static MACRO_TYPE: OnceLock<Regex> = OnceLock::new();
    let macro_re = MACRO_TYPE.get_or_init(|| Regex::new(r"(?m)^([ \t]*[A-Z][A-Z0-9_]*\([^\n()]*\))[ \t]*\n__declspec\(noinline\) ").unwrap());
    let marked = macro_re.replace_all(&marked, "__declspec(noinline) $1\n").into_owned();
    // a return type ending its own line in `*` or `&` (`const T *` above `C::f(void)`): the mark goes before the type, as
    // `T * __declspec(noinline) C::f` does not compile (0x4c6080)
    static MOVE: OnceLock<Regex> = OnceLock::new();
    let move_re = MOVE.get_or_init(|| Regex::new(r"(?m)^([^\n#/]*[*&])[ \t]*\n__declspec\(noinline\) ").unwrap());
    Ok(move_re.replace_all(&marked, "__declspec(noinline) $1\n").into_owned())
}

/// ltcg.export(text, names): declarations and definitions of ``names`` marked __declspec(dllexport).
pub fn export(text: &str, names: &[String]) -> R<String> {
    let mut text = text.to_string();
    for name in names {
        let pattern = fancy(&format!(
            r#"(?m)^(?!\s)((?:extern\s+"C"\s+)?)((?:__declspec\(noinline\)\s+)?)(?!.*__declspec\(dllexport\))(?!return\b)([^;{{}}\n#/=()]*?\b{}\s*\()"#,
            fancy_regex::escape(name)
        ));
        text = sub(&pattern, &text, |caps, _| {
            let g1 = caps.get(1).map_or("", |m| m.as_str());
            let g2 = caps.get(2).map_or("", |m| m.as_str());
            let g3 = caps.get(3).map_or("", |m| m.as_str());
            if g3.trim_start().starts_with("template") {
                return Ok(caps.get(0).unwrap().as_str().to_string());
            }
            Ok(format!(
                "{}{}__declspec(dllexport) {}",
                g1, g2, g3
            ))
        })?;
    }
    Ok(text)
}

/// ltcg.target_symbol(rva, text, names): FUN_<va> when the source defines it, else the names.json name at ``rva``
/// whose identifier the source defines.
pub fn target_symbol(rva: i64, text: &str, names: &HashMap<String, i64>) -> R<String> {
    static HEADS: OnceLock<Regex> = OnceLock::new();
    let heads = HEADS.get_or_init(|| Regex::new(r"\b([A-Za-z_]\w*)\s*\([^;{}()]*\)\s*\{").unwrap());
    let fun = format!("FUN_{:08x}", rva + super::project::RETAIL_BASE);
    let mut defined: HashSet<String> = defined_by(definition(), text)?.into_iter().collect();
    defined.extend(defined_by(named_definition(), text)?);
    defined.extend(defined_by(definition_q(), text)?);
    defined.extend(defined_by(named_definition_q(), text)?);
    defined.extend(defined_by(named_definition_q_tmpl(), text)?);
    defined.extend(heads.captures_iter(text).map(|m| m[1].to_string()));
    // a C++ member or overloaded function: its decorated name from the source's own `// @address <rva> ?name@...`
    // (the undecorated FUN_ name is no symbol of the object, so the build would take the wrong or an empty body)
    for (name, value) in super::project::directives(text)? {
        if value == rva && name.starts_with('?') {
            if let Some(id) = super::project::identifier_or_ctor_dtor(&name) {
                if defined.contains(id) {
                    return Ok(name);
                }
            }
        }
    }
    if defined.contains(&fun) {
        return Ok(fun);
    }
    let mut sorted: Vec<(&String, &i64)> = names.iter().collect();
    sorted.sort();
    for (name, value) in sorted {
        if *value == rva {
            if let Some(id) = super::project::identifier_or_ctor_dtor(name) {
                if defined.contains(id) {
                    return Ok(name.clone());
                }
            }
        }
    }
    Ok(fun)
}

/// ltcg.literal_size: bytes of a literal the compiler names by its content (0 for other names).
pub fn literal_size(name: &str) -> i64 {
    static REAL: OnceLock<Regex> = OnceLock::new();
    static STRING: OnceLock<Regex> = OnceLock::new();
    let real = REAL.get_or_init(|| Regex::new(r"^__real@([0-9a-f]+)$").unwrap());
    let string = STRING.get_or_init(|| Regex::new(r"^\?\?_C@_[01](?:(\d)|([A-P]+)@)").unwrap());
    if let Some(m) = real.captures(name) {
        return (m[1].chars().count() / 2) as i64;
    }
    if let Some(m) = string.captures(name) {
        if let Some(d) = m.get(1) {
            return d.as_str().chars().next().and_then(|c| c.to_digit(10)).unwrap_or(0) as i64 + 1;
        }
        let hex: String = m[2].chars().map(|c| b"0123456789ABCDEF"[(c as u8 - b'A') as usize] as char).collect();
        return i64::from_str_radix(&hex, 16).unwrap_or(i64::MAX);
    }
    0
}

fn float_literal() -> &'static Fancy {
    static RE: OnceLock<Fancy> = OnceLock::new();
    RE.get_or_init(|| fancy(r"(?<![\w.])((?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)([fF]?)(?![\w.])"))
}

/// ltcg.pool_literals(text, first): floating-point literals in function bodies as namespace-scope constants.
pub fn pool_literals(text: &str, first: usize) -> R<String> {
    let brace = match text.find('{') {
        Some(b) => b,
        None => return Ok(text.to_string()),
    };
    let (head, body) = (&text[..brace], &text[brace..]);
    let mut constants: HashMap<(String, bool), String> = HashMap::new();
    let mut order: Vec<(String, &'static str, String)> = Vec::new();
    let body = sub(float_literal(), body, |caps, _| {
        let literal = caps.get(1).unwrap().as_str();
        let single = !caps.get(2).map_or("", |m| m.as_str()).is_empty();
        let value: f64 = literal.parse().map_err(|_| PyErr::new("ValueError", format!("could not convert string to float: '{}'", literal)))?;
        let bits = if single {
            if value.is_finite() && (value as f32).is_infinite() {
                return Err(PyErr::new("OverflowError", "float too large to pack with f format"));
            }
            (value as f32).to_be_bytes().iter().map(|b| format!("{:02x}", b)).collect::<String>()
        } else {
            value.to_be_bytes().iter().map(|b| format!("{:02x}", b)).collect::<String>()
        };
        let key = (bits.clone(), single);
        if !constants.contains_key(&key) {
            let n = format!("k_literal_{}{}", if single { "f" } else { "d" }, bits);
            constants.insert(key.clone(), n.clone());
            order.push((n, if single { "float" } else { "double" }, format!("{}{}", literal, if single { "f" } else { "" })));
        }
        Ok(constants[&key].clone())
    })?;
    if order.is_empty() {
        return Ok(text.to_string());
    }
    if 0 < first && first < order.len() {
        let chosen = order.remove(first);
        order.insert(0, chosen);
    }
    let declarations: String = order.iter().map(|(n, kind, value)| format!("const {} {} = {};\n", kind, n, value)).collect();
    let lines: Vec<&str> = head.split('\n').collect();
    let mut at = 0;
    for (n, line) in lines.iter().enumerate() {
        if ["#include", "// @", "//", "/*", " *"].iter().any(|p| line.starts_with(p)) || line.trim().is_empty() {
            at = n + 1;
            continue;
        }
        break;
    }
    Ok(format!(
        "{}{}{}{}{}",
        lines[..at].join("\n"),
        if at > 0 { "\n" } else { "" },
        declarations,
        lines[at..].join("\n"),
        body
    ))
}

/// The names ``text`` defines as functions: FUN_ names and other definitions (their unqualified identifiers).
pub fn defined_names(text: &str) -> R<Vec<String>> {
    let mut out = defined_by(definition(), text)?;
    for n in defined_by(named_definition(), text)?
        .into_iter()
        .chain(defined_by(named_definition_q_tmpl(), text)?)
    {
        if !out.contains(&n) {
            out.push(n);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn noinline_before_a_split_pointer_return_type() {
        let ids: HashSet<String> = ["get_hopper_statistics".to_string()].into_iter().collect();
        let text = "const s *\nc_screen::get_hopper_statistics(void)\n{\n    return 0;\n}\n";
        let out = noinline(text, &HashSet::new(), &ids).unwrap();
        assert_eq!(out, "__declspec(noinline) const s *\nc_screen::get_hopper_statistics(void)\n{\n    return 0;\n}\n");
        let plain = "void\nFUN_82000000(void)\n{\n}\n";
        assert_eq!(noinline(plain, &HashSet::new(), &HashSet::new()).unwrap(), "void\n__declspec(noinline) FUN_82000000(void)\n{\n}\n");
    }

    #[test]
    fn noinline_const_member_and_qualified_keep() {
        let ids: HashSet<String> = ["get_resources".to_string(), "deallocate".to_string()].into_iter().collect();
        let text = "s *c_bsp::get_resources() const\n{\n    return 0;\n}\n";
        assert_eq!(noinline(text, &HashSet::new(), &ids).unwrap(), "__declspec(noinline) s *c_bsp::get_resources() const\n{\n    return 0;\n}\n");
        let keep: HashSet<String> = ["c_bink_allocation::deallocate".to_string(), "~deallocate".to_string()].into_iter().collect();
        let heap = "void c_rockall_heap::deallocate(void *a)\n{\n}\n";
        assert_eq!(noinline(heap, &keep, &ids).unwrap(), "__declspec(noinline) void c_rockall_heap::deallocate(void *a)\n{\n}\n");
        let bink = "void c_bink_allocation::deallocate(void *a)\n{\n}\n";
        assert_eq!(noinline(bink, &keep, &ids).unwrap(), bink);
        let tmpl = "template <class t, long n>\nvoid c_set<t, n>::deallocate(void *a)\n{\n}\n";
        let keep2: HashSet<String> = ["c_set::deallocate".to_string()].into_iter().collect();
        assert_eq!(noinline(tmpl, &keep2, &ids).unwrap(), tmpl);
        assert_eq!(qualifier("template<> void c_gen<s_map<int> >::"), Some("c_gen".to_string()));
        assert_eq!(qualifier("template<> hkPointerMapBase<unsigned long>::"), Some("hkPointerMapBase".to_string()));
        assert_eq!(qualifier("s *hkString::Rep::"), Some("Rep".to_string()));
        assert_eq!(qualifier("void "), None);
    }

    #[test]
    fn noinline_and_target_symbol_on_ctor_dtor() {
        let sym = "??0c_animation_channel_settings@@QAA@XZ";
        let id = super::super::project::identifier_or_ctor_dtor(sym).unwrap().to_string();
        assert_eq!(id, "c_animation_channel_settings");
        let ids: HashSet<String> = [id, "evaluate".to_string()].into_iter().collect();
        let src = "// @address 0xdcd10 ??0c_animation_channel_settings@@QAA@XZ\nc_animation_channel_settings::c_animation_channel_settings()\n{\n}\n";
        assert_eq!(
            noinline(src, &HashSet::new(), &ids).unwrap(),
            "// @address 0xdcd10 ??0c_animation_channel_settings@@QAA@XZ\n__declspec(noinline) c_animation_channel_settings::c_animation_channel_settings()\n{\n}\n"
        );
        assert_eq!(target_symbol(0xdcd10, src, &HashMap::new()).unwrap(), sym);

        let tsym = "??$evaluate@Vc_particle_state_list@@@c_editable_property_base@@QBAMPBVc_particle_state_list@@@Z";
        assert_eq!(super::super::project::identifier_or_ctor_dtor(tsym), Some("evaluate"));
        let tsrc = "template<> float c_editable_property_base::evaluate<c_particle_state_list>(const c_particle_state_list *states) const\n{\n    return 0.0f;\n}\n";
        assert_eq!(
            noinline(tsrc, &HashSet::new(), &ids).unwrap(),
            "template<> __declspec(noinline) float c_editable_property_base::evaluate<c_particle_state_list>(const c_particle_state_list *states) const\n{\n    return 0.0f;\n}\n"
        );

        let hk_ids: HashSet<String> = ["hkMemory".to_string()].into_iter().collect();
        let hk_keep: HashSet<String> = ["hkMemory::~hkMemory".to_string()].into_iter().collect();
        let hk_src = "hkMemory::~hkMemory()\n{\n}\nhkMemory::hkMemory()\n{\n}\n";
        assert_eq!(
            noinline_w1(hk_src, &hk_keep, &hk_ids, &HashSet::new()).unwrap(),
            "hkMemory::~hkMemory()\n{\n}\n__declspec(noinline) hkMemory::hkMemory()\n{\n}\n"
        );
    }
}
