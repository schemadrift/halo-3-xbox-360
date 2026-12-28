//! Interface stubs: a callee's REGISTER INTERFACE for an LTCG component without an exact callee.
//!
//! Retail was linked with /LTCG, so a caller keeps values in the volatile registers its callee (and everything the
//! callee calls) leaves alone. The component build (ltcg.rs) reproduces that only with the callee's source in the
//! component, and the caller's code depends on the callee's code only through the registers that code writes
//! (local/bfb/interfaces.json "writes", from retail). A stub here is a C definition with the callee's prototype
//! (copied from the caller's declaration) whose compiled code writes those registers, as the XDK compiler
//! allocates them in a leaf:
//!
//! - integer temporaries r10, r9, ... down (the base of the stub's volatile arrays in r11),
//! - float temporaries f0, f13, f12, ... down,
//! - r3 (f1) by the return value, cr6 by a compare,
//! - r12 (a non-leaf) and the argument registers r3.. by a call to a helper of the stub's own that takes them.
//!
//! What a stub cannot write the same way (r0, cr0/cr1/cr5/cr7, vector registers, a gap below r10) is left out
//! (`missing`) or written in excess (`extra`); `plan` says which. A stub never proves a callee: a caller built
//! with stubs is a seed (scores, drafts), never a record.
//!
//! LIFT_NOIFSTUB=1 turns stubs off in the batch.

use std::collections::BTreeSet;

pub fn enabled() -> bool {
    std::env::var_os("LIFT_NOIFSTUB").map_or(true, |v| v.is_empty())
}

/// How a stub writes registers, and how far that is from the interface asked for.
#[derive(Debug, Clone, Default)]
pub struct Plan {
    /// integer temporaries: r10 down to r(11-ints)
    pub ints: usize,
    /// float temporaries: f0, then f13 down
    pub floats: usize,
    /// a helper call with this many integer arguments (r3..), making the stub non-leaf (r12)
    pub call: Option<usize>,
    pub cr6: bool,
    /// the helper also takes a float (f1)
    pub fcall: usize,
    /// a jump-table switch on t0 (r0, r12, cr6)
    pub switch: bool,
    /// a record form (cr0) on the last temporary, the stub compiled /O1 (/O2 does not emit record forms)
    pub cr0: bool,
    /// an int return that leaves r3 alone: the first parameter (in r3) returned as it came
    pub ret_param: bool,
    /// the base register r11 is written (any temporary or the helper's stores)
    pub base: bool,
    /// registers asked for that the stub does not write / the stub writes that were not asked for
    pub missing: Vec<String>,
    pub extra: Vec<String>,
}

fn float_order() -> Vec<String> {
    let mut v = vec!["f0".to_string()];
    for i in (1..=13).rev() {
        v.push(format!("f{i}"));
    }
    v
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Ret {
    Void,
    Int,
    Float,
}

/// The stub's plan for the interface ``writes`` of a function returning ``ret`` with ``int_params`` integer
/// parameters (the first in r3).
pub fn plan(writes: &[String], ret: Ret, int_params: usize) -> Plan {
    let w: BTreeSet<&str> = writes.iter().map(String::as_str).collect();
    let mut p = Plan::default();
    // integer temporaries: r10 down while asked for
    for r in (4..=10).rev() {
        if w.contains(format!("r{r}").as_str()) {
            p.ints += 1;
        } else {
            break;
        }
    }
    // a non-leaf callee: the helper call takes as many arguments as r3.. are asked for in a row (beyond the
    // temporaries' reach)
    // r0 (and r12) as a leaf writes them: a jump table
    p.switch = w.contains("r0") && p.ints > 0;
    if w.contains("r12") {
        let mut j = 0;
        while j < 8 && w.contains(format!("r{}", 3 + j).as_str()) {
            j += 1;
        }
        if !p.switch || j >= 2 {
            p.call = Some(j);
        }
    }
    p.cr0 = w.contains("cr0") && p.ints > 0;
    let order = float_order();
    for f in &order {
        if w.contains(f.as_str()) {
            p.floats += 1;
        } else {
            break;
        }
    }
    // f0 not asked for but f13.. is: start the run anyway when it is most of them (f0 extra)
    if p.floats == 0 && w.contains("f13") {
        p.floats = 1 + order[1..].iter().take_while(|f| w.contains(f.as_str())).count();
    }
    // a 13th float temporary goes to f31, not f2
    p.floats = p.floats.min(12);
    p.cr6 = w.contains("cr6");
    // float arguments f1, f2, .. of the helper, as many as asked for in a row
    if p.call.is_some() {
        let k = (1..=13).take_while(|i| w.contains(format!("f{i}").as_str())).count();
        p.fcall = if ret == Ret::Float && k <= 1 { 0 } else { k };
    }
    p.base = p.ints > 0 || p.floats > 0 || p.call.is_some() || w.contains("r11") || p.cr6;
    let written = written(&p, ret, int_params);
    p.missing = writes.iter().filter(|r| !written.contains(r.as_str())).cloned().collect();
    p.extra = written.iter().filter(|r| !w.contains(r.as_str())).map(|s| s.to_string()).collect();
    p
}

/// The registers a stub following ``p`` writes (the model the compiler's allocation was measured against).
pub fn written(p: &Plan, ret: Ret, int_params: usize) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if p.switch {
        for r in ["r0", "r12", "cr6"] {
            out.insert(r.to_string());
        }
    }
    if p.cr0 {
        out.insert("cr0".to_string());
    }
    if p.base {
        out.insert("r11".to_string());
    }
    for i in 0..p.ints {
        out.insert(format!("r{}", 10 - i));
    }
    let order = float_order();
    for f in order.iter().take(p.floats) {
        out.insert(f.clone());
    }
    if let Some(j) = p.call {
        out.insert("r12".to_string());
        for i in 0..j {
            out.insert(format!("r{}", 3 + i));
        }
        for i in 0..p.fcall {
            out.insert(format!("f{}", 1 + i));
        }
    }
    match ret {
        Ret::Int if !p.ret_param => {
            out.insert("r3".to_string());
        }
        Ret::Int => {}
        Ret::Float => {
            out.insert("f1".to_string());
        }
        Ret::Void => {}
    }
    if p.cr6 {
        out.insert("cr6".to_string());
        // a compare needs a value: a temporary, else an integer parameter, else a load into r10
        if p.ints == 0 && p.floats == 0 && int_params == 0 {
            out.insert("r10".to_string());
        }
    }
    out
}

/// A parsed declaration: return type text, parameter types.
#[derive(Debug, Clone)]
pub struct Decl {
    pub ret: String,
    pub params: Vec<String>,
}

fn split_top(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' | '<' | '[' => {
                depth += 1;
                cur.push(c)
            }
            ')' | '>' | ']' => {
                depth -= 1;
                cur.push(c)
            }
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

/// The declaration of ``name`` in ``text`` (a prototype ending in ';').
pub fn declaration(text: &str, name: &str) -> Option<Decl> {
    let re = regex::Regex::new(&format!(r"(?m)^\s*([^;{{}}#/\n]*?)\b{}\s*\(([^;{{}}]*)\)\s*;", regex::escape(name))).ok()?;
    let m = re.captures(text)?;
    let mut ret = m[1].trim().to_string();
    for strip in ["extern ", "static ", "__declspec(noinline) "] {
        while let Some(r) = ret.strip_prefix(strip) {
            ret = r.trim().to_string();
        }
    }
    if ret.is_empty() || ret.contains("__declspec") || ret.contains('(') {
        return None;
    }
    let inner = m[2].trim();
    let params = if inner.is_empty() || inner == "void" { vec![] } else { split_top(inner) };
    Some(Decl { ret, params })
}

fn ret_kind(ret: &str) -> Option<Ret> {
    let r = ret.trim();
    if r == "void" {
        return Some(Ret::Void);
    }
    if r.contains('*') {
        return Some(Ret::Int);
    }
    let words: Vec<&str> = r.split_whitespace().filter(|w| !matches!(*w, "const" | "volatile")).collect();
    let ints = ["int", "unsigned", "signed", "char", "short", "long", "bool", "__int64", "_Bool", "uint", "BOOL", "DWORD", "HRESULT"];
    if words.iter().all(|w| ints.contains(w)) {
        return Some(Ret::Int);
    }
    if words == ["float"] || words == ["double"] {
        return Some(Ret::Float);
    }
    None
}

fn is_float_type(t: &str) -> bool {
    let t = t.trim();
    !t.contains('*') && (t.starts_with("float") || t.starts_with("double"))
}

/// A parameter with a name: ``int`` -> ``int p0``; ``void (*)(int)`` -> ``void (*p0)(int)``; None for a vector or
/// struct passed by value it cannot tell apart.
fn named(t: &str, n: usize) -> Option<String> {
    // "..." or a macro standing for it (VARARGS)
    if t == "..." || (t.chars().all(|c| c.is_ascii_uppercase() || c == '_') && t.len() > 1) {
        return Some(t.to_string());
    }
    if let Some(i) = t.find("(*") {
        return Some(format!("{}(*p{}{}", &t[..i], n, &t[i + 2..]));
    }
    if t.contains('[') {
        return None;
    }
    // a declaration that names its parameter: the name replaced
    static NAMED: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let re = NAMED.get_or_init(|| regex::Regex::new(r"^(.*?[\s\*&])([A-Za-z_]\w*)$").unwrap());
    let types = ["int", "char", "unsigned", "signed", "long", "short", "float", "double", "void", "const", "volatile", "struct", "union", "enum", "__int64", "bool"];
    let qualifiers = ["const", "volatile", "struct", "union", "enum", "unsigned", "signed"];
    if let Some(m) = re.captures(t) {
        let (prefix, last) = (m.get(1).unwrap().as_str(), m.get(2).unwrap().as_str());
        let by_star = prefix.trim_end().ends_with('*') || prefix.trim_end().ends_with('&');
        let prefix_words: Vec<&str> = prefix.split(|c: char| c.is_whitespace() || c == '*' || c == '&').filter(|w| !w.is_empty()).collect();
        let only_qualifiers = prefix_words.iter().all(|w| qualifiers.contains(w));
        if !prefix_words.is_empty() && !types.contains(&last) && (by_star || !only_qualifiers) && !only_qualifiers {
            return Some(format!("{prefix}p{n}"));
        }
    }
    Some(format!("{t} p{n}"))
}

/// The target's text before its definition: flags, includes, declarations.
fn header_of(target: &str, target_name: &str) -> Option<String> {
    let re = regex::Regex::new(&format!(r"(?m)^[^\s;{{}}#/][^;{{}}\n]*\b{}\s*\([^;{{}}]*\)\s*\n?\s*\{{", regex::escape(target_name))).ok()?;
    let m = re.find(target)?;
    Some(target[..m.start()].to_string())
}

/// The stub source of ``callee`` with the interface ``writes``, its declaration taken from the target's text
/// (``target_name`` names the target's definition there); and its plan. None when the declaration is missing or
/// has a type the stub cannot return or name.
pub fn stub_source(target: &str, target_name: &str, callee: &str, writes: &[String]) -> Option<(String, Plan)> {
    let decl = declaration(target, callee)?;
    let ret = ret_kind(&decl.ret)?;
    let header = header_of(target, target_name)?;
    let mut params = Vec::new();
    let mut int_params = Vec::new();
    for (n, t) in decl.params.iter().enumerate() {
        params.push(named(t, n)?);
        if t != "..." && !is_float_type(t) && !t.contains("__vector") && (t.contains('*') || ret_kind(t) == Some(Ret::Int)) {
            int_params.push(n);
        }
    }
    let mut p = plan(writes, ret, int_params.len());
    if ret == Ret::Int && !writes.iter().any(|r| r == "r3") && int_params.first() == Some(&0) && p.call.is_none() {
        p.ret_param = true;
        let w: BTreeSet<&str> = writes.iter().map(String::as_str).collect();
        let written = written(&p, ret, int_params.len());
        p.missing = writes.iter().filter(|r| !written.contains(r.as_str())).cloned().collect();
        p.extra = written.iter().filter(|r| !w.contains(r.as_str())).map(|s| s.to_string()).collect();
    }
    let mut s = header;
    if p.cr0 {
        // record forms come only from /O1 (the stub's own flags; the target keeps its own)
        s = s.lines().map(|l| if l.trim_start().starts_with("//") && l.contains("@flags") { l.replace("/O2", "/O1").replace("/Ox", "/O1") } else { l.to_string() }).collect::<Vec<_>>().join("\n") + "\n";
    }
    s.push_str("\n/* interface stub (ltcgif): writes ");
    s.push_str(&writes.join(" "));
    s.push_str(" */\n");
    let tag = callee.trim_start_matches("FUN_");
    s.push_str(&format!("static volatile struct {{ int i[24]; float f[24]; }} ltcgif_{tag};\n"));
    if let Some(j) = p.call {
        let mut args: Vec<String> = (0..j).map(|i| format!("int a{i}")).collect();
        for i in 0..p.fcall {
            args.push(format!("float b{i}"));
        }
        let args = if args.is_empty() { "void".to_string() } else { args.join(", ") };
        s.push_str(&format!("static __declspec(noinline) void ltcgif_h_{tag}({args})\n{{\n"));
        if j == 0 {
            s.push_str(&format!("    ltcgif_{tag}.i[23] = 0;\n"));
        }
        for i in 0..j {
            s.push_str(&format!("    ltcgif_{tag}.i[{}] = a{i};\n", 16 + i));
        }
        for i in 0..p.fcall {
            s.push_str(&format!("    ltcgif_{tag}.f[{}] = b{i};\n", 23 - i));
        }
        s.push_str("}\n");
    }
    let retv = match ret {
        Ret::Void => String::new(),
        Ret::Int if p.ret_param => format!(" ({})p0", decl.ret),
        Ret::Int => format!(" ({})0", decl.ret),
        Ret::Float => format!(" ({})ltcgif_{tag}.f[23]", decl.ret),
    };
    let params_text = if params.is_empty() { "void".to_string() } else { params.join(", ") };
    s.push_str(&format!("{} {}({})\n{{\n", decl.ret, callee, params_text));
    // the call first, the temporaries after it (not live across it)
    if let Some(j) = p.call {
        let mut args: Vec<String> = (0..j).map(|i| format!("{}", i + 1)).collect();
        for _ in 0..p.fcall {
            args.push("0.5f".into());
        }
        s.push_str(&format!("    ltcgif_h_{tag}({});\n", args.join(", ")));
    }
    s.push_str("    {\n");
    for i in 0..p.ints {
        s.push_str(&format!("    int t{i} = ltcgif_{tag}.i[{i}];\n"));
    }
    for i in 0..p.floats {
        s.push_str(&format!("    float u{i} = ltcgif_{tag}.f[{i}];\n"));
    }
    if p.cr6 {
        let cond = if p.ints > 0 {
            "t0 == 7".to_string()
        } else if let Some(&n) = int_params.first() {
            format!("(int)p{n} == 7")
        } else if p.floats > 0 {
            if p.floats > 1 { "u0 == u1".to_string() } else { format!("u0 == ltcgif_{tag}.f[22]") }
        } else {
            format!("ltcgif_{tag}.i[22] == 7")
        };
        s.push_str(&format!("    if ({cond}) return{retv};\n"));
    }
    if p.switch {
        let last = p.ints - 1;
        s.push_str("    switch (t0) {\n");
        for k in 0..8 {
            s.push_str(&format!("    case {k}: ltcgif_{tag}.i[{}] = t{last}; break;\n", 16 + k));
        }
        s.push_str("    }\n");
    }
    for i in 0..p.ints {
        if p.cr0 && i + 1 == p.ints {
            // the last temporary dead after its test: the record form writes it in place
            s.push_str(&format!("    {{ int d = t{i} & 0xff; if (d) ltcgif_{tag}.i[{}] = d; }}\n", 8 + i));
        } else {
            s.push_str(&format!("    ltcgif_{tag}.i[{}] = t{i};\n", 8 + i));
        }
    }
    for i in 0..p.floats {
        s.push_str(&format!("    ltcgif_{tag}.f[{}] = u{i};\n", 8 + i));
    }
    if p.ints == 0 && p.floats == 0 && p.call.is_none() && p.base && !p.cr6 {
        s.push_str(&format!("    ltcgif_{tag}.i[23] = 1;\n"));
    }
    if ret != Ret::Void {
        s.push_str(&format!("    return{retv};\n"));
    }
    s.push_str("    }\n}\n");
    Some((s, p))
}

/// The text before a source's first function definition: flags, includes, declarations.
fn header_any(text: &str) -> Option<String> {
    static RE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let re = RE.get_or_init(|| regex::Regex::new(r"(?m)^[^\s;{}#/][^;{}\n]*\b[A-Za-z_]\w*\s*\([^;{}]*\)\s*\n?\s*\{").unwrap());
    re.find(text).map(|m| text[..m.start()].to_string())
}

/// A stub for ``callee`` declared in one of ``texts`` (the first that declares it), with that text's header.
pub fn stub_from(texts: &[(String, String)], callee: &str, writes: &[String]) -> Option<(String, String, Plan)> {
    for (suffix, text) in texts {
        if declaration(text, callee).is_none() {
            continue;
        }
        let Some(header) = header_any(text) else { continue };
        // the header plus a definition placeholder, so stub_source's own header search finds it
        let probe = format!("{header}\nvoid ltcgif_target_(void)\n{{\n}}\n");
        if let Some((s, p)) = stub_source(&probe, "ltcgif_target_", callee, writes) {
            return Some((suffix.clone(), s, p));
        }
    }
    None
}

/// The members of a target's component when its callees need not be exact: the recorded sources of narrow
/// callees (descending into them), an interface stub for every other narrow callee reached, and the callees
/// retail keeps registers across though their interface is "all" (blocked: built as before, not judgeable).
#[derive(Debug, Default)]
pub struct Members {
    pub sources: Vec<std::path::PathBuf>,
    pub stubs: Vec<(i64, Vec<String>)>,
    pub blocked: Vec<i64>,
}

fn strings(v: Option<&serde_json::Value>) -> Vec<String> {
    v.and_then(|v| v.as_array()).map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default()
}

/// ``exact(callee)``: the recorded source of an exact callee whose file still matches its record.
pub fn members(
    rva: i64,
    interfaces: &serde_json::Value,
    exact: &dyn Fn(i64) -> Option<std::path::PathBuf>,
    asm: &std::collections::HashSet<i64>,
    blocked: &[i64],
) -> Members {
    let hex = |r: i64| format!("{:#x}", r);
    let mut m = Members { blocked: blocked.to_vec(), ..Default::default() };
    let mut seen: BTreeSet<i64> = BTreeSet::new();
    seen.insert(rva);
    let mut stack = vec![rva];
    while let Some(top) = stack.pop() {
        for callee in strings(interfaces.get(hex(top)).and_then(|e| e.get("calls"))) {
            let Ok(c) = i64::from_str_radix(callee.trim_start_matches("0x"), 16) else { continue };
            if !seen.insert(c) {
                continue;
            }
            if let Some(src) = exact(c) {
                if !m.sources.contains(&src) {
                    m.sources.push(src);
                }
                stack.push(c);
                continue;
            }
            let Some(entry) = interfaces.get(&callee) else { continue };
            let writes = entry.get("writes");
            if writes.and_then(|w| w.as_str()) == Some("all") || asm.contains(&c) {
                continue;
            }
            let ws = strings(writes);
            // every scalar volatile register (vector ones aside): as good as "all", the native stub outside
            if full_scalar(&ws) {
                continue;
            }
            m.stubs.push((c, ws));
        }
    }
    m
}

/// The va-named symbol of a function.
pub fn fun_name(rva: i64) -> String {
    format!("FUN_{:08x}", 0x8200_0000i64 + rva)
}

/// What `prepare` made: the component's sources (target first, stubs written under ``dir``), and the members.
pub struct Prepared {
    pub sources: Vec<std::path::PathBuf>,
    pub members: Members,
    /// (callee, plan) of the stubs written; callees whose stub could not be written
    pub plans: Vec<(i64, Plan)>,
    pub unstubbed: Vec<i64>,
    /// callees retail keeps registers across (facts.db); empty: every stub counts
    pub kept: BTreeSet<i64>,
    /// retail's caller has no vector instruction (facts.db functions.vector = 0): vector registers a stub
    /// cannot write do not count (LIFT_IFSTUB_STRICTV=1: they do)
    pub scalar_caller: bool,
}

impl Prepared {
    /// Every kept-across callee has a source or a stub that writes exactly retail's registers.
    pub fn judgeable(&self) -> bool {
        // every stub, kept-across callee or not: an approximate stub of a callee retail keeps nothing across still
        // moved the caller further (census A/B: 5 better, 15 worse of 34; all exact: 20 better, 6 worse of 42)
        let counts = |_c: &i64| true;
        self.members.blocked.is_empty()
            && self.unstubbed.iter().all(|c| !counts(c))
            && self.plans.iter().all(|(c, p)| !counts(c) || (self.irrelevant(&p.missing) && self.irrelevant(&p.extra)))
    }

    /// No register of ``regs`` matters to this caller.
    fn irrelevant(&self, regs: &[String]) -> bool {
        regs.iter().all(|r| self.scalar_caller && r.starts_with('v'))
    }

    pub fn summary(&self) -> serde_json::Value {
        let hex = |r: i64| format!("{:#x}", r);
        serde_json::json!({
            "stubs": self.plans.iter().map(|(c, p)| serde_json::json!({
                "callee": hex(*c), "missing": p.missing, "extra": p.extra})).collect::<Vec<_>>(),
            "unstubbed": self.unstubbed.iter().map(|c| hex(*c)).collect::<Vec<_>>(),
            "blocked": self.members.blocked.iter().map(|c| hex(*c)).collect::<Vec<_>>(),
            "judgeable": self.judgeable(),
            "scalar_caller": self.scalar_caller,
            "kept": self.kept.iter().map(|c| hex(*c)).collect::<Vec<_>>(),
        })
    }
}

/// The component of ``target`` (its text ``text``, suffix from its path) with stubs written into ``dir``.
pub fn prepare(
    rva: i64,
    target: &std::path::Path,
    text: &str,
    interfaces: &serde_json::Value,
    exact: &dyn Fn(i64) -> Option<std::path::PathBuf>,
    asm: &std::collections::HashSet<i64>,
    blocked: &[i64],
    dir: &std::path::Path,
    facts: Option<&std::path::Path>,
) -> Result<Prepared, String> {
    let mut members = members(rva, interfaces, exact, asm, blocked);
    if !enabled() {
        members.stubs.clear();
    }
    let suffix = |p: &std::path::Path| p.extension().map(|e| format!(".{}", e.to_string_lossy())).unwrap_or_else(|| ".c".into());
    let mut texts = vec![(suffix(target), text.to_string())];
    for s in &members.sources {
        if let Ok(t) = std::fs::read_to_string(s) {
            texts.push((suffix(s), t));
        }
    }
    let mut sources = vec![target.to_path_buf()];
    sources.extend(members.sources.iter().cloned());
    let mut plans = Vec::new();
    let mut unstubbed = Vec::new();
    std::fs::create_dir_all(dir).map_err(|e| format!("OSError: {e}"))?;
    for (c, writes) in &members.stubs {
        match stub_from(&texts, &fun_name(*c), writes) {
            Some((sfx, s, p)) => {
                let path = dir.join(format!("ifstub_{:x}{}", c, sfx));
                std::fs::write(&path, s).map_err(|e| format!("OSError: {e}"))?;
                // LIFT_IFSTUB_NATIVE=1 (a control): the same members and judgement, the callee left outside as a
                // native stub that writes every volatile register
                if !std::env::var_os("LIFT_IFSTUB_NATIVE").map_or(false, |v| !v.is_empty()) {
                    sources.push(path);
                }
                plans.push((*c, p));
            }
            None => unstubbed.push(*c),
        }
    }
    let kept = kept_callees(rva, facts);
    let strict = std::env::var_os("LIFT_IFSTUB_STRICTV").map_or(false, |v| !v.is_empty());
    let scalar_caller = !strict && facts_vector(rva, facts) == Some(0);
    Ok(Prepared { sources, members, plans, unstubbed, kept, scalar_caller })
}

/// Callees retail keeps registers across (facts.db calls.kept, or interfaces.json kept) whose interface is "all".
pub fn blocked_callees(rva: i64, interfaces: &serde_json::Value, facts: Option<&std::path::Path>) -> Vec<i64> {
    let mut kept: BTreeSet<i64> = BTreeSet::new();
    if let Some(db) = facts {
        if let Ok(conn) = rusqlite::Connection::open_with_flags(db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY) {
            if let Ok(mut st) = conn.prepare("SELECT callee FROM calls WHERE caller = ? AND kept != '' AND callee IS NOT NULL") {
                if let Ok(rows) = st.query_map([rva], |r| r.get::<_, i64>(0)) {
                    kept.extend(rows.flatten());
                }
            }
        }
    }
    let all = |c: i64| interfaces.get(format!("{:#x}", c)).and_then(|e| e.get("writes")).map_or(true, |w| w.as_str() == Some("all"));
    kept.into_iter().filter(|c| all(*c)).collect()
}

/// Whether retail keeps registers across a call of ``rva`` (facts.db or interfaces.json).
pub fn keeps(rva: i64, interfaces: &serde_json::Value, facts: Option<&std::path::Path>) -> bool {
    if interfaces.get(format!("{:#x}", rva)).and_then(|e| e.get("kept")).and_then(|k| k.as_object()).map_or(false, |k| !k.is_empty()) {
        return true;
    }
    if let Some(db) = facts {
        if let Ok(conn) = rusqlite::Connection::open_with_flags(db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY) {
            if let Ok(n) = conn.query_row("SELECT count(*) FROM calls WHERE caller = ? AND kept != ''", [rva], |r| r.get::<_, i64>(0)) {
                return n > 0;
            }
        }
    }
    false
}

/// The callees retail keeps registers across calls of in ``rva`` (facts.db calls.kept).
pub fn kept_callees(rva: i64, facts: Option<&std::path::Path>) -> BTreeSet<i64> {
    let mut kept = BTreeSet::new();
    if let Some(db) = facts {
        if let Ok(conn) = rusqlite::Connection::open_with_flags(db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY) {
            if let Ok(mut st) = conn.prepare("SELECT callee FROM calls WHERE caller = ? AND kept != '' AND callee IS NOT NULL") {
                if let Ok(rows) = st.query_map([rva], |r| r.get::<_, i64>(0)) {
                    kept.extend(rows.flatten());
                }
            }
        }
    }
    kept
}

/// ``writes`` holds every scalar volatile register (r0, r3-r12, f0-f13, cr0, cr1, cr6, cr7): to a caller the same as
/// "all" (bar values kept in vector registers), so the callee stays outside the component as a native stub.
pub fn full_scalar(writes: &[String]) -> bool {
    let w: BTreeSet<&str> = writes.iter().map(String::as_str).collect();
    let mut need: Vec<String> = vec!["r0".into(), "cr0".into(), "cr1".into(), "cr6".into(), "cr7".into()];
    need.extend((3..=12).map(|i| format!("r{i}")));
    need.extend((0..=13).map(|i| format!("f{i}")));
    need.iter().all(|r| w.contains(r.as_str()))
}

/// facts.db functions.vector of ``rva`` (vector instructions in retail's code).
pub fn facts_vector(rva: i64, facts: Option<&std::path::Path>) -> Option<i64> {
    let conn = rusqlite::Connection::open_with_flags(facts?, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY).ok()?;
    conn.query_row("SELECT vector FROM functions WHERE rva = ?", [rva], |r| r.get::<_, Option<i64>>(0)).ok().flatten()
}
