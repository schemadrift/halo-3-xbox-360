//! `metadata/matching/opaque-calls.tsv`: calls by real name that the strict build keeps opaque.
//!
//! Retail's code shows that some callers had no summary of a callee: every volatile register is taken as killed
//! across the call and memory the callee could reach is reloaded after it. The one device this compiler has for that
//! is symbol identity: a call to a name that no /GL object defines is compiled as a call to an unknown external,
//! and the linker joins the name to the placed function afterwards (`/ALTERNATENAME`, placed alternates). The source
//! used to spell such a call through an alias (`extern "C" FUN_82xxxxxx(...)`, a "symbol bridge"). With this table
//! the source calls the function by its real name and wpl, in strict mode only, rewrites exactly the listed call
//! sites in its compiled copy of the unit (`<work>/srcs/<name>`) to a generated alias `__wpl_opq_<rva>`:
//!
//! - `name(args)`, `ns::name(args)`                 -> `__wpl_opq_<rva>(args)`
//! - `EXPR.name(args)`                               -> `__wpl_opq_<rva>(&(EXPR), args)`
//! - `EXPR->name(args)`, `this->name(args)`          -> `__wpl_opq_<rva>((EXPR), args)`
//! - `name(args)`, `C::name(args)` inside a member of the callee's class C (implicit `this`)
//!                                                   -> `__wpl_opq_<rva>(this, args)`
//!
//! and declares the alias once per unit, above the first rewritten scope (above the outermost class when the scope
//! is defined inside a class body), from the callee's mangled name (`demangle::Func::c_prototype`, `this` explicit,
//! the struct/class/union/enum keywords dropped: the unit already declares those types under those names, or its
//! real-name call would not link). wpl resolves `__wpl_opq_<hex>` to that rva as it does `__wpl_icf_<hex>`; the sites
//! are not placed alternates (they are declared, not accidental) but are reported:
//! `opaque calls: N sites, M callees (opaque-calls.tsv)`. The tree's source and a port build see ordinary calls.
//!
//! The table (tab-separated, the header line `caller	callee	callee_symbol	reason`, `#` lines and blank lines
//! ignored), one row per (caller, callee):
//! - `caller`: the rva of the placed function whose body contains the call (`0x20cc50`), or, for a helper the
//!   compiler inlines into several functions (a `static __forceinline` function, or a method defined inside a class
//!   body), `UNIT:NAME` with the unit's tree path and the helper's name, qualified by its class or namespace where
//!   it has one (`tu/blamlibxbox/havok_component.cpp:hkRigidBody::getMass`). The scope is that one definition's body.
//! - `callee`: the callee's rva;
//! - `callee_symbol`: its mangled name, one of the names local/debugnames/retail-names.tsv (or the build) gives that rva;
//! - `reason`: free text, the evidence (required).
//!
//! Hard errors, each naming the row: a malformed line or header, a duplicate (caller, callee), an rva that is no
//! function, a symbol that is not the callee's, a caller whose retail code never branches to the callee (for a helper:
//! no function of its unit does), a scope whose definition is not found or is ambiguous, a row that finds no call in
//! its scope, a call shape v1 does not handle (below), and a rewritten unit that does not compile. A row whose caller
//! is not compiled in this build (a retail blob there) is inactive and counted as such.
//!
//! Not handled by v1 (each an error when a row needs it): a callee with a C name (no signature to declare the alias
//! from), constructors, destructors, operators and function templates, a callee that returns a class by value through
//! a hidden result pointer, a pointer-to-member parameter, a thunk; a call through a returned temporary
//! (`f().name()`), a template-argument call (`name<T>(...)`), a qualified call through an object (`p->Base::name()`),
//! a static member called through an object, an object expression behind a cast operator (`static_cast<T *>(p)->name()`)
//! or containing another rewritten call, a call written on a preprocessor line; calls produced by a macro's expansion
//! are not seen at all (the row then finds no call). C units (`.c`) are not handled. Default arguments are not
//! filled in (the rewritten call then does not compile). Only units are rewritten, never headers.
//!
//! WPL_OPAQUE_CALLS=FILE reads another table (an experiment); the default is `metadata/matching/opaque-calls.tsv`
//! under the root, and none when that file does not exist. The judge builds a `git archive` of the commit under
//! `env -i`, so it reads the committed table, or a candidate passed as `judge.sh --add
//! metadata/matching/opaque-calls.tsv=FILE`, never the variable. How to add a row: `docs/agents/OPAQUE-CALLS.md`.

use crate::demangle::{self, Symbol, Ty};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

pub const TABLE: &str = "metadata/matching/opaque-calls.tsv";
pub const HEADER: &str = "caller\tcallee\tcallee_symbol\treason";
pub const PREFIX: &str = "__wpl_opq_";

/// The generated alias of the function at ``rva``.
pub fn alias(rva: i64) -> String {
    format!("{PREFIX}{rva:x}")
}

/// The rva a generated alias names.
pub fn alias_rva(name: &str) -> Option<i64> {
    name.strip_prefix(PREFIX).and_then(|h| i64::from_str_radix(h, 16).ok())
}

#[derive(Clone, Debug, PartialEq)]
pub enum Caller {
    /// a placed function, by rva
    Function(i64),
    /// a helper defined in a unit: its tree path and its name (`C::name`, or a bare name at file scope)
    Helper { unit: String, name: String },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    /// the table's line number (1 is the header)
    pub line: usize,
    pub caller: Caller,
    pub callee: i64,
    pub symbol: String,
    pub reason: String,
}

impl Row {
    fn caller_text(&self) -> String {
        match &self.caller {
            Caller::Function(r) => format!("0x{r:x}"),
            Caller::Helper { unit, name } => format!("{unit}:{name}"),
        }
    }

    /// `opaque-calls.tsv:LINE (CALLER -> 0xCALLEE)`, how every error names its row
    pub fn label(&self) -> String {
        format!("opaque-calls.tsv:{} ({} -> 0x{:x})", self.line, self.caller_text(), self.callee)
    }
}

fn rva(field: &str) -> Option<i64> {
    let h = field.strip_prefix("0x")?;
    if h.is_empty() || !h.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    i64::from_str_radix(h, 16).ok()
}

fn is_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && (b[0].is_ascii_alphabetic() || b[0] == b'_') && b.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_')
}

/// The table's rows. Errors name the line: a wrong header, a line without exactly four fields, a caller that is
/// neither `0x<hex>` nor `UNIT.cpp:NAME`, a callee that is not `0x<hex>`, an empty symbol or reason, a duplicate.
pub fn parse(text: &str) -> Result<Vec<Row>, String> {
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, h)) if h.trim_end_matches('\r') == HEADER => {}
        Some((_, h)) => return Err(format!("opaque-calls.tsv:1: the header must be `{}`, not `{}`", HEADER.replace('\t', "<TAB>"), h.replace('\t', "<TAB>"))),
        None => return Err("opaque-calls.tsv: empty (it needs at least the header line)".into()),
    }
    let mut rows: Vec<Row> = Vec::new();
    let mut seen: HashMap<(String, i64), usize> = HashMap::new();
    for (i, l) in lines {
        let line = i + 1;
        let l = l.trim_end_matches('\r');
        if l.trim().is_empty() || l.starts_with('#') {
            continue;
        }
        let c: Vec<&str> = l.split('\t').collect();
        if c.len() != 4 {
            return Err(format!("opaque-calls.tsv:{line}: {} fields, wanted 4 tab-separated (caller, callee, callee_symbol, reason): `{l}`", c.len()));
        }
        let caller = if let Some(r) = rva(c[0]) {
            Caller::Function(r)
        } else if let Some((unit, name)) = c[0].split_once(".cpp:") {
            let unit = format!("{unit}.cpp");
            let parts: Vec<&str> = name.split("::").collect();
            if !unit.starts_with("tu/") || unit.contains("..") || !parts.iter().all(|p| is_ident(p)) {
                return Err(format!("opaque-calls.tsv:{line}: caller `{}`: a helper is `tu/LIB/OBJ.cpp:NAME` or `tu/LIB/OBJ.cpp:CLASS::NAME`", c[0]));
            }
            Caller::Helper { unit, name: name.to_string() }
        } else {
            return Err(format!("opaque-calls.tsv:{line}: caller `{}` is neither an rva (0x<hex>) nor a helper (tu/LIB/OBJ.cpp:NAME)", c[0]));
        };
        let Some(callee) = rva(c[1]) else {
            return Err(format!("opaque-calls.tsv:{line}: callee `{}` is not an rva (0x<hex>)", c[1]));
        };
        if c[2].trim().is_empty() || c[2].trim() != c[2] {
            return Err(format!("opaque-calls.tsv:{line}: callee_symbol `{}`: the callee's mangled name, no spaces", c[2]));
        }
        if c[3].trim().is_empty() {
            return Err(format!("opaque-calls.tsv:{line}: empty reason (cite the evidence)"));
        }
        let row = Row { line, caller, callee, symbol: c[2].to_string(), reason: c[3].to_string() };
        if let Some(first) = seen.insert((row.caller_text(), callee), line) {
            return Err(format!("{}: duplicate of line {first}", row.label()));
        }
        rows.push(row);
    }
    Ok(rows)
}

/// The table this build reads: WPL_OPAQUE_CALLS (relative to the root, or absolute), else `TABLE` under the root if
/// it exists. None: no table, and the build is exactly what it was without this module.
pub fn table_path(root: &Path) -> Option<PathBuf> {
    match std::env::var("WPL_OPAQUE_CALLS") {
        Ok(p) if !p.is_empty() => Some(root.join(p)),
        Ok(_) => None,
        Err(_) => Some(root.join(TABLE)).filter(|p| p.exists()),
    }
}

/// A callee as v1 rewrites calls to it.
#[derive(Clone, Debug)]
pub struct Callee {
    pub rva: i64,
    pub symbol: String,
    /// the identifier its calls spell
    pub ident: String,
    /// the innermost enclosing class or namespace (template arguments dropped), "" for a global
    pub owner: String,
    /// a non-static member: calls pass `this` first
    pub member: bool,
    pub is_static: bool,
    pub func: demangle::Func,
}

/// `a::b<x::y>::c` -> `c`; `c_static_string<256>` -> `c_static_string`
fn last_component(scope: &str) -> String {
    let mut plain = String::new();
    let mut depth = 0;
    for ch in scope.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => plain.push(ch),
            _ => {}
        }
    }
    plain.rsplit("::").next().unwrap_or("").trim().to_string()
}

fn has_member_pointer(t: &Ty) -> bool {
    match t {
        Ty::MemberPtr => true,
        Ty::Ptr { to, .. } | Ty::Array(_, to) | Ty::Cv(_, to) => has_member_pointer(to),
        Ty::FnPtr(s) => s.ret.as_ref().is_some_and(has_member_pointer) || s.params.iter().any(has_member_pointer),
        _ => false,
    }
}

/// The callee of ``row``, or why v1 cannot rewrite calls to it.
pub fn callee(row: &Row) -> Result<Callee, String> {
    let s = &row.symbol;
    let why = |w: &str| Err(format!("{}: callee {s}: {w}", row.label()));
    if !s.starts_with('?') {
        return why("a C name carries no signature to declare the alias from (not handled by v1)");
    }
    if s.starts_with("??$") {
        return why("a function template (not handled by v1)");
    }
    if s.starts_with("??") {
        return why("a constructor, destructor, operator or other special member (not handled by v1)");
    }
    let func = match demangle::parse(s) {
        Some(Ok(Symbol::Func(f))) => f,
        Some(Ok(_)) => return why("not a function"),
        Some(Err(e)) => return why(&format!("does not demangle ({e})")),
        None => return why("does not demangle"),
    };
    if func.thunk {
        return why("a thunk (not handled by v1)");
    }
    if func.sig.ret.as_ref().is_some_and(|t| demangle::class(t) == "agg") {
        return why("returns a class by value through a hidden result pointer (not handled by v1: the order of `this` and the result pointer is not settled)");
    }
    if func.sig.params.iter().chain(func.sig.ret.iter()).any(has_member_pointer) {
        return why("a pointer-to-member in its signature (not handled by v1)");
    }
    let ident = func.name.rsplit("::").next().unwrap_or("").to_string();
    if !is_ident(&ident) {
        return why(&format!("its name `{}` is not a plain identifier", func.name));
    }
    Ok(Callee {
        rva: row.callee,
        symbol: s.clone(),
        ident,
        owner: last_component(&func.scope),
        member: func.member && !func.is_static,
        is_static: func.is_static,
        func,
    })
}

/// `extern "C" <prototype>;`: the alias declared with the callee's signature (`this` explicit)
pub fn declaration(c: &Callee) -> String {
    let (proto, _) = c.func.c_prototype(&alias(c.rva));
    static TAG: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let tag = TAG.get_or_init(|| regex::Regex::new(r"\b(?:struct|class|union|enum)\s+").unwrap());
    format!("extern \"C\" {}; /* {}: wpl opaque-calls.tsv */\n", tag.replace_all(&proto, ""), c.symbol)
}

/// Whether retail's code of the function at ``from`` (``size`` bytes) branches (`b`/`bl`, relative) to ``to``.
/// ``pe`` is retail's mapped image (file offset = rva).
pub fn branches_to(pe: &[u8], from: i64, size: i64, to: i64) -> bool {
    (0..size / 4).any(|k| {
        let a = (from + 4 * k) as usize;
        let Some(w) = pe.get(a..a + 4) else { return false };
        let w = u32::from_be_bytes(w.try_into().unwrap());
        if w >> 26 != 18 || w & 2 != 0 {
            return false;
        }
        let d = (w & 0x03ff_fffc) as i64;
        a as i64 + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d } == to
    })
}

// ---------------------------------------------------------------------------------------------------------------
// the text: masked (comments blank, literal contents blank, same offsets), definitions, call sites

/// ``text`` with comments turned into spaces (newlines kept) and the contents of string and character literals into
/// spaces (the quotes kept): every byte at its offset, so positions found in the mask are the text's.
pub fn mask(text: &str) -> Vec<u8> {
    let t = text.as_bytes();
    let mut m = t.to_vec();
    let mut i = 0;
    while i < t.len() {
        match t[i] {
            b'/' if t.get(i + 1) == Some(&b'/') => {
                while i < t.len() && t[i] != b'\n' {
                    m[i] = b' ';
                    i += 1;
                }
            }
            b'/' if t.get(i + 1) == Some(&b'*') => {
                let start = i;
                i += 2;
                while i < t.len() && !(t[i] == b'*' && t.get(i + 1) == Some(&b'/')) {
                    i += 1;
                }
                i = (i + 2).min(t.len());
                for k in start..i {
                    if m[k] != b'\n' {
                        m[k] = b' ';
                    }
                }
            }
            q @ (b'"' | b'\'') => {
                i += 1;
                while i < t.len() && t[i] != q && t[i] != b'\n' {
                    if t[i] == b'\\' && i + 1 < t.len() {
                        m[i] = b' ';
                        i += 1;
                    }
                    m[i] = b' ';
                    i += 1;
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    m
}

fn ident_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

/// skip spaces backward from ``i`` (exclusive): the index just past the previous non-space byte
fn back_ws(m: &[u8], mut i: usize) -> usize {
    while i > 0 && m[i - 1].is_ascii_whitespace() {
        i -= 1;
    }
    i
}

fn fwd_ws(m: &[u8], mut i: usize) -> usize {
    while i < m.len() && m[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

/// the identifier ending at ``end`` (exclusive): its start
fn ident_start(m: &[u8], end: usize) -> Option<usize> {
    let mut s = end;
    while s > 0 && ident_byte(m[s - 1]) {
        s -= 1;
    }
    (s < end && !m[s].is_ascii_digit()).then_some(s)
}

/// the bracket opening the one that closes at ``close`` (`)` or `]` or `>`)
fn open_of(m: &[u8], close: usize) -> Option<usize> {
    let (o, c) = match m[close] {
        b')' => (b'(', b')'),
        b']' => (b'[', b']'),
        b'>' => (b'<', b'>'),
        _ => return None,
    };
    let mut depth = 0i32;
    let mut i = close + 1;
    while i > 0 {
        i -= 1;
        if m[i] == c {
            depth += 1;
        } else if m[i] == o {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// the bracket closing the one that opens at ``open``
fn close_of(m: &[u8], open: usize) -> Option<usize> {
    let (o, c) = match m[open] {
        b'(' => (b'(', b')'),
        b'{' => (b'{', b'}'),
        b'[' => (b'[', b']'),
        _ => return None,
    };
    let mut depth = 0i32;
    for (i, &b) in m.iter().enumerate().skip(open) {
        if b == o {
            depth += 1;
        } else if b == c {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn word(m: &[u8], s: usize, e: usize) -> &str {
    std::str::from_utf8(&m[s..e]).unwrap_or("")
}

const KEYWORDS: &[&str] = &[
    "if", "while", "for", "switch", "catch", "return", "sizeof", "__declspec", "__pragma", "else", "do", "case", "throw", "new", "delete", "typedef",
    "goto", "__alignof", "defined",
];

/// A function definition in a unit.
#[derive(Clone, Debug, PartialEq)]
pub struct Def {
    /// the identifier (a destructor `~C`, "" when the head was not read: an operator, a conversion)
    pub name: String,
    /// the innermost class or namespace it belongs to: its head's last qualifier (`C::f`), else the class or
    /// namespace whose body it is defined in; "" at file scope
    pub owner: String,
    /// its parameters (by top-level commas; `(void)` is none)
    pub params: usize,
    /// where its `{` and its `}` are
    pub open: usize,
    pub close: usize,
    /// the start of the line where a declaration may go above it: its own head, or, inside a class body, the head of
    /// the outermost enclosing class
    pub insert: usize,
}

#[derive(Clone, Debug)]
enum Ctx {
    /// a function body (its definition's index), and blocks inside one
    Body(usize),
    Block,
    /// a class, struct or union (its name, the start of its head line)
    Class(String, usize),
    Namespace(String),
    /// extern "C" blocks, enums, initializers
    Other,
}

/// The start of the line where the declaration that contains ``pos`` begins: lines above are part of it while they
/// are not blank and do not end a declaration (`;`, `{`, `}`), a preprocessor line or a label (`public:`); comment
/// lines directly above are kept with it.
fn head_line(t: &[u8], m: &[u8], pos: usize) -> usize {
    let mut start = t[..pos].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
    while start > 0 {
        let prev = t[..start - 1].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
        let original = word(t, prev, start - 1).trim();
        let code = word(m, prev, start - 1).trim();
        if original.is_empty() || code.starts_with('#') {
            break;
        }
        if !code.is_empty() && (code.ends_with(';') || code.ends_with('{') || code.ends_with('}') || (code.ends_with(':') && !code.ends_with("::"))) {
            break;
        }
        start = prev;
    }
    start
}

/// The parameter count of the list between ``open`` and ``close`` (the parentheses)
fn param_count(m: &[u8], open: usize, close: usize) -> usize {
    let inner = word(m, open + 1, close).trim();
    if inner.is_empty() || inner == "void" {
        return 0;
    }
    let mut depth = 0i32;
    let mut n = 1;
    for &b in &m[open + 1..close] {
        match b {
            b'(' | b'[' | b'<' | b'{' => depth += 1,
            b')' | b']' | b'>' | b'}' => depth -= 1,
            b',' if depth == 0 => n += 1,
            _ => {}
        }
    }
    n
}

/// Every function definition of a unit (``t`` the text, ``m`` its mask), outermost first.
pub fn definitions(t: &[u8], m: &[u8]) -> Vec<Def> {
    let mut defs: Vec<Def> = Vec::new();
    let mut stack: Vec<Ctx> = Vec::new();
    let mut i = 0;
    while i < m.len() {
        // (a preprocessor line: no braces counted)
        if (i == 0 || m[i - 1] == b'\n') && m[i..].iter().find(|&&b| b != b' ' && b != b'\t') == Some(&b'#') {
            while i < m.len() && m[i] != b'\n' {
                if m[i] == b'\\' && m.get(i + 1) == Some(&b'\n') {
                    i += 1;
                }
                i += 1;
            }
            continue;
        }
        match m[i] {
            b'{' => {
                let in_body = stack.iter().any(|c| matches!(c, Ctx::Body(_) | Ctx::Block));
                let ctx = if in_body { Ctx::Block } else { classify(t, m, i, &stack, &mut defs) };
                stack.push(ctx);
            }
            b'}' => {
                if let Some(Ctx::Body(d)) = stack.pop() {
                    defs[d].close = i;
                }
            }
            _ => {}
        }
        i += 1;
    }
    defs.retain(|d| d.close > d.open);
    defs
}

/// What the `{` at ``open`` (outside any function body) opens; a function body is added to ``defs``.
fn classify(t: &[u8], m: &[u8], open: usize, stack: &[Ctx], defs: &mut Vec<Def>) -> Ctx {
    // the head: back over `const`, `volatile`, `__restrict`, `throw(...)`
    let mut j = back_ws(m, open);
    loop {
        if j > 0 && m[j - 1] == b')' {
            let Some(o) = open_of(m, j - 1) else { return Ctx::Other };
            let k = back_ws(m, o);
            if let Some(s) = ident_start(m, k) {
                if word(m, s, k) == "throw" {
                    j = back_ws(m, s);
                    continue;
                }
            }
            break;
        }
        let Some(s) = ident_start(m, j) else { break };
        if matches!(word(m, s, j), "const" | "volatile" | "__restrict" | "override") {
            j = back_ws(m, s);
            continue;
        }
        break;
    }
    let enclosing_class = || stack.iter().rev().find_map(|c| match c {
        Ctx::Class(n, _) => Some(n.clone()),
        Ctx::Namespace(n) => Some(n.clone()),
        _ => None,
    });
    // the outermost class around this point that sits directly in a namespace or at file scope
    let outer_class_head = || {
        let mut head = None;
        for c in stack.iter().rev() {
            match c {
                Ctx::Class(_, h) => head = Some(*h),
                Ctx::Namespace(_) => break,
                _ => {}
            }
        }
        head
    };
    if j > 0 && m[j - 1] == b')' {
        let close = j - 1;
        let Some(po) = open_of(m, close) else { return Ctx::Other };
        let e = back_ws(m, po);
        let (name, mut q) = match ident_start(m, e) {
            Some(s) if !KEYWORDS.contains(&word(m, s, e)) => {
                let k = back_ws(m, s);
                if k > 0 && m[k - 1] == b'~' {
                    (format!("~{}", word(m, s, e)), k - 1)
                } else {
                    (word(m, s, e).to_string(), s)
                }
            }
            _ => (String::new(), e),
        };
        if word(m, back_ws(m, q).saturating_sub(8), back_ws(m, q)).ends_with("operator") {
            return push_def(defs, String::new(), String::new(), 0, open, head_line(t, m, q), outer_class_head());
        }
        // its qualifiers, `a::b<x>::`
        let mut quals: Vec<String> = Vec::new();
        loop {
            let k = back_ws(m, q);
            if k < 2 || &m[k - 2..k] != b"::" {
                break;
            }
            let mut k2 = back_ws(m, k - 2);
            if k2 > 0 && m[k2 - 1] == b'>' {
                match open_of(m, k2 - 1) {
                    Some(o) => k2 = back_ws(m, o),
                    None => break,
                }
            }
            match ident_start(m, k2) {
                Some(s) => {
                    quals.push(word(m, s, k2).to_string());
                    q = s;
                }
                None => {
                    q = k - 2;
                    break;
                }
            }
        }
        let owner = quals.first().cloned().or_else(enclosing_class).unwrap_or_default();
        let params = param_count(m, po, close);
        return push_def(defs, name, owner, params, open, head_line(t, m, q), outer_class_head());
    }
    // a class, struct, union or namespace
    let from = m[..open].iter().rposition(|&b| matches!(b, b';' | b'{' | b'}')).map_or(0, |p| p + 1);
    let head = word(m, from, open);
    static CLASS: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    static NAMESPACE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let class = CLASS.get_or_init(|| regex::Regex::new(r"\b(class|struct|union)\b(?:\s+__declspec\s*\([^)]*\))?(?:\s+([A-Za-z_]\w*))?").unwrap());
    let namespace = NAMESPACE.get_or_init(|| regex::Regex::new(r"\bnamespace\b(?:\s+([A-Za-z_]\w*))?\s*$").unwrap());
    if let Some(c) = namespace.captures(head) {
        return Ctx::Namespace(c.get(1).map_or(String::new(), |n| n.as_str().to_string()));
    }
    if head.contains('=') || head.contains("enum") {
        return Ctx::Other;
    }
    // (the last class keyword names it: `template <class T> struct c_x`; the first starts its head)
    if let (Some(first), Some(last)) = (class.find(head), class.captures_iter(head).last()) {
        let at = from + first.start();
        return Ctx::Class(last.get(2).map_or(String::new(), |n| n.as_str().to_string()), head_line(t, m, at));
    }
    Ctx::Other
}

fn push_def(defs: &mut Vec<Def>, name: String, owner: String, params: usize, open: usize, head: usize, class_head: Option<usize>) -> Ctx {
    defs.push(Def { name, owner, params, open, close: 0, insert: class_head.unwrap_or(head) });
    Ctx::Body(defs.len() - 1)
}

/// How a scope is named: (identifier, owner, parameter count when known)
#[derive(Clone, Debug, PartialEq)]
pub struct Key {
    pub ident: String,
    pub owner: String,
    pub params: Option<usize>,
}

/// The keys of a function wpl knows by ``names`` (mangled or C names, the `FUN_` name among them)
pub fn keys(names: &[String]) -> Vec<Key> {
    let mut out: Vec<Key> = Vec::new();
    for n in names {
        let k = match demangle::parse(n) {
            Some(Ok(Symbol::Func(f))) => {
                let ident = f.name.rsplit("::").next().unwrap_or("").to_string();
                // (a constructor or destructor: the class's name, `~` for the destructor)
                let ident = if n.starts_with("??0") { last_component(&f.scope) } else if n.starts_with("??1") { format!("~{}", last_component(&f.scope)) } else { ident };
                Key { ident, owner: last_component(&f.scope), params: Some(f.sig.params.len() + f.sig.varargs as usize) }
            }
            Some(_) => continue,
            None => Key { ident: n.clone(), owner: String::new(), params: None },
        };
        if !k.ident.is_empty() && !out.contains(&k) {
            out.push(k);
        }
    }
    out
}

/// The one definition ``keys`` name: an error when none or several do.
pub fn find_scope<'a>(defs: &'a [Def], keys: &[Key], t: &[u8]) -> Result<&'a Def, String> {
    let line = |at: usize| t[..at].iter().filter(|&&b| b == b'\n').count() + 1;
    let mut found: Vec<&Def> = Vec::new();
    for d in defs {
        if keys.iter().any(|k| k.ident == d.name && k.owner == d.owner && k.params.is_none_or(|n| n == d.params)) && !found.iter().any(|f| f.open == d.open) {
            found.push(d);
        }
    }
    match found.len() {
        1 => Ok(found[0]),
        0 => Err(format!("no definition of {} found", keys.iter().map(|k| if k.owner.is_empty() { k.ident.clone() } else { format!("{}::{}", k.owner, k.ident) }).collect::<Vec<_>>().join(" / "))),
        _ => Err(format!("{} definitions match (lines {}): ambiguous", found.len(), found.iter().map(|d| line(d.open).to_string()).collect::<Vec<_>>().join(", "))),
    }
}

/// One text edit: replace ``start..end`` by ``with``.
#[derive(Clone, Debug, PartialEq)]
pub struct Edit {
    pub start: usize,
    pub end: usize,
    pub with: String,
}

/// The start of the postfix expression that ends at ``end`` (exclusive; the `.` or `->` follows): identifiers,
/// `::`, `.`, `->`, calls and subscripts, parenthesized expressions. Err: a shape v1 does not read.
pub fn postfix_start(m: &[u8], end: usize) -> Result<usize, String> {
    let mut i = back_ws(m, end);
    loop {
        // a primary or postfix operand ends at i
        if i == 0 {
            return Err("no object expression".into());
        }
        match m[i - 1] {
            b')' | b']' => {
                let o = open_of(m, i - 1).ok_or("unbalanced brackets in the object expression")?;
                let k = back_ws(m, o);
                if k > 0 && m[k - 1] == b'>' && !(k > 1 && m[k - 2] == b'-') {
                    return Err("a template or cast operator before the object expression (static_cast<T *>(p)->f()): not handled by v1".into());
                }
                let before = if k > 0 { m[k - 1] } else { b' ' };
                if ident_byte(before) {
                    // a call or a subscript of a name (or a keyword: the group is a primary of its own)
                    let s = ident_start(m, k).ok_or("no object expression")?;
                    if KEYWORDS.contains(&word(m, s, k)) {
                        return Ok(o);
                    }
                    i = s;
                } else if before == b']' || (before == b')' && m[i - 1] == b']') {
                    // `a[i](x)`, `a[1][2]`, `f(x)[2]`: the expression goes on
                    i = k;
                    continue;
                } else {
                    // a parenthesized primary (after a cast's parentheses, `(T *)(p)`, the cast is not part of it)
                    return Ok(o);
                }
            }
            c if ident_byte(c) => {
                let s = ident_start(m, i).ok_or("no object expression")?;
                if KEYWORDS.contains(&word(m, s, i)) {
                    return Err(format!("`{}` before the member call", word(m, s, i)));
                }
                i = s;
            }
            _ => return Err("no object expression".into()),
        }
        // after an identifier: `::`, `.` or `->` continue the expression
        let k = back_ws(m, i);
        if k >= 2 && &m[k - 2..k] == b"::" {
            let k2 = back_ws(m, k - 2);
            if k2 > 0 && m[k2 - 1] == b'>' {
                return Err("template arguments in the object expression: not handled by v1".into());
            }
            if k2 > 0 && ident_byte(m[k2 - 1]) {
                i = k2;
                continue;
            }
            return Ok(k - 2);
        }
        if k >= 2 && &m[k - 2..k] == b"->" {
            i = back_ws(m, k - 2);
            continue;
        }
        if k >= 1 && m[k - 1] == b'.' && !(k >= 2 && m[k - 2] == b'.') {
            i = back_ws(m, k - 1);
            continue;
        }
        return Ok(i);
    }
}

/// Whether ``at`` is on a preprocessor line
fn on_directive(t: &[u8], at: usize) -> bool {
    let mut start = t[..at].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
    loop {
        if word(t, start, at).trim_start().starts_with('#') {
            return true;
        }
        // (a continued line)
        if start >= 2 && t[start - 2] == b'\\' {
            start = t[..start - 1].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
            continue;
        }
        return false;
    }
}

/// The edits that turn every call of ``c`` inside ``scope`` into a call of its alias. ``t``/``m``: the unit and its
/// mask. Calls to other functions that share the identifier (another class's member, a free function of that name
/// beside a member callee) are left alone; a shape v1 does not handle is an error.
pub fn call_edits(t: &[u8], m: &[u8], scope: &Def, c: &Callee) -> Result<Vec<Edit>, String> {
    let line = |at: usize| t[..at].iter().filter(|&&b| b == b'\n').count() + 1;
    let id = c.ident.as_bytes();
    let name = alias(c.rva);
    let mut edits: Vec<Edit> = Vec::new();
    let mut i = scope.open + 1;
    while i + id.len() <= scope.close {
        if &m[i..i + id.len()] != id || (i > 0 && ident_byte(m[i - 1])) || m.get(i + id.len()).is_some_and(|&b| ident_byte(b)) {
            i += 1;
            continue;
        }
        let (s, e) = (i, i + id.len());
        i = e;
        let after = fwd_ws(m, e);
        let here = |w: &str| format!("line {}: `{}`: {w}", line(s), word(t, s, after.min(t.len())).trim());
        if m.get(after) == Some(&b'<') {
            return Err(here("a call with template arguments (not handled by v1)"));
        }
        if m.get(after) != Some(&b'(') {
            continue;
        }
        let b = back_ws(m, s);
        if b > 0 && m[b - 1] == b'~' {
            continue;
        }
        if on_directive(t, s) {
            return Err(here("a call on a preprocessor line (not handled by v1)"));
        }
        let paren = after;
        let close = close_of(m, paren).ok_or_else(|| here("unbalanced parentheses"))?;
        let empty = fwd_ws(m, paren + 1) == close;
        let first = |obj: String| if empty { format!("{name}({obj}") } else { format!("{name}({obj}, ") };
        let implicit = c.member && scope.owner == c.owner;
        if b >= 2 && &m[b - 2..b] == b"::" {
            // a qualified name: `q::name(`
            let mut q = b - 2;
            let mut quals: Vec<String> = Vec::new();
            loop {
                let k = back_ws(m, q);
                if k > 0 && m[k - 1] == b'>' {
                    return Err(here("template arguments in the qualifier (not handled by v1)"));
                }
                // (`return ::f(`: a keyword is no qualifier)
                match ident_start(m, k).filter(|&st| !KEYWORDS.contains(&word(m, st, k))) {
                    Some(st) => {
                        quals.push(word(m, st, k).to_string());
                        let k2 = back_ws(m, st);
                        if k2 >= 2 && &m[k2 - 2..k2] == b"::" {
                            q = k2 - 2;
                            continue;
                        }
                        q = st;
                    }
                    None => {}
                }
                break;
            }
            let before = back_ws(m, q);
            if before >= 1 && (m[before - 1] == b'.' || (before >= 2 && &m[before - 2..before] == b"->")) {
                return Err(here("a qualified member call through an object (p->Base::f()) (not handled by v1)"));
            }
            // (`::name(`: the global one)
            let qual = quals.first().cloned().unwrap_or_default();
            if qual != c.owner {
                continue;
            }
            if c.member {
                if !implicit {
                    return Err(here(&format!("a qualified call to the member outside a member of {}", c.owner)));
                }
                edits.push(Edit { start: q, end: paren + 1, with: first("this".into()) });
            } else {
                edits.push(Edit { start: q, end: e, with: name.clone() });
            }
            continue;
        }
        let arrow = b >= 2 && &m[b - 2..b] == b"->";
        let dot = !arrow && b >= 1 && m[b - 1] == b'.' && !(b >= 2 && m[b - 2] == b'.');
        if arrow || dot {
            if c.is_static {
                return Err(here("a static member called through an object (not handled by v1)"));
            }
            if !c.member {
                continue;
            }
            let op = if arrow { b - 2 } else { b - 1 };
            let start = postfix_start(m, op).map_err(|w| here(&w))?;
            let object = word(t, start, back_ws(m, op)).to_string();
            if dot {
                let oe = back_ws(m, op);
                if m[oe - 1] == b')' {
                    let o = open_of(m, oe - 1).unwrap_or(oe - 1);
                    let k = back_ws(m, o);
                    if k > start && ident_byte(m[k - 1]) {
                        return Err(here("a member call on a returned temporary (f().g()) (not handled by v1)"));
                    }
                }
            }
            let obj = if arrow { format!("({object})") } else { format!("&({object})") };
            edits.push(Edit { start, end: paren + 1, with: first(obj) });
            continue;
        }
        // a plain `name(`
        if c.member {
            if implicit {
                edits.push(Edit { start: s, end: paren + 1, with: first("this".into()) });
            }
            continue;
        }
        if c.is_static && scope.owner != c.owner {
            continue;
        }
        edits.push(Edit { start: s, end: e, with: name.clone() });
    }
    Ok(edits)
}

// ---------------------------------------------------------------------------------------------------------------
// the plan: the table checked against the program, applied unit by unit

/// What wpl knows of the program.
pub struct Program<'a> {
    pub root: &'a Path,
    /// retail's mapped image
    pub pe: &'a [u8],
    /// rva -> size of every retail function
    pub extents: &'a HashMap<i64, i64>,
    /// the compiled functions: rva -> its source (as wpl names it)
    pub sources: HashMap<i64, String>,
    /// every name wpl knows for an rva (retail's names and aliases, the record's symbol, a directive's name, FUN_)
    pub names: HashMap<i64, Vec<String>>,
}

/// One row checked against the program.
struct Active {
    row: Row,
    callee: Callee,
    source: String,
    keys: Vec<Key>,
    sites: usize,
}

pub struct Plan {
    pub path: PathBuf,
    rows: Vec<Active>,
    /// rows whose caller is not compiled in this build
    pub inactive: usize,
    /// the sources rewritten, with their sites
    pub rewritten: BTreeMap<String, usize>,
}

fn canonical(root: &Path, p: &str) -> PathBuf {
    let p = root.join(p);
    std::fs::canonicalize(&p).unwrap_or(p)
}

impl Plan {
    /// The table at ``path`` checked against ``program``: every row's rvas, symbol, retail call and callee shape.
    pub fn new(path: PathBuf, text: &str, program: &Program) -> Result<Plan, String> {
        let rows = parse(text)?;
        let retail = retail_names(program.root);
        let by_canonical: HashMap<PathBuf, &String> = program.sources.values().map(|s| (canonical(program.root, s), s)).collect();
        let mut active = Vec::new();
        let mut inactive = 0;
        for row in rows {
            let Some(&size_callee) = program.extents.get(&row.callee) else {
                return Err(format!("{}: callee 0x{:x} is not a retail function (local/bfb/extents.json)", row.label(), row.callee));
            };
            let _ = size_callee;
            let known: HashSet<&str> = retail.get(&row.callee).into_iter().flatten().map(String::as_str).chain(program.names.get(&row.callee).into_iter().flatten().map(String::as_str)).collect();
            if !known.contains(row.symbol.as_str()) {
                let mut k: Vec<&&str> = known.iter().filter(|n| n.starts_with('?')).collect();
                k.sort();
                return Err(format!("{}: {} is not a name of 0x{:x} (its names: {})", row.label(), row.symbol, row.callee, if k.is_empty() { "none mangled".to_string() } else { k.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(", ") }));
            }
            let c = callee(&row)?;
            let (source, keys) = match &row.caller {
                Caller::Function(r) => {
                    let Some(&size) = program.extents.get(r) else {
                        return Err(format!("{}: caller 0x{r:x} is not a retail function (local/bfb/extents.json)", row.label()));
                    };
                    if !branches_to(program.pe, *r, size, row.callee) {
                        return Err(format!("{}: retail's 0x{r:x} never calls 0x{:x} (no b/bl to it in its {size} bytes)", row.label(), row.callee));
                    }
                    let Some(s) = program.sources.get(r) else {
                        inactive += 1;
                        continue;
                    };
                    let mut names = program.names.get(r).cloned().unwrap_or_default();
                    names.extend(retail.get(r).into_iter().flatten().cloned());
                    names.push(format!("FUN_{:08x}", r + 0x8200_0000));
                    (s.clone(), keys(&names))
                }
                Caller::Helper { unit, name } => {
                    let Some(s) = by_canonical.get(&canonical(program.root, unit)) else {
                        if !program.root.join(unit).exists() {
                            return Err(format!("{}: no unit {unit}", row.label()));
                        }
                        inactive += 1;
                        continue;
                    };
                    let calls = program.sources.iter().any(|(r, src)| src == *s && program.extents.get(r).is_some_and(|&n| branches_to(program.pe, *r, n, row.callee)));
                    if !calls {
                        return Err(format!("{}: no function of {unit} calls 0x{:x} in retail", row.label(), row.callee));
                    }
                    let (owner, ident) = name.rsplit_once("::").map_or((String::new(), name.clone()), |(o, i)| (last_component(o), i.to_string()));
                    ((*s).clone(), vec![Key { ident, owner, params: None }])
                }
            };
            if source.ends_with(".c") {
                return Err(format!("{}: {source} is a C unit (not handled by v1)", row.label()));
            }
            active.push(Active { row, callee: c, source, keys, sites: 0 });
        }
        Ok(Plan { path, rows: active, inactive, rewritten: BTreeMap::new() })
    }

    /// The table at the default place (or WPL_OPAQUE_CALLS) checked against ``program``; None when there is none.
    pub fn load(program: &Program) -> Result<Option<Plan>, String> {
        let Some(path) = table_path(program.root) else { return Ok(None) };
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Plan::new(path, &text, program).map(Some)
    }

    /// ``text`` (the compiled copy of ``source``) with the table's call sites rewritten and the aliases declared;
    /// ``text`` itself when no row's scope is in it.
    pub fn apply(&mut self, source: &str, text: &str) -> Result<String, String> {
        let mine: Vec<usize> = (0..self.rows.len()).filter(|&k| self.rows[k].source == source).collect();
        if mine.is_empty() {
            return Ok(text.to_string());
        }
        let t = text.as_bytes();
        let m = mask(text);
        let defs = definitions(t, &m);
        let mut edits: Vec<(Edit, usize)> = Vec::new();
        // the first place each callee is used: its declaration goes there
        let mut decl_at: BTreeMap<i64, usize> = BTreeMap::new();
        for &k in &mine {
            let a = &self.rows[k];
            let scope = find_scope(&defs, &a.keys, t).map_err(|e| format!("{}: in {source}: {e}", a.row.label()))?;
            let found = call_edits(t, &m, scope, &a.callee).map_err(|e| format!("{}: in {source}: {e}", a.row.label()))?;
            if found.is_empty() {
                return Err(format!("{}: in {source}: no call to {} in the scope (line {}): a stale row, or a call v1 does not see (a macro's expansion)", a.row.label(), a.callee.ident, t[..scope.open].iter().filter(|&&b| b == b'\n').count() + 1));
            }
            let e = decl_at.entry(a.callee.rva).or_insert(scope.insert);
            *e = (*e).min(scope.insert);
            self.rows[k].sites = found.len();
            edits.extend(found.into_iter().map(|f| (f, k)));
        }
        edits.sort_by_key(|(e, _)| (e.start, e.end));
        for w in edits.windows(2) {
            if w[1].0.start < w[0].0.end {
                return Err(format!("{} and {}: in {source}: two rewritten calls overlap (a call inside another's object expression): not handled by v1", self.rows[w[0].1].row.label(), self.rows[w[1].1].row.label()));
            }
        }
        let mut inserts: BTreeMap<usize, String> = BTreeMap::new();
        for (rva, at) in &decl_at {
            let c = &self.rows.iter().find(|a| a.callee.rva == *rva).unwrap().callee;
            inserts.entry(*at).or_default().push_str(&declaration(c));
        }
        let mut all: Vec<Edit> = edits.into_iter().map(|(e, _)| e).collect();
        all.extend(inserts.into_iter().map(|(at, with)| Edit { start: at, end: at, with }));
        // (an insertion at a line start never falls inside a call's edit: those are inside bodies)
        all.sort_by_key(|e| (e.start, e.end));
        let mut out = String::with_capacity(text.len() + 256);
        let mut at = 0;
        for e in &all {
            out.push_str(&text[at..e.start]);
            out.push_str(&e.with);
            at = e.end;
        }
        out.push_str(&text[at..]);
        *self.rewritten.entry(source.to_string()).or_default() += mine.iter().map(|&k| self.rows[k].sites).sum::<usize>();
        Ok(out)
    }

    /// An error for each active row no source applied (its unit was not prepared).
    pub fn check_applied(&self) -> Result<(), String> {
        match self.rows.iter().find(|a| a.sites == 0) {
            Some(a) => Err(format!("{}: its scope's unit {} was not rewritten", a.row.label(), a.source)),
            None => Ok(()),
        }
    }

    pub fn sites(&self) -> usize {
        self.rows.iter().map(|a| a.sites).sum()
    }

    pub fn callees(&self) -> usize {
        self.rows.iter().filter(|a| a.sites > 0).map(|a| a.callee.rva).collect::<BTreeSet<_>>().len()
    }

    /// `opaque calls: N sites, M callees (opaque-calls.tsv)`, printed beside the placed alternates
    pub fn summary(&self) -> String {
        let inactive = if self.inactive > 0 { format!("; {} rows inactive: caller not compiled", self.inactive) } else { String::new() };
        format!("opaque calls: {} sites, {} callees (opaque-calls.tsv{inactive})", self.sites(), self.callees())
    }

    /// The applied rows as a table (caller, callee, callee_symbol, unit, sites) for the build's report directory
    pub fn report(&self) -> String {
        let mut out = String::from("caller\tcallee\tcallee_symbol\tunit\tsites\n");
        for a in &self.rows {
            out.push_str(&format!("{}\t0x{:x}\t{}\t{}\t{}\n", a.row.caller_text(), a.callee.rva, a.callee.symbol, a.source, a.sites));
        }
        out
    }
}

/// local/debugnames/retail-names.tsv: rva -> its names and aliases
fn retail_names(root: &Path) -> HashMap<i64, Vec<String>> {
    let mut out: HashMap<i64, Vec<String>> = HashMap::new();
    for l in std::fs::read_to_string(root.join("local/debugnames/retail-names.tsv")).unwrap_or_default().lines().skip(1) {
        let c: Vec<&str> = l.split('\t').collect();
        let Some(r) = c.first().and_then(|r| rva(r)) else { continue };
        let names = c.get(6).into_iter().copied().chain(c.get(10).into_iter().flat_map(|a| a.split(['|', ',', ' '])));
        out.entry(r).or_default().extend(names.filter(|n| !n.is_empty() && *n != "-").map(String::from));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(caller: Caller, callee: i64, symbol: &str) -> Row {
        Row { line: 2, caller, callee, symbol: symbol.into(), reason: "test".into() }
    }

    /// the text with every call of the callee in the named scope rewritten (the declaration not inserted)
    fn rewrite(text: &str, keys: &[Key], symbol: &str) -> Result<String, String> {
        let c = callee(&row(Caller::Function(0x1000), 0x64c0f8, symbol))?;
        let t = text.as_bytes();
        let m = mask(text);
        let defs = definitions(t, &m);
        let scope = find_scope(&defs, keys, t)?;
        let mut edits = call_edits(t, &m, scope, &c)?;
        edits.sort_by_key(|e| e.start);
        let mut out = String::new();
        let mut at = 0;
        for e in &edits {
            out.push_str(&text[at..e.start]);
            out.push_str(&e.with);
            at = e.end;
        }
        out.push_str(&text[at..]);
        Ok(out)
    }

    fn key(ident: &str, owner: &str) -> Vec<Key> {
        vec![Key { ident: ident.into(), owner: owner.into(), params: None }]
    }

    #[test]
    fn table() {
        let t = "caller\tcallee\tcallee_symbol\treason\n# a comment\n\n0x20cc50\t0x207890\t?game_engine_get_player_place@@YAJJ@Z\tjudge run\ntu/a/b.cpp:hkRigidBody::getMass\t0x64c0f8\t?getMass@hkMotion@@QBAMXZ\tpilot\n";
        let rows = parse(t).unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0].caller, Caller::Function(0x20cc50));
        assert_eq!(rows[0].line, 4);
        assert_eq!(rows[1].caller, Caller::Helper { unit: "tu/a/b.cpp".into(), name: "hkRigidBody::getMass".into() });
        assert!(parse("").unwrap_err().contains("empty"));
        assert!(parse("rva\tcallee\n").unwrap_err().contains(":1: the header"));
        let h = "caller\tcallee\tcallee_symbol\treason\n";
        assert!(parse(&format!("{h}0x1\t0x2\t?f@@YAXXZ\n")).unwrap_err().contains(":2: 3 fields"));
        assert!(parse(&format!("{h}0x1\t0x2\t?f@@YAXXZ\tr\textra\n")).unwrap_err().contains("5 fields"));
        assert!(parse(&format!("{h}f\t0x2\t?f@@YAXXZ\tr\n")).unwrap_err().contains("caller `f`"));
        assert!(parse(&format!("{h}0x1g\t0x2\t?f@@YAXXZ\tr\n")).unwrap_err().contains("caller `0x1g`"));
        assert!(parse(&format!("{h}src/x.cpp:f\t0x2\t?f@@YAXXZ\tr\n")).unwrap_err().contains("a helper is"));
        assert!(parse(&format!("{h}0x1\t2\t?f@@YAXXZ\tr\n")).unwrap_err().contains("callee `2`"));
        assert!(parse(&format!("{h}0x1\t0x2\t\tr\n")).unwrap_err().contains("callee_symbol"));
        assert!(parse(&format!("{h}0x1\t0x2\t?f@@YAXXZ\t \n")).unwrap_err().contains("empty reason"));
        let dup = parse(&format!("{h}0x1\t0x2\t?f@@YAXXZ\tr\n0x1\t0x2\t?f@@YAXXZ\tagain\n")).unwrap_err();
        assert!(dup.contains("opaque-calls.tsv:3 (0x1 -> 0x2): duplicate of line 2"), "{dup}");
        // (one caller, two callees; one callee, two callers: not duplicates)
        assert_eq!(parse(&format!("{h}0x1\t0x2\t?f@@YAXXZ\tr\n0x1\t0x3\t?g@@YAXXZ\tr\n0x4\t0x2\t?f@@YAXXZ\tr\n")).unwrap().len(), 3);
    }

    #[test]
    fn callees() {
        let c = |s: &str| callee(&row(Caller::Function(1), 2, s));
        let m = c("?get_session_status@c_session_tracker@@QAAXJPAUs_network_session_tracker_session_status@@@Z").unwrap();
        assert!(m.member && m.ident == "get_session_status" && m.owner == "c_session_tracker");
        assert_eq!(declaration(&m), "extern \"C\" void __wpl_opq_2(c_session_tracker *this_, long, s_network_session_tracker_session_status *); /* ?get_session_status@c_session_tracker@@QAAXJPAUs_network_session_tracker_session_status@@@Z: wpl opaque-calls.tsv */\n");
        let k = c("?getMass@hkMotion@@QBAMXZ").unwrap();
        assert!(declaration(&k).starts_with("extern \"C\" float __wpl_opq_2(const hkMotion *this_);"));
        let f = c("?wait_for_single_object_internal@@YA_NPAXK@Z").unwrap();
        assert!(!f.member && f.owner.is_empty());
        assert!(declaration(&f).starts_with("extern \"C\" bool __wpl_opq_2(void *, unsigned long);"));
        let t = c("?print@?$c_static_string@$0BAA@@@QAAPBDPBDZZ").unwrap();
        assert!(t.member && t.owner == "c_static_string" && t.ident == "print");
        assert!(c("FUN_82000000").unwrap_err().contains("C name"));
        assert!(c("??0c_foo@@QAA@XZ").unwrap_err().contains("constructor"));
        assert!(c("??$f@H@@YAXH@Z").unwrap_err().contains("template"));
        assert!(c("?isOk@hkQsTransform@@QBA?AVhkBool@@XZ").unwrap_err().contains("hidden result pointer"));
    }

    #[test]
    fn scopes() {
        let text = "struct A {\n    int f(int x) { return x; }\n    void g();\n};\n// @address 0x10 ?g@A@@QAAXXZ\nvoid A::g()\n{\n    f(1);\n}\nstatic __forceinline long\nhelper(long a, long b)\n{\n    return a;\n}\nnamespace n {\nvoid h(void) { }\n}\nlong helper(long a) { return a; }\n";
        let m = mask(text);
        let defs = definitions(text.as_bytes(), &m);
        let names: Vec<(String, String, usize)> = defs.iter().map(|d| (d.name.clone(), d.owner.clone(), d.params)).collect();
        assert_eq!(names, vec![("f".into(), "A".into(), 1), ("g".into(), "A".into(), 0), ("helper".into(), "".into(), 2), ("h".into(), "n".into(), 0), ("helper".into(), "".into(), 1)]);
        // (in a class body: above the class; else above the head with its comments)
        assert_eq!(defs[0].insert, 0);
        assert_eq!(&text[defs[1].insert..defs[1].insert + 11], "// @address");
        assert_eq!(&text[defs[2].insert..defs[2].insert + 6], "static");
        let t = text.as_bytes();
        assert!(find_scope(&defs, &key("helper", ""), t).unwrap_err().contains("ambiguous"));
        let two = vec![Key { ident: "helper".into(), owner: "".into(), params: Some(2) }];
        assert_eq!(find_scope(&defs, &two, t).unwrap().params, 2);
        assert!(find_scope(&defs, &key("g", "B"), t).unwrap_err().contains("no definition of B::g"));
        let k = keys(&["?g@A@@QAAXXZ".into(), "FUN_82000010".into()]);
        assert_eq!(find_scope(&defs, &k, t).unwrap().name, "g");
    }

    #[test]
    fn rewrites() {
        let mass = "?getMass@hkMotion@@QBAMXZ";
        // member calls through `->`, `.`, a call result, `this`, implicit this; other classes' `getMass` and comments
        // and strings left alone
        let text = "float f(hkMotion *motion, hkMotion &m, hkRigidBody *body)\n{\n    // motion->getMass()\n    const char *s = \"x.getMass()\";\n    if (motion->getMass() > 1.0f)\n        return motion -> getMass();\n    float a = m.getMass() + ((hkMotion *)body)->getMass() + rb[2].m_motion.getMass();\n    return getRigidMotion()->getMass() + a;\n}\n";
        let out = rewrite(text, &key("f", ""), mass).unwrap();
        assert!(out.contains("if (__wpl_opq_64c0f8((motion)) > 1.0f)"), "{out}");
        assert!(out.contains("return __wpl_opq_64c0f8((motion));"), "{out}");
        assert!(out.contains("float a = __wpl_opq_64c0f8(&(m)) + __wpl_opq_64c0f8((((hkMotion *)body))) + __wpl_opq_64c0f8(&(rb[2].m_motion));"), "{out}");
        assert!(out.contains("return __wpl_opq_64c0f8((getRigidMotion())) + a;"), "{out}");
        assert!(out.contains("// motion->getMass()") && out.contains("\"x.getMass()\""));
        // implicit this inside a member of the callee's class; another scope's calls are not touched
        let text = "struct hkMotion {\n    float getMass() const;\n    float twice() const { return getMass() + this->getMass() + hkMotion::getMass(); }\n    float once() const { return getMass(); }\n};\n";
        let out = rewrite(text, &key("twice", "hkMotion"), mass).unwrap();
        assert!(out.contains("return __wpl_opq_64c0f8(this) + __wpl_opq_64c0f8((this)) + __wpl_opq_64c0f8(this); }"), "{out}");
        assert!(out.contains("float once() const { return getMass(); }"));
        // arguments kept; a free callee, qualified or not; `.f(` of another class is not the free function
        let text = "bool g(void *h)\n{\n    return ::wait_for_single_object_internal(h, 1) && wait_for_single_object_internal (h, 0) && x.wait_for_single_object_internal(h, 2);\n}\n";
        let out = rewrite(text, &key("g", ""), "?wait_for_single_object_internal@@YA_NPAXK@Z").unwrap();
        assert!(out.contains("return __wpl_opq_64c0f8(h, 1) && __wpl_opq_64c0f8 (h, 0) && x.wait_for_single_object_internal(h, 2);"), "{out}");
        let text = "void h(c_session_tracker *t, s_status *st)\n{\n    t->get_session_status(i, st);\n    ((c_session_tracker *)&DAT_830c8a00)->get_session_status(i, &status);\n}\n";
        let out = rewrite(text, &key("h", ""), "?get_session_status@c_session_tracker@@QAAXJPAUs_network_session_tracker_session_status@@@Z").unwrap();
        assert!(out.contains("__wpl_opq_64c0f8((t), i, st);") && out.contains("__wpl_opq_64c0f8((((c_session_tracker *)&DAT_830c8a00)), i, &status);"), "{out}");
    }

    #[test]
    fn unhandled() {
        let mass = "?getMass@hkMotion@@QBAMXZ";
        let err = |body: &str| rewrite(&format!("float f(void)\n{{\n{body}\n}}\n"), &key("f", ""), mass).unwrap_err();
        assert!(err("    return make().getMass();").contains("returned temporary"));
        assert!(err("    return static_cast<hkMotion *>(p)->getMass();").contains("cast operator"));
        assert!(err("    return p->hkMotion::getMass();").contains("qualified member call through an object"));
        assert!(err("    return p->getMass<int>();").contains("template arguments"));
        assert!(err("#define M p->getMass()\n    return M;").contains("preprocessor line"));
        // (outside a member of hkMotion a plain getMass() is another function: no site, no error here)
        assert_eq!(rewrite("float f(void)\n{\n    return getMass();\n}\n", &key("f", ""), mass).unwrap(), "float f(void)\n{\n    return getMass();\n}\n");
    }

    #[test]
    fn plan() {
        // a unit, the program around it, and the plan's checks and output
        // (a root that does not exist: no retail-names.tsv, no unit files; the unit's text is given to apply)
        let dir = PathBuf::from("/nonexistent/opaque-calls-test");
        let unit = "tu/l/u.cpp";
        let text = "// from the records 0x100 0x200\nstruct hkMotion { float m_mass; float getMass() const; };\nstruct hkRigidBody {\n    hkMotion m_motion;\n    float getMass() { return m_motion.getMass(); }\n};\n// 0x100\nfloat get_mass(hkMotion *motion)\n{\n    if (motion->getMass() > 1.0f)\n        return motion->getMass();\n    return 1.0f;\n}\n";
        // retail: 0x100 calls 0x300 (bl), 0x200 does not
        let mut pe = vec![0u8; 0x400];
        pe[0x104..0x108].copy_from_slice(&(0x4800_0001u32 | (0x300 - 0x104)).to_be_bytes());
        let extents: HashMap<i64, i64> = [(0x100, 0x40), (0x200, 0x40), (0x300, 0x40)].into_iter().collect();
        let program = Program {
            root: &dir,
            pe: &pe,
            extents: &extents,
            sources: [(0x100, unit.to_string()), (0x200, unit.to_string())].into_iter().collect(),
            names: [(0x100, vec!["?get_mass@@YAMPAUhkMotion@@@Z".to_string()]), (0x300, vec!["?getMass@hkMotion@@QBAMXZ".to_string()])].into_iter().collect(),
        };
        let h = "caller\tcallee\tcallee_symbol\treason\n";
        let good = format!("{h}0x100\t0x300\t?getMass@hkMotion@@QBAMXZ\tpilot\n{unit}:hkRigidBody::getMass\t0x300\t?getMass@hkMotion@@QBAMXZ\tpilot\n");
        let mut plan = Plan::new(dir.join("t.tsv"), &good, &program).unwrap();
        assert!(plan.check_applied().is_err());
        let out = plan.apply(unit, text).unwrap();
        assert_eq!(plan.apply("tu/l/other.cpp", "x").unwrap(), "x");
        assert!(out.contains("struct hkMotion { float m_mass; float getMass() const; };\nextern \"C\" float __wpl_opq_300(const hkMotion *this_); /* ?getMass@hkMotion@@QBAMXZ: wpl opaque-calls.tsv */\nstruct hkRigidBody {"), "{out}");
        assert_eq!(out.matches("extern \"C\"").count(), 1);
        assert!(out.contains("float getMass() { return __wpl_opq_300(&(m_motion)); }"));
        assert!(out.contains("if (__wpl_opq_300((motion)) > 1.0f)\n        return __wpl_opq_300((motion));"));
        plan.check_applied().unwrap();
        assert_eq!(plan.summary(), "opaque calls: 3 sites, 1 callees (opaque-calls.tsv)");
        // the errors, each naming its row
        let bad = |rows: &str| Plan::new(dir.join("t.tsv"), &format!("{h}{rows}"), &program).err().unwrap_or_default();
        let e = bad("0x200\t0x300\t?getMass@hkMotion@@QBAMXZ\twrong caller\n");
        assert!(e.contains("opaque-calls.tsv:2 (0x200 -> 0x300): retail's 0x200 never calls 0x300"), "{e}");
        assert!(bad("0x180\t0x300\t?getMass@hkMotion@@QBAMXZ\tr\n").contains("caller 0x180 is not a retail function"));
        assert!(bad("0x100\t0x380\t?getMass@hkMotion@@QBAMXZ\tr\n").contains("callee 0x380 is not a retail function"));
        assert!(bad("0x100\t0x300\t?getMas@hkMotion@@QBAMXZ\tr\n").contains("is not a name of 0x300"));
        assert!(bad("tu/l/none.cpp:f\t0x300\t?getMass@hkMotion@@QBAMXZ\tr\n").contains("no unit tu/l/none.cpp"));
        // a row whose scope has no call, and one whose scope is not defined
        let mut p = Plan::new(dir.join("t.tsv"), &format!("{h}{unit}:get_mass\t0x300\t?getMass@hkMotion@@QBAMXZ\tr\n"), &program).unwrap();
        assert!(p.apply(unit, &text.replace("motion->getMass()", "motion->m_mass")).unwrap_err().contains("no call to getMass in the scope"));
        let mut p = Plan::new(dir.join("t.tsv"), &format!("{h}{unit}:hkMotion::getMass\t0x300\t?getMass@hkMotion@@QBAMXZ\tr\n"), &program).unwrap();
        assert!(p.apply(unit, text).unwrap_err().contains("no definition of hkMotion::getMass found"));
        // a caller not compiled here: inactive
        let program2 = Program { sources: HashMap::new(), ..program };
        let p = Plan::new(dir.join("t.tsv"), &format!("{h}0x100\t0x300\t?getMass@hkMotion@@QBAMXZ\tpilot\n"), &program2).unwrap();
        assert_eq!(p.inactive, 1);
        assert_eq!(p.summary(), "opaque calls: 0 sites, 0 callees (opaque-calls.tsv; 1 rows inactive: caller not compiled)");
        p.check_applied().unwrap();
    }
}
