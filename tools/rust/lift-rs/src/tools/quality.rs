//! Port of the removed tools/quality.py: how close every game function's best known source comes to retail (the
//! project's quality numbers: status counts, mean scores, byte-weighted mean, origin ranges). Output is
//! byte-identical to the Python tool's (`quality [--save] [--compare SNAPSHOT] [--list STATUS]`).
//!
//! Every function takes the project root (the directory holding bfb.json); `find_root` locates it the way the
//! program does (`BFB_ROOT`, else the nearest ancestor of the working directory with bfb.json, else of the
//! executable). Failures where Python raises come back as `Err(PyError)` with the exception's type and message.

use crate::val::float_repr;
use indexmap::IndexMap;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const STATUSES: [&str; 9] = [
    "exact",
    "mismatch",
    "compile_failed",
    "not_generated",
    "extraction_failed",
    "never_attempted",
    "funclet",
    "linker_helper",
    "asm",
];
/// Reported, not scored: exception funclets, the linker's ladders and stack probe, the XEX import stubs, asm.
pub const NOT_STANDALONE: [&str; 3] = ["funclet", "linker_helper", "asm"];
pub const STACK_PROBE: i64 = 0x5957A4;

/// A Python exception: (type, message).
#[derive(Debug, Clone)]
pub struct PyError(pub String, pub String);

impl std::fmt::Display for PyError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}: {}", self.0, self.1)
    }
}

pub type Res<T> = Result<T, PyError>;

fn err<T>(kind: &str, msg: impl Into<String>) -> Res<T> {
    Err(PyError(kind.into(), msg.into()))
}

/// A function's status; None is a JSON null status (Python's None).
pub type Status = Option<String>;

pub fn status_str(s: &Status) -> &str {
    s.as_deref().unwrap_or("None")
}

fn is_not_standalone(s: &Status) -> bool {
    matches!(s.as_deref(), Some(x) if NOT_STANDALONE.contains(&x))
}

fn is(s: &Status, what: &str) -> bool {
    s.as_deref() == Some(what)
}

/// (status, score, detail) of a game function.
#[derive(Debug, Clone, PartialEq)]
pub struct Row {
    pub status: Status,
    pub score: f64,
    pub detail: String,
}

pub type Functions = IndexMap<i64, i64>;
pub type Table = IndexMap<i64, Row>;

// ---------------------------------------------------------------------------------------------------------------
// Python helpers

/// hex(n)
pub fn hex(n: i64) -> String {
    if n < 0 {
        format!("-0x{:x}", -(n as i128))
    } else {
        format!("0x{n:x}")
    }
}

/// int(text, 16): surrounding whitespace, a sign, an optional 0x prefix, underscores between digits.
pub fn py_int16(text: &str) -> Res<i64> {
    let bad = || err("ValueError", format!("invalid literal for int() with base 16: {}", py_str_repr(text)));
    let t = text.trim();
    let (neg, t) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    let (t, prefixed) = if t.len() >= 2 && (t.starts_with("0x") || t.starts_with("0X")) { (&t[2..], true) } else { (t, false) };
    let mut value: i128 = 0;
    let mut digits = 0;
    let mut last_underscore = !prefixed; // a leading underscore is allowed only after the prefix
    for c in t.chars() {
        if c == '_' {
            if last_underscore {
                return bad();
            }
            last_underscore = true;
            continue;
        }
        let Some(d) = c.to_digit(16) else { return bad() };
        value = value * 16 + d as i128;
        if value > i64::MAX as i128 + 1 {
            return err("OverflowError", "int too large");
        }
        digits += 1;
        last_underscore = false;
    }
    if digits == 0 || last_underscore {
        return bad();
    }
    let v = if neg { -value } else { value };
    i64::try_from(v).or_else(|_| err("OverflowError", "int too large"))
}

fn py_str_repr(s: &str) -> String {
    let mut out = String::new();
    crate::val::str_repr(s, &mut out);
    out
}

/// math.fsum: the correctly rounded sum (CPython's partials algorithm, half-even across partials).
pub fn fsum(values: impl IntoIterator<Item = f64>) -> f64 {
    let mut p: Vec<f64> = Vec::new();
    let mut special = 0.0f64;
    let mut inf_sum = 0.0f64;
    let mut lo = 0.0f64;
    for v in values {
        let mut x = v;
        let xsave = x;
        let mut i = 0;
        for j in 0..p.len() {
            let mut y = p[j];
            if x.abs() < y.abs() {
                std::mem::swap(&mut x, &mut y);
            }
            let hi = x + y;
            let yr = hi - x;
            let l = y - yr;
            if l != 0.0 {
                p[i] = l;
                i += 1;
            }
            x = hi;
        }
        p.truncate(i);
        if x != 0.0 {
            if !x.is_finite() {
                if xsave.is_infinite() {
                    inf_sum += xsave;
                }
                special += xsave;
                p.clear();
            } else {
                p.push(x);
            }
        }
    }
    if special != 0.0 {
        return if inf_sum.is_nan() { f64::NAN } else { inf_sum };
    }
    let mut n = p.len();
    let mut hi = 0.0;
    if n > 0 {
        n -= 1;
        hi = p[n];
        while n > 0 {
            let x = hi;
            n -= 1;
            let y = p[n];
            hi = x + y;
            let yr = hi - x;
            lo = y - yr;
            if lo != 0.0 {
                break;
            }
        }
        if n > 0 && ((lo < 0.0 && p[n - 1] < 0.0) || (lo > 0.0 && p[n - 1] > 0.0)) {
            let y = lo * 2.0;
            let x = hi + y;
            let yr = x - hi;
            if y == yr {
                hi = x;
            }
        }
    }
    hi
}

/// statistics.fmean
pub fn fmean(values: &[f64]) -> Res<f64> {
    if values.is_empty() {
        return err("StatisticsError", "fmean requires at least one data point");
    }
    Ok(fsum(values.iter().copied()) / values.len() as f64)
}

/// statistics.median
pub fn median(values: &[f64]) -> Res<f64> {
    let mut data = values.to_vec();
    // sorted(): a stable sort by <; the values are never NaN
    data.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let n = data.len();
    if n == 0 {
        return err("StatisticsError", "no median for empty data");
    }
    Ok(if n % 2 == 1 { data[n / 2] } else { (data[n / 2 - 1] + data[n / 2]) / 2.0 })
}

/// sum() of floats as Python (3.12+) adds them: Neumaier's compensated sum, the compensation added at the end.
pub fn py_sum(values: impl IntoIterator<Item = f64>) -> f64 {
    let mut f = 0.0f64;
    let mut c = 0.0f64;
    for x in values {
        let t = f + x;
        if f.abs() >= x.abs() {
            c += (f - t) + x;
        } else {
            c += (x - t) + f;
        }
        f = t;
    }
    if c != 0.0 && c.is_finite() {
        f += c;
    }
    f
}

/// Python's round(x, ndigits) for a float: the correctly rounded decimal (half-even on exact ties), read back.
pub fn py_round(x: f64, ndigits: usize) -> f64 {
    if !x.is_finite() || x == 0.0 {
        return x;
    }
    let r: f64 = format!("{x:.ndigits$}").parse().unwrap();
    if r == 0.0 {
        // keep the sign, as round() does
        return if x < 0.0 { -0.0 } else { 0.0 };
    }
    r
}

/// f"{n:,}"
pub fn commas(n: i64) -> String {
    let digits = n.unsigned_abs().to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    if n < 0 {
        format!("-{out}")
    } else {
        out
    }
}

/// json.dumps of a str (ensure_ascii)
pub fn json_str(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// json.dumps of a float
pub fn json_float(v: f64) -> String {
    if v.is_nan() {
        "NaN".into()
    } else if v.is_infinite() {
        if v > 0.0 { "Infinity".into() } else { "-Infinity".into() }
    } else {
        float_repr(v)
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The project (tools/bfb.py)

/// The project root: `BFB_ROOT`, else the nearest ancestor of the working directory holding bfb.json, else of the
/// executable.
pub fn find_root() -> PathBuf {
    if let Some(r) = std::env::var_os("BFB_ROOT") {
        return PathBuf::from(r);
    }
    let starts = [std::env::current_dir().ok(), std::env::current_exe().ok()];
    for start in starts.into_iter().flatten() {
        let mut dir: Option<&Path> = Some(&start);
        while let Some(d) = dir {
            if d.join("bfb.json").is_file() {
                return d.to_path_buf();
            }
            dir = d.parent();
        }
    }
    PathBuf::from(".")
}

fn read_json(path: &Path) -> Res<Value> {
    let bytes = std::fs::read(path)
        .or_else(|e| err("FileNotFoundError", format!("{}: {e}", path.display())))?;
    serde_json::from_slice(&bytes).or_else(|e| err("JSONDecodeError", format!("{}: {e}", path.display())))
}

fn attr_get_err<T>(v: &Value) -> Res<T> {
    err("AttributeError", format!("'{}' object has no attribute 'get'", py_type(v)))
}

fn py_type(v: &Value) -> &'static str {
    match v {
        Value::Null => "NoneType",
        Value::Bool(_) => "bool",
        Value::Number(n) if n.is_f64() => "float",
        Value::Number(_) => "int",
        Value::String(_) => "str",
        Value::Array(_) => "list",
        Value::Object(_) => "dict",
    }
}

/// Python's truthiness of a JSON value.
fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64().is_some_and(|x| x != 0.0),
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
    }
}

/// A JSON number as Python arithmetic sees it (bools are ints).
fn num(v: &Value, what: &str) -> Res<f64> {
    match v {
        Value::Number(n) => Ok(n.as_f64().unwrap()),
        Value::Bool(b) => Ok(*b as i64 as f64),
        _ => err("TypeError", format!("unsupported operand type(s) for {what}: '{}'", py_type(v))),
    }
}

/// bfb.json and the paths it names.
pub struct Project {
    pub root: PathBuf,
    pub settings: Value,
}

impl Project {
    pub fn open(root: &Path) -> Res<Project> {
        Ok(Project { root: root.to_path_buf(), settings: read_json(&root.join("bfb.json"))? })
    }

    /// bfb.path(key, default)
    pub fn path(&self, key: &str, default: &str) -> Res<PathBuf> {
        match self.settings.get(key) {
            None => Ok(self.root.join(default)),
            Some(Value::String(s)) => Ok(self.root.join(s)),
            Some(v) => err("TypeError", format!("unsupported operand type(s) for /: 'PosixPath' and '{}'", py_type(v))),
        }
    }

    /// bfb.extents(): {rva: size}
    pub fn extents(&self) -> Res<Functions> {
        let table = self.path("extents", "local/bfb/extents.json")?;
        let v = read_json(&table)?;
        let Value::Object(o) = v else { return attr_get_err(&v) };
        let mut out = IndexMap::new();
        for (k, size) in o {
            let size = match size.as_i64() {
                Some(s) => s,
                None => return err("TypeError", format!("extent size of {k} is not an int: {size}")),
            };
            out.insert(py_int16(&k)?, size);
        }
        Ok(out)
    }

    /// bfb.recorded(): the RVAs with a record (RECORDS/0x*.json), as ints
    pub fn recorded(&self) -> Res<HashSet<i64>> {
        let records = self.path("records", "legacy/anchored")?;
        let mut out = HashSet::new();
        if records.is_file() {
            for v in crate::tools::shell::read_record_values(&records) {
                if let Some(r) = v["rva"].as_str() {
                    out.insert(py_int16(r)?);
                }
            }
            return Ok(out);
        }
        let Ok(dir) = std::fs::read_dir(&records) else { return Ok(out) };
        for e in dir.flatten() {
            let name = e.file_name();
            let Some(name) = name.to_str() else { continue };
            if name.starts_with("0x") && name.ends_with(".json") && name.len() >= 7 {
                let stem = &name[..name.len() - 5];
                out.insert(py_int16(stem)?);
            }
        }
        Ok(out)
    }

    /// bfb.library(): RVAs of the XDK library functions libscan named
    pub fn library(&self) -> Res<HashSet<i64>> {
        let v = read_json(&self.path("names", "local/bfb/names.json")?)?;
        let Value::Object(o) = v else { return attr_get_err(&v) };
        o.values()
            .map(|v| match v {
                Value::String(s) => py_int16(s),
                _ => err("TypeError", "int() can't convert non-string with explicit base"),
            })
            .collect()
    }

    pub fn reference(&self) -> Res<PathBuf> {
        self.path("binary", "local/reference/default.pe")
    }

    /// bfb.text_range(): (start, end) of the reference's .text
    pub fn text_range(&self) -> Res<(i64, i64)> {
        use std::io::Read;
        let path = self.reference()?;
        let mut head = Vec::new();
        std::fs::File::open(&path)
            .and_then(|f| f.take(0x1000).read_to_end(&mut head))
            .or_else(|e| err("FileNotFoundError", format!("{}: {e}", path.display())))?;
        let s = crate::pe::pe_sections(&head)
            .into_iter()
            .find(|s| s.name == ".text")
            .ok_or_else(|| PyError("StopIteration".into(), String::new()))?;
        Ok((s.va, s.va + s.vsize))
    }

    pub fn work(&self) -> Res<PathBuf> {
        self.path("work", "local/bfb/auto")
    }
}

// ---------------------------------------------------------------------------------------------------------------
// quality.py

/// [(start, end, label)] of the code bfb.json's "origins" attributes to someone other than the game.
pub fn origin_ranges(project: &Project) -> Res<Vec<(i64, i64, String)>> {
    let mut out = Vec::new();
    let origins = project.settings.get("origins").filter(|v| truthy(v));
    let Some(origins) = origins else { return Ok(out) };
    let Value::Object(o) = origins else {
        return err("AttributeError", format!("'{}' object has no attribute 'items'", py_type(origins)));
    };
    for (label, entry) in o {
        let empty = Value::Array(vec![]);
        let texts = match entry {
            Value::Object(e) => e.get("ranges").unwrap_or(&empty),
            other => other,
        };
        let items: Vec<String> = match texts {
            Value::Array(a) => a.iter().map(py_str).collect(),
            Value::String(s) => s.chars().map(|c| c.to_string()).collect(),
            Value::Object(m) => m.keys().cloned().collect(),
            v => return err("TypeError", format!("'{}' object is not iterable", py_type(v))),
        };
        for text in items {
            let (start, end) = match text.split_once('-') {
                Some((a, b)) => (a, b),
                None => (text.as_str(), ""),
            };
            out.push((py_int16(start)?, py_int16(end)?, label.clone()));
        }
    }
    Ok(out)
}

/// str() of a JSON value as Python prints it.
fn py_str(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        other => py_repr(other),
    }
}

fn py_repr(v: &Value) -> String {
    match v {
        Value::Null => "None".into(),
        Value::Bool(b) => if *b { "True".into() } else { "False".into() },
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                i.to_string()
            } else if let Some(u) = n.as_u64() {
                u.to_string()
            } else {
                float_repr(n.as_f64().unwrap())
            }
        }
        Value::String(s) => py_str_repr(s),
        Value::Array(a) => format!("[{}]", a.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        Value::Object(o) => format!(
            "{{{}}}",
            o.iter().map(|(k, v)| format!("{}: {}", py_str_repr(k), py_repr(v))).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// {label: {rva: size}} of the .text functions bfb.json's "origins" attributes elsewhere, sorted by label.
pub fn other_origins(project: &Project) -> Res<BTreeMap<String, IndexMap<i64, i64>>> {
    let (low, high) = project.text_range()?;
    let library = project.library()?;
    let ranges = origin_ranges(project)?;
    let mut out: BTreeMap<String, IndexMap<i64, i64>> = BTreeMap::new();
    for (rva, size) in project.extents()? {
        if low <= rva && rva < high && !library.contains(&rva) {
            if let Some((_, _, label)) = ranges.iter().find(|(s, e, _)| *s <= rva && rva < *e) {
                out.entry(label.clone()).or_default().insert(rva, size);
            }
        }
    }
    Ok(out)
}

/// {rva: size} of the game functions (.text, not XDK library code, not middleware bfb.json's "origins" names).
pub fn game_functions(project: &Project) -> Res<Functions> {
    let (low, high) = project.text_range()?;
    let library = project.library()?;
    let ranges = origin_ranges(project)?;
    Ok(project
        .extents()?
        .into_iter()
        .filter(|(rva, _)| {
            low <= *rva && *rva < high && !library.contains(rva) && !ranges.iter().any(|(s, e, _)| *s <= *rva && *rva < *e)
        })
        .collect())
}

fn word(pe: &[u8], at: i64) -> Res<u32> {
    if at < 0 || at as usize + 4 > pe.len() {
        return err("struct.error", format!("unpack_from requires a buffer of at least {} bytes", at + 4));
    }
    let a = at as usize;
    Ok(u32::from_be_bytes([pe[a], pe[a + 1], pe[a + 2], pe[a + 3]]))
}

/// {rva: "funclet" | "linker_helper" | "asm"} for the functions no source defines on their own.
pub fn standalone_kinds(project: &Project, functions: &Functions) -> Res<IndexMap<i64, &'static str>> {
    let path = project.reference()?;
    let pe = std::fs::read(&path).or_else(|e| err("FileNotFoundError", format!("{}: {e}", path.display())))?;
    standalone_kinds_in(&pe, project, functions)
}

pub fn standalone_kinds_in(pe: &[u8], project: &Project, functions: &Functions) -> Res<IndexMap<i64, &'static str>> {
    let mut found: IndexMap<i64, &'static str> = IndexMap::new();
    for (&rva, &size) in functions {
        let count = (size.div_euclid(4)).clamp(0, 8);
        let words = (0..count).map(|i| word(pe, rva + 4 * i)).collect::<Res<Vec<u32>>>()?;
        if words.is_empty() {
            continue;
        }
        for &w in &words {
            if w == 0x7D8802A6 {
                break;
            }
            if w >> 26 == 14 && (w >> 16) & 31 == 12 && (w >> 21) & 31 != 12 {
                found.insert(rva, "funclet");
                break;
            }
        }
        if words.len() >= 4 && words[0] >> 24 == 0x01 && words[1] >> 24 == 0x02 && words[2..4] == [0x7D6903A6, 0x4E800420] {
            found.insert(rva, "linker_helper");
            continue;
        }
        if words.len() >= 2 && words[0] >> 16 == 0x3960 {
            let w = words[1];
            if w >> 26 == 31 && matches!((w >> 1) & 0x3FF, 103 | 231) && (w >> 16) & 31 == 11 && (w >> 11) & 31 == 12 {
                found.insert(rva, "linker_helper");
                continue;
            }
        }
        let first = words[0];
        let (opcode, base) = (first >> 26, (first >> 16) & 31);
        if !found.contains_key(&rva)
            && base == 12
            && (matches!(opcode, 50 | 54 | 58 | 62 | 4) || opcode == 31 && matches!((first >> 1) & 0x3FF, 103 | 231))
        {
            found.insert(rva, "linker_helper");
        }
        let register = ((first >> 21) & 31) as i64;
        let displacement = (first & 0xFFFC) as i64 - if first & 0x8000 != 0 { 0x10000 } else { 0 };
        let following = word(pe, rva + 4)? as i64;
        if !found.contains_key(&rva)
            && matches!(opcode, 58 | 62)
            && base == 1
            && first & 3 == 0
            && 14 <= register
            && displacement == 8 * register - 0x108
        {
            let expected = if register == 31 {
                if opcode == 58 { 0x8181FFF8 } else { 0x9181FFF8 }
            } else {
                first as i64 + (1 << 21) + 8
            };
            if following == expected {
                found.insert(rva, "linker_helper");
            }
        }
    }
    if functions.contains_key(&STACK_PROBE) {
        found.insert(STACK_PROBE, "linker_helper");
    }
    // (bfb.SETTINGS.get("uncompiled") or {}).get("asm", {}).get("rvas", [])
    let uncompiled = project.settings.get("uncompiled").filter(|v| truthy(v));
    if let Some(u) = uncompiled {
        let Value::Object(u) = u else { return attr_get_err(u) };
        if let Some(asm) = u.get("asm") {
            let Value::Object(asm) = asm else { return attr_get_err(asm) };
            if let Some(rvas) = asm.get("rvas") {
                let Value::Array(rvas) = rvas else {
                    return err("TypeError", format!("'{}' object is not iterable", py_type(rvas)));
                };
                for r in rvas {
                    let address = match r {
                        Value::Number(n) if n.is_i64() => n.as_i64().unwrap(),
                        Value::String(s) => py_int16(s)?,
                        _ => return err("TypeError", "int() can't convert non-string with explicit base"),
                    };
                    if functions.contains_key(&address) {
                        found.insert(address, "asm");
                    }
                }
            }
        }
    }
    Ok(found)
}

fn reason_patterns() -> &'static (regex::Regex, regex::Regex, regex::Regex) {
    static P: std::sync::OnceLock<(regex::Regex, regex::Regex, regex::Regex)> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        (
            regex::Regex::new(r": (?:fatal )?error (C\d+): (.*)").unwrap(),
            regex::Regex::new(r"'[^']*'").unwrap(),
            regex::Regex::new(r"[0-9a-f]{8}").unwrap(),
        )
    })
}

fn first_chars(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

/// A short reason for a failed entry: the author's rejection or the compiler's first error.
pub fn reason(entry: &serde_json::Map<String, Value>) -> Res<String> {
    let (error, quoted, hexes) = reason_patterns();
    let null = Value::Null;
    let detail = entry.get("detail").unwrap_or(&null);
    let single = [detail.clone()];
    let mut lines: &[Value] = match detail {
        Value::Array(a) => a,
        _ => &single,
    };
    let fallback = [Value::String(String::new())];
    if lines.is_empty() {
        lines = &fallback;
    }
    for line in lines {
        let text = if !truthy(line) {
            ""
        } else if let Value::String(s) = line {
            s.as_str()
        } else {
            return err("TypeError", "expected string or bytes-like object");
        };
        if let Some(m) = error.captures(text) {
            let message = quoted.replace_all(&m[2], "'X'");
            return Ok(first_chars(&format!("{} {}", &m[1], message), 80));
        }
    }
    let first = if truthy(&lines[0]) { py_str(&lines[0]) } else { String::new() };
    Ok(first_chars(&hexes.replace_all(&first, "N"), 80))
}

/// (functions, {rva: (status, score, detail)}) for every game function.
pub fn measure(project: &Project) -> Res<(Functions, Table)> {
    let functions = game_functions(project)?;
    let exact = project.recorded()?;
    let index_path = project.work()?.join("targets.json");
    let index = if index_path.exists() { read_json(&index_path)? } else { Value::Object(Default::default()) };
    let Value::Object(index) = index else { return attr_get_err(&index) };
    let kinds = standalone_kinds(project, &functions)?;
    let components = project.root.join("local/bfb/quality/ltcg.json");
    let ltcg = if components.exists() { read_json(&components)? } else { Value::Object(Default::default()) };
    let Value::Object(ltcg) = ltcg else { return attr_get_err(&ltcg) };
    let null = Value::Null;
    let mut out = IndexMap::with_capacity(functions.len());
    for (&rva, &size) in &functions {
        let key = hex(rva);
        let entry = index.get(&key);
        let row = |status: &str, score: f64| Row { status: Some(status.into()), score, detail: String::new() };
        if exact.contains(&rva) {
            out.insert(rva, row("exact", 1.0));
            continue;
        }
        if let Some(kind) = kinds.get(&rva) {
            out.insert(rva, row(kind, 0.0));
            continue;
        }
        let entry = match entry {
            None | Some(Value::Null) => {
                out.insert(rva, row("never_attempted", 0.0));
                continue;
            }
            Some(Value::Object(e)) => e,
            Some(other) => return attr_get_err(other),
        };
        let status = entry.get("status");
        if status == Some(&Value::String("recorded".into())) {
            out.insert(rva, row("never_attempted", 0.0));
        } else if status == Some(&Value::String("mismatch".into())) {
            let candidate = match entry.get("candidate_size") {
                None => size as f64,
                Some(v) => num(v, "+")?,
            };
            let total = size as f64 + candidate;
            let distance = match entry.get("distance") {
                None => total,
                Some(v) => num(v, "/")?,
            };
            if total == 0.0 {
                return err("ZeroDivisionError", "division by zero");
            }
            let value = 1.0 - distance / total;
            let mut score = if value > 0.0 { value } else { 0.0 };
            match ltcg.get(&key) {
                None => {}
                Some(Value::Object(component)) => {
                    if component.get("source").unwrap_or(&null) == entry.get("source").unwrap_or(&null) {
                        let similarity = match component.get("similarity") {
                            None => 0.0,
                            Some(v @ (Value::Number(_) | Value::Bool(_))) => num(v, ">")?,
                            Some(v) => {
                                return err(
                                    "TypeError",
                                    format!("'>' not supported between instances of '{}' and 'float'", py_type(v)),
                                )
                            }
                        };
                        if similarity > score {
                            score = similarity;
                        }
                    }
                }
                Some(other) => return attr_get_err(other),
            }
            out.insert(rva, Row { status: Some("mismatch".into()), score, detail: String::new() });
        } else {
            let status: Status = match status {
                None => Some("unknown".into()),
                Some(Value::Null) => None,
                Some(Value::String(s)) => Some(s.clone()),
                Some(v) => return err("TypeError", format!("unsupported status {v}")),
            };
            out.insert(rva, Row { status, score: 0.0, detail: reason(entry)? });
        }
    }
    Ok((functions, out))
}

/// The rows of residue.py's last run that instruction_similarity reads.
#[derive(Debug, Default)]
struct ResidueRow {
    keys: usize,
    is_dict: bool,
    truthy: bool,
    equal_rows: Option<Value>,
    retail_rows: Option<Value>,
    candidate_rows: Option<Value>,
}

impl<'de> serde::Deserialize<'de> for ResidueRow {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = ResidueRow;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a residue row")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<ResidueRow, A::Error> {
                let mut row = ResidueRow { is_dict: true, ..Default::default() };
                while let Some(key) = map.next_key::<String>()? {
                    row.keys += 1;
                    match key.as_str() {
                        "equal_rows" => row.equal_rows = Some(map.next_value()?),
                        "retail_rows" => row.retail_rows = Some(map.next_value()?),
                        "candidate_rows" => row.candidate_rows = Some(map.next_value()?),
                        _ => {
                            map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                }
                row.truthy = row.keys > 0;
                Ok(row)
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<ResidueRow, A::Error> {
                let mut n = 0;
                while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                    n += 1;
                }
                Ok(ResidueRow { truthy: n > 0, ..Default::default() })
            }
            fn visit_unit<E>(self) -> Result<ResidueRow, E> {
                Ok(ResidueRow::default())
            }
            fn visit_bool<E>(self, v: bool) -> Result<ResidueRow, E> {
                Ok(ResidueRow { truthy: v, ..Default::default() })
            }
            fn visit_i64<E>(self, v: i64) -> Result<ResidueRow, E> {
                Ok(ResidueRow { truthy: v != 0, ..Default::default() })
            }
            fn visit_u64<E>(self, v: u64) -> Result<ResidueRow, E> {
                Ok(ResidueRow { truthy: v != 0, ..Default::default() })
            }
            fn visit_f64<E>(self, v: f64) -> Result<ResidueRow, E> {
                Ok(ResidueRow { truthy: v != 0.0, ..Default::default() })
            }
            fn visit_str<E>(self, v: &str) -> Result<ResidueRow, E> {
                Ok(ResidueRow { truthy: !v.is_empty(), ..Default::default() })
            }
        }
        d.deserialize_any(V)
    }
}

#[derive(serde::Deserialize)]
struct Residue {
    functions: Option<HashMap<String, ResidueRow>>,
}

/// datetime.fromtimestamp(path's mtime).strftime("%Y-%m-%d %H:%M"), in local time.
pub fn mtime_minute(path: &Path) -> Res<String> {
    use std::os::unix::fs::MetadataExt;
    let meta = std::fs::metadata(path).or_else(|e| err("FileNotFoundError", e.to_string()))?;
    let ts = meta.mtime() as f64 + meta.mtime_nsec() as f64 * 1e-9;
    // _PyTime_ObjectToTimeval, ROUND_HALF_EVEN to microseconds
    let int_part = ts.trunc();
    let frac = ((ts - int_part) * 1e6).round_ties_even();
    let mut secs = int_part as i64;
    if frac >= 1e6 {
        secs += 1;
    } else if frac < 0.0 {
        secs -= 1;
    }
    let tm = local_time(secs);
    Ok(format!("{:04}-{:02}-{:02} {:02}:{:02}", tm.tm_year + 1900, tm.tm_mon + 1, tm.tm_mday, tm.tm_hour, tm.tm_min))
}

#[repr(C)]
#[derive(Default)]
struct Tm {
    tm_sec: i32,
    tm_min: i32,
    tm_hour: i32,
    tm_mday: i32,
    tm_mon: i32,
    tm_year: i32,
    tm_wday: i32,
    tm_yday: i32,
    tm_isdst: i32,
    tm_gmtoff: i64,
    tm_zone: usize,
}

#[allow(clashing_extern_declarations)] // pipeline.rs declares localtime_r with its own (same-layout) struct tm
extern "C" {
    fn tzset();
    fn localtime_r(t: *const i64, tm: *mut Tm) -> *mut Tm;
}

fn local_time(secs: i64) -> Tm {
    let mut tm = Tm::default();
    // SAFETY: libc's tzset/localtime_r with a valid time_t and an out struct laid out as glibc's struct tm.
    unsafe {
        tzset();
        localtime_r(&secs, &mut tm);
    }
    tm
}

/// (mean instruction-level similarity of the functions not exact, residue.json's mtime), None when residue.py
/// has not run.
pub fn instruction_similarity(project: &Project, table: &Table) -> Res<Option<(f64, String)>> {
    let residue = project.root.join("local/bfb/quality/residue.json");
    if !residue.exists() {
        return Ok(None);
    }
    let bytes = std::fs::read(&residue).or_else(|e| err("FileNotFoundError", e.to_string()))?;
    let parsed: Residue =
        serde_json::from_slice(&bytes).or_else(|e| err("JSONDecodeError", format!("{}: {e}", residue.display())))?;
    let rows = parsed.functions.ok_or_else(|| PyError("KeyError".into(), "'functions'".into()))?;
    let mut scores = Vec::new();
    for (&rva, r) in table {
        if is_not_standalone(&r.status) || is(&r.status, "exact") {
            continue;
        }
        let row = rows.get(&hex(rva));
        let usable = match row {
            Some(row) if is(&r.status, "mismatch") && row.truthy => {
                if !row.is_dict {
                    return err("AttributeError", "object has no attribute 'get'");
                }
                matches!(row.retail_rows, Some(ref v) if !v.is_null())
            }
            _ => false,
        };
        if usable {
            let row = row.unwrap();
            let get = |v: &Option<Value>, k: &str| -> Res<f64> {
                match v {
                    Some(v) => num(v, "*"),
                    None => err("KeyError", format!("'{k}'")),
                }
            };
            let equal = get(&row.equal_rows, "equal_rows")?;
            let retail = get(&row.retail_rows, "retail_rows")?;
            let candidate = get(&row.candidate_rows, "candidate_rows")?;
            let both = retail + candidate;
            let denominator = if 1.0 >= both { 1.0 } else { both };
            scores.push(2.0 * equal / denominator);
        } else {
            scores.push(r.score);
        }
    }
    Ok(Some((fmean(&scores)?, mtime_minute(&residue)?)))
}

/// quality.py's summary dict.
#[derive(Debug, Clone, PartialEq)]
pub struct Summary {
    pub instruction_non_exact: Option<f64>,
    pub instruction_as_of: Option<String>,
    pub functions: usize,
    pub bytes: i64,
    pub counts: IndexMap<String, i64>,
    pub bytes_by_status: IndexMap<String, i64>,
    pub mean_non_exact: f64,
    pub mean_all: f64,
    pub mean_all_bytes: f64,
    pub mean_mismatch: f64,
    pub median_mismatch: f64,
}

impl Summary {
    /// json.dumps(summary)
    pub fn to_json(&self, out: &mut String) {
        let opt_f = |v: Option<f64>| v.map_or("null".to_string(), json_float);
        out.push_str("{\"instruction_non_exact\": ");
        out.push_str(&opt_f(self.instruction_non_exact));
        out.push_str(", \"instruction_as_of\": ");
        match &self.instruction_as_of {
            Some(s) => json_str(s, out),
            None => out.push_str("null"),
        }
        let _ = write!(out, ", \"functions\": {}, \"bytes\": {}, \"counts\": ", self.functions, self.bytes);
        let map = |m: &IndexMap<String, i64>, out: &mut String| {
            out.push('{');
            for (i, (k, v)) in m.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                json_str(k, out);
                let _ = write!(out, ": {v}");
            }
            out.push('}');
        };
        map(&self.counts, out);
        out.push_str(", \"bytes_by_status\": ");
        map(&self.bytes_by_status, out);
        let _ = write!(
            out,
            ", \"mean_non_exact\": {}, \"mean_all\": {}, \"mean_all_bytes\": {}, \"mean_mismatch\": {}, \"median_mismatch\": {}}}",
            json_float(self.mean_non_exact),
            json_float(self.mean_all),
            json_float(self.mean_all_bytes),
            json_float(self.mean_mismatch),
            json_float(self.median_mismatch)
        );
    }
}

pub fn summary(project: &Project, functions: &Functions, table: &Table) -> Res<Summary> {
    let mut counts: HashMap<&str, i64> = HashMap::new();
    let mut sizes: HashMap<&str, i64> = HashMap::new();
    for (rva, r) in table {
        if let Some(s) = r.status.as_deref() {
            *counts.entry(s).or_default() += 1;
            *sizes.entry(s).or_default() += functions[rva];
        }
    }
    let scored: Vec<(i64, &Row)> = table.iter().filter(|(_, r)| !is_not_standalone(&r.status)).map(|(k, r)| (*k, r)).collect();
    let non_exact: Vec<f64> = scored.iter().filter(|(_, r)| !is(&r.status, "exact")).map(|(_, r)| r.score).collect();
    let everything: Vec<f64> = scored.iter().map(|(_, r)| r.score).collect();
    let numerator = py_sum(scored.iter().map(|(rva, r)| r.score * functions[rva] as f64));
    let denominator: i64 = scored.iter().map(|(rva, _)| functions[rva]).sum();
    if denominator == 0 {
        return err("ZeroDivisionError", "division by zero");
    }
    let weighted = numerator / denominator as f64;
    let mismatch: Vec<f64> = table.values().filter(|r| is(&r.status, "mismatch")).map(|r| r.score).collect();
    let instructions = instruction_similarity(project, table)?;
    let pick = |m: &HashMap<&str, i64>| -> IndexMap<String, i64> {
        STATUSES.iter().filter_map(|s| m.get(s).filter(|&&n| n != 0).map(|&n| (s.to_string(), n))).collect()
    };
    let mean_non_exact = if non_exact.is_empty() { 1.0 } else { fmean(&non_exact)? };
    let mean_all = fmean(&everything)?;
    Ok(Summary {
        instruction_non_exact: instructions.as_ref().map(|i| i.0),
        instruction_as_of: instructions.map(|i| i.1),
        functions: table.len(),
        bytes: functions.values().sum(),
        counts: pick(&counts),
        bytes_by_status: pick(&sizes),
        mean_non_exact,
        mean_all,
        mean_all_bytes: weighted,
        mean_mismatch: if mismatch.is_empty() { 0.0 } else { fmean(&mismatch)? },
        median_mismatch: if mismatch.is_empty() { 0.0 } else { median(&mismatch)? },
    })
}

/// Counter(...).most_common(n): by count, descending; ties in first-seen order.
fn most_common<K: Clone + std::hash::Hash + Eq>(counts: &IndexMap<K, i64>, n: Option<usize>) -> Vec<(K, i64)> {
    let mut v: Vec<(K, i64)> = counts.iter().map(|(k, c)| (k.clone(), *c)).collect();
    v.sort_by(|a, b| b.1.cmp(&a.1));
    if let Some(n) = n {
        v.truncate(n);
    }
    v
}

/// The report quality.py prints.
pub fn report(project: &Project, functions: &Functions, table: &Table, stats: &Summary, out: &mut String) -> Res<()> {
    let _ = writeln!(
        out,
        "game functions {} ({:.2} MB; funclets and linker helpers not scored)",
        commas(stats.functions as i64),
        stats.bytes as f64 / 1e6
    );
    let _ = functions;
    for (label, fs) in other_origins(project)? {
        let _ = writeln!(
            out,
            "  not game code: {label} {} functions ({:.2} MB), not scored",
            commas(fs.len() as i64),
            fs.values().sum::<i64>() as f64 / 1e6
        );
    }
    for status in STATUSES {
        if let Some(&n) = stats.counts.get(status) {
            let _ = writeln!(
                out,
                "  {status:<18} {:>6}  {:>8.1} KB",
                commas(n),
                *stats.bytes_by_status.get(status).ok_or_else(|| PyError("KeyError".into(), format!("'{status}'")))? as f64
                    / 1e3
            );
        }
    }
    let _ = writeln!(out, "mean score, functions not exact: {:.4}", stats.mean_non_exact);
    if let Some(v) = stats.instruction_non_exact {
        let _ = writeln!(
            out,
            "  instruction-level (residue.py, {}): {:.4}",
            stats.instruction_as_of.as_deref().unwrap_or("None"),
            v
        );
    }
    let _ = writeln!(
        out,
        "mean score, all game functions:  {:.4} (byte-weighted {:.4})",
        stats.mean_all, stats.mean_all_bytes
    );
    let _ = writeln!(out, "mismatch similarity: mean {:.4}, median {:.4}", stats.mean_mismatch, stats.median_mismatch);
    let mut bands = [0i64; 10];
    for r in table.values() {
        if is(&r.status, "mismatch") {
            let b = (r.score * 10.0).trunc();
            let b = if b >= 9.0 { 9 } else { b as i64 };
            if b < 0 {
                return err("IndexError", "negative band");
            }
            bands[b as usize] += 1;
        }
    }
    let parts: Vec<String> = (0..10).map(|b| format!("{:.1}+:{}", b as f64 / 10.0, bands[b])).collect();
    let _ = writeln!(out, "  {}", parts.join("  "));
    for status in ["not_generated", "compile_failed", "extraction_failed"] {
        let mut reasons: IndexMap<&str, i64> = IndexMap::new();
        for r in table.values() {
            if is(&r.status, status) {
                *reasons.entry(r.detail.as_str()).or_default() += 1;
            }
        }
        if !reasons.is_empty() {
            let _ = writeln!(out, "{status}:");
            for (text, n) in most_common(&reasons, Some(8)) {
                let _ = writeln!(out, "  {n:5}  {text}");
            }
        }
    }
    Ok(())
}

fn status_of(v: &Value) -> Res<Status> {
    match v {
        Value::Null => Ok(None),
        Value::String(s) => Ok(Some(s.clone())),
        other => err("TypeError", format!("unsupported snapshot status {other}")),
    }
}

/// The change since an earlier snapshot (--compare).
pub fn compare(table: &Table, snapshot: &Path, out: &mut String) -> Res<()> {
    let data = read_json(snapshot)?;
    let functions = data
        .get("functions")
        .ok_or_else(|| PyError("KeyError".into(), "'functions'".into()))?
        .as_object()
        .ok_or_else(|| PyError("AttributeError".into(), "'functions' has no attribute 'items'".into()))?;
    let mut old: HashMap<i64, (Status, f64)> = HashMap::new();
    for (k, v) in functions {
        let item = |i: usize| -> Res<&Value> {
            v.as_array().and_then(|a| a.get(i)).ok_or_else(|| PyError("IndexError".into(), "list index out of range".into()))
        };
        let status = status_of(item(0)?)?;
        let score = num(item(1)?, "+")?;
        old.insert(py_int16(k)?, (status, score));
    }
    let mut moves: IndexMap<(Status, Status), i64> = IndexMap::new();
    let (mut better, mut worse) = (0, 0);
    let mut gained = 0.0f64;
    for (rva, r) in table {
        let Some(before) = old.get(rva) else { continue };
        if before.0 != r.status {
            *moves.entry((before.0.clone(), r.status.clone())).or_default() += 1;
        }
        if r.score > before.1 + 1e-4 {
            better += 1;
        } else if r.score < before.1 - 1e-4 {
            worse += 1;
        }
        gained += r.score - before.1;
    }
    let stats = data.get("summary").ok_or_else(|| PyError("KeyError".into(), "'summary'".into()))?;
    let was = stats.get("mean_non_exact").ok_or_else(|| PyError("KeyError".into(), "'mean_non_exact'".into()))?;
    let was = match was {
        Value::Number(_) | Value::Bool(_) => num(was, "format")?,
        other => return err("TypeError", format!("unsupported format string passed to {}.__format__", py_type(other))),
    };
    let same = |rva: &i64, r: &Row| -> bool {
        match old.get(rva) {
            Some(o) => !is_not_standalone(&r.status) && !is(&o.0, "exact") && !is_not_standalone(&o.0),
            None => false,
        }
    };
    let comparable: Vec<f64> = table.iter().filter(|(rva, r)| same(rva, r)).map(|(rva, _)| old[rva].1).collect();
    let now: Vec<f64> = table.iter().filter(|(rva, r)| same(rva, r)).map(|(_, r)| r.score).collect();
    let name = snapshot.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let then_mean = fmean(&comparable)?;
    let now_mean = fmean(&now)?;
    let _ = writeln!(
        out,
        "since {name}: non-exact mean was {was:.4}; over the same functions ({} then not exact) {then_mean:.4} -> {now_mean:.4}; {better} functions closer, {worse} further; total score {gained:+.1}",
        comparable.len()
    );
    for ((a, b), n) in most_common(&moves, None) {
        let _ = writeln!(out, "  {} -> {}: {n}", status_str(&a), status_str(&b));
    }
    Ok(())
}

/// The --save snapshot's text: json.dumps({"summary": stats, "functions": {hex(rva): [status, round(score, 5)]}}).
pub fn snapshot_json(stats: &Summary, table: &Table) -> String {
    let mut out = String::from("{\"summary\": ");
    stats.to_json(&mut out);
    out.push_str(", \"functions\": {");
    let mut rows: Vec<(&i64, &Row)> = table.iter().collect();
    rows.sort_by_key(|(rva, _)| **rva);
    for (i, (rva, r)) in rows.into_iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        json_str(&hex(*rva), &mut out);
        out.push_str(": [");
        match &r.status {
            Some(s) => json_str(s, &mut out),
            None => out.push_str("null"),
        }
        out.push_str(", ");
        out.push_str(&json_float(py_round(r.score, 5)));
        out.push(']');
    }
    out.push_str("}}");
    out
}

/// The UTC time as "%Y%m%dT%H%M%SZ".
pub fn utc_stamp() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs() as i64).unwrap_or(0);
    let days = secs.div_euclid(86400);
    let rem = secs.rem_euclid(86400);
    // civil_from_days (Howard Hinnant)
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}{m:02}{d:02}T{:02}{:02}{:02}Z", rem / 3600, rem % 3600 / 60, rem % 60)
}

/// quality.py's main: the program's whole output (stdout) for these arguments, and the error that ended it if
/// Python would raise (the output then holds what was printed before it).
pub fn run(root: &Path, args: &[String], out: &mut String) -> Res<()> {
    let project = Project::open(root)?;
    let (functions, table) = measure(&project)?;
    let index_err = || PyError("IndexError".into(), "list index out of range".into());
    if let Some(i) = args.iter().position(|a| a == "--list") {
        let wanted = args.get(i + 1).ok_or_else(index_err)?;
        let mut rvas: Vec<i64> = table.iter().filter(|(_, r)| r.status.as_deref() == Some(wanted)).map(|(k, _)| *k).collect();
        rvas.sort();
        for rva in rvas {
            out.push_str(&hex(rva));
            out.push('\n');
        }
        return Ok(());
    }
    let stats = summary(&project, &functions, &table)?;
    report(&project, &functions, &table, &stats, out)?;
    if let Some(i) = args.iter().position(|a| a == "--compare") {
        let snapshot = args.get(i + 1).ok_or_else(index_err)?;
        compare(&table, Path::new(snapshot), out)?;
    }
    if args.iter().any(|a| a == "--save") {
        let dir = root.join("local/bfb/quality");
        std::fs::create_dir_all(&dir).or_else(|e| err("OSError", e.to_string()))?;
        let name = format!("{}.json", utc_stamp());
        std::fs::write(dir.join(&name), snapshot_json(&stats, &table)).or_else(|e| err("OSError", e.to_string()))?;
        let _ = writeln!(out, "saved local/bfb/quality/{name}");
    }
    Ok(())
}

/// time.strftime("%Y-%m-%d %H:%M") of a Unix time, local time (as mtime_minute formats it).
pub fn local_minute(secs: i64) -> String {
    let tm = local_time(secs);
    format!("{:04}-{:02}-{:02} {:02}:{:02}", tm.tm_year + 1900, tm.tm_mon + 1, tm.tm_mday, tm.tm_hour, tm.tm_min)
}
