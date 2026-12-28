//! Port of the removed tools/shell.py (and tools/fastlink.py, in `shell::fastlink`): link Halo 3 back together with the XDK
//! linker under Wine, every matched function compiled from its recorded source, and compare the image with retail.
//! Same objects, blob objects, order.txt, link.rsp, image and result as the Python (see the Python module for why).
//!
//! # API (stable; callers: gate, precheck, ltcg, place_fast)
//!
//! ```ignore
//! use lift_rs::tools::shell::{Shell, Record, BuildResult};
//! let sh = Shell::new(root);                  // a checkout (Python's ROOT); Shell::discover(): $LIFT_ROOT, else the
//!                                             // first ancestor of the current folder holding bfb.json
//! sh.records_on_disk() -> Vec<Record>         // bfb.records()
//! sh.build(&records, &work, &log) -> BuildResult         // shell.build (under the shared lock: sh.locked)
//! sh.build_cached(&records, &work, &log) -> BuildResult  // shell.build_cached (results kept by build_key)
//! sh.build_key(&records) -> String                       // shell.build_key (the same digest as the Python's)
//! sh.compile_matched(&records, &work, &ctx) -> Matched   // shell.compile_matched; ctx = sh.context()
//! sh.compile_objects(&records, &work) -> (objects, errors)
//! sh.locked(&log) -> LockGuard                // shell.locked: reentrant within this Shell
//! coff::{read_coff, coff, externalize, ...}   // the object readers and writers
//! fastlink::{linker, build}                   // tools/fastlink.py
//! ```
//!
//! `log` is `&(dyn Fn(&str) + Sync)` (Python's `log=print` / `log=lambda *_: None`). Paths the Python fixes under
//! ROOT are fields of `Shell` (work, lock, results, cache, fastlink_out), defaulting to the Python's; build_cached
//! keeps its results as `<key>.json` (the Python's are `<key>.pickle`, which Rust does not read).
//!
//! Python's SystemExit is a message on stderr and exit status 1; a Python crash (KeyError, struct.error) a panic.

pub mod coff;
pub mod fastlink;
pub mod pyjson;
pub mod sha256;

use coff::*;
use indexmap::IndexMap;
use rayon::prelude::*;
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{Read, Seek};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, LazyLock, OnceLock};
use std::time::{Duration, Instant};

pub const BASE: i64 = 0x8200_0000;
pub const DEBUG_DIRECTORY: i64 = 0x20;
pub const PDB: &str = r"d:\halox\halo3_ship\bin\halo3_cache_release.pdb";

pub type Log<'a> = &'a (dyn Fn(&str) + Sync);

/// print (flushed)
pub fn print_log(message: &str) {
    use std::io::Write;
    println!("{message}");
    let _ = std::io::stdout().flush();
}

/// lambda *_: None
pub fn quiet(_: &str) {}

/// raise SystemExit(message)
pub fn system_exit(message: &str) -> ! {
    use std::io::Write;
    let _ = std::io::stdout().flush();
    eprintln!("{message}");
    std::process::exit(1)
}

// ---------------------------------------------------------------------------------------------------------------
// Python formatting helpers

/// f"{v:#x}" / hex(v)
pub fn pyhex(v: i64) -> String {
    if v < 0 {
        format!("-{:#x}", -(v as i128))
    } else {
        format!("{v:#x}")
    }
}

/// f"{v:x}"
pub fn pyhex_bare(v: i64) -> String {
    if v < 0 {
        format!("-{:x}", -(v as i128))
    } else {
        format!("{v:x}")
    }
}

/// int(s, 16): sign, optional 0x, underscores between digits. Values past i64 saturate.
pub fn py_int16(s: &str) -> Option<i64> {
    let t = s.trim();
    let (neg, t) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    let t = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")).map(|r| r.strip_prefix('_').unwrap_or(r)).unwrap_or(t);
    if t.is_empty() || t.starts_with('_') || t.ends_with('_') || t.contains("__") {
        return None;
    }
    let mut v: i128 = 0;
    for c in t.chars() {
        if c == '_' {
            continue;
        }
        v = v.saturating_mul(16).saturating_add(c.to_digit(16)? as i128);
    }
    let v = if neg { -v } else { v };
    Some(v.clamp(i64::MIN as i128 / 2, i64::MAX as i128 / 2) as i64)
}

/// str.isspace for one character
fn py_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// str.strip()
pub fn py_strip(s: &str) -> &str {
    s.trim_matches(py_space)
}

/// str.splitlines()
pub fn py_splitlines(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut chars = s.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let end = match c {
            '\r' => {
                if let Some(&(_, '\n')) = chars.peek() {
                    chars.next();
                    i + 2
                } else {
                    i + 1
                }
            }
            '\n' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}' => {
                i + c.len_utf8()
            }
            _ => continue,
        };
        out.push(&s[start..i]);
        start = end;
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

/// s[-n:] (characters)
pub fn py_tail(s: &str, n: usize) -> &str {
    let count = s.chars().count();
    if count <= n {
        return s;
    }
    let skip = count - n;
    let at = s.char_indices().nth(skip).map_or(s.len(), |(i, _)| i);
    &s[at..]
}

/// s[:n] (characters)
pub fn py_head(s: &str, n: usize) -> &str {
    let at = s.char_indices().nth(n).map_or(s.len(), |(i, _)| i);
    &s[..at]
}

/// sorted() order of pathlib paths (by their parts)
pub fn path_parts_cmp(a: &Path, b: &Path) -> std::cmp::Ordering {
    let pa: Vec<&std::ffi::OsStr> = a.iter().collect();
    let pb: Vec<&std::ffi::OsStr> = b.iter().collect();
    pa.iter().map(|p| p.as_encoded_bytes()).cmp(pb.iter().map(|p| p.as_encoded_bytes()))
}

/// Path.resolve() (non-strict): symlinks resolved for the part that exists.
pub fn resolve(p: &Path) -> PathBuf {
    let absolute = if p.is_absolute() { p.to_path_buf() } else { std::env::current_dir().unwrap().join(p) };
    if let Ok(r) = fs::canonicalize(&absolute) {
        return r;
    }
    let mut rest = Vec::new();
    let mut head = absolute.clone();
    loop {
        match head.file_name() {
            Some(name) => {
                rest.push(name.to_owned());
                head.pop();
                if let Ok(r) = fs::canonicalize(&head) {
                    let mut out = r;
                    for n in rest.iter().rev() {
                        out.push(n);
                    }
                    return out;
                }
            }
            None => return absolute,
        }
    }
}

fn normalize_join(root: &Path, rel: &str) -> PathBuf {
    // pathlib joins without collapsing '..'; only '.' parts and doubled slashes vanish
    let mut out = root.to_path_buf();
    let rel = Path::new(rel);
    if rel.is_absolute() {
        out = PathBuf::from("/");
    }
    for c in rel.components() {
        match c {
            Component::CurDir | Component::RootDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------
// Records

/// A record (a line of metadata/matching/records.jsonl), its keys in file order.
#[derive(Clone, Debug, PartialEq)]
pub struct Record(pub Map<String, Value>);

impl Record {
    pub fn from_value(v: Value) -> Record {
        match v {
            Value::Object(m) => Record(m),
            _ => panic!("a record is a JSON object"),
        }
    }
    fn str_field(&self, key: &str) -> &str {
        self.0.get(key).and_then(|v| v.as_str()).unwrap_or_else(|| panic!("KeyError: '{key}'"))
    }
    pub fn rva(&self) -> &str {
        self.str_field("rva")
    }
    pub fn rva_int(&self) -> i64 {
        py_int16(self.rva()).unwrap_or_else(|| panic!("ValueError: invalid literal for int() with base 16: {}", self.rva()))
    }
    pub fn source(&self) -> &str {
        self.str_field("source")
    }
    pub fn symbol(&self) -> &str {
        self.str_field("symbol")
    }
    pub fn flags(&self) -> Vec<String> {
        self.0
            .get("flags")
            .and_then(|v| v.as_array())
            .map(|a| a.iter().map(|f| f.as_str().unwrap_or_default().to_string()).collect())
            .unwrap_or_else(|| panic!("KeyError: 'flags'"))
    }
    /// r.get("compiler") or None (falsy values count as absent)
    pub fn compiler(&self) -> Option<&str> {
        match self.0.get("compiler") {
            Some(Value::String(s)) if !s.is_empty() => Some(s),
            _ => None,
        }
    }
    pub fn comparison(&self) -> Option<&str> {
        self.0.get("comparison").and_then(|v| v.as_str())
    }
    pub fn to_value(&self) -> Value {
        Value::Object(self.0.clone())
    }
}

/// Every record at `path`, in RVA-name order: `path` is the records table, one JSON object a line
/// (`metadata/matching/records.jsonl`, written in the order of the files it replaced), or the older directory of
/// `0x<rva>.json` files. Lines and files that do not parse as a JSON object are skipped, as before.
pub fn read_record_values(path: &Path) -> Vec<Value> {
    if path.is_dir() {
        let mut paths: Vec<PathBuf> = fs::read_dir(path)
            .map(|rd| {
                rd.filter_map(|e| e.ok())
                    .map(|e| e.path())
                    .filter(|p| {
                        let n = p.file_name().unwrap().to_string_lossy();
                        n.starts_with("0x") && n.ends_with(".json")
                    })
                    .collect()
            })
            .unwrap_or_default();
        paths.sort();
        return paths
            .par_iter()
            .map(|p| fs::read(p).ok().and_then(|b| serde_json::from_slice::<Value>(&b).ok()))
            .collect::<Vec<_>>()
            .into_iter()
            .flatten()
            .filter(|v| v.is_object())
            .collect();
    }
    let Ok(text) = fs::read_to_string(path) else { return Vec::new() };
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    lines.par_iter().map(|l| serde_json::from_str::<Value>(l).ok()).collect::<Vec<_>>().into_iter().flatten().filter(|v| v.is_object()).collect()
}

pub fn load_records(path: &Path) -> Vec<Record> {
    let v: Value = serde_json::from_slice(&fs::read(path).unwrap_or_else(|e| system_exit(&format!("{}: {e}", path.display()))))
        .unwrap_or_else(|e| system_exit(&format!("{}: {e}", path.display())));
    v.as_array().expect("a JSON list of records").iter().cloned().map(Record::from_value).collect()
}

// ---------------------------------------------------------------------------------------------------------------
// The build's result

#[derive(Clone, Debug, Default, PartialEq)]
pub struct SectionStatus {
    pub extra: bool,
    pub missing: bool,
    pub identical: bool,
    pub va: Option<i64>,
    pub ref_va: Option<i64>,
    pub vsize: Option<i64>,
    pub ref_vsize: Option<i64>,
    pub first: Option<i64>,
}

impl SectionStatus {
    pub fn to_json(&self) -> Value {
        if self.extra {
            json!({"extra": true, "identical": self.identical, "va": self.va, "vsize": self.vsize})
        } else if self.missing {
            json!({"missing": true, "identical": self.identical})
        } else {
            json!({"va": self.va, "ref_va": self.ref_va, "vsize": self.vsize, "ref_vsize": self.ref_vsize,
                   "identical": self.identical, "first": self.first})
        }
    }
    pub fn from_json(v: &Value) -> SectionStatus {
        let int = |k: &str| v.get(k).and_then(|x| x.as_i64());
        SectionStatus {
            extra: v.get("extra").and_then(|x| x.as_bool()).unwrap_or(false),
            missing: v.get("missing").and_then(|x| x.as_bool()).unwrap_or(false),
            identical: v.get("identical").and_then(|x| x.as_bool()).unwrap_or(false),
            va: int("va"),
            ref_va: int("ref_va"),
            vsize: int("vsize"),
            ref_vsize: int("ref_vsize"),
            first: int("first"),
        }
    }
    /// {"missing": True, "identical": False}
    pub fn missing() -> SectionStatus {
        SectionStatus { missing: true, ..Default::default() }
    }
}

/// shell.build's dict: {"compile_failed": {rva: output}, "unaddressed": {rva: symbol}, "unplaceable": {rva: reason},
/// "link_errors": {rva: [lines]}, "linker": output, "sections": {name: status} (empty if nothing linked),
/// "text_differences": [(start, end)] in the code sections}.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct BuildResult {
    pub compile_failed: IndexMap<String, String>,
    pub unaddressed: IndexMap<String, String>,
    pub unplaceable: IndexMap<String, String>,
    pub link_errors: IndexMap<String, Vec<String>>,
    pub linker: String,
    pub sections: IndexMap<String, SectionStatus>,
    pub text_differences: Vec<(i64, i64)>,
}

fn str_map(m: &IndexMap<String, String>) -> Value {
    Value::Object(m.iter().map(|(k, v)| (k.clone(), Value::String(v.clone()))).collect())
}

fn read_str_map(v: Option<&Value>) -> IndexMap<String, String> {
    v.and_then(|v| v.as_object())
        .map(|m| m.iter().map(|(k, v)| (k.clone(), v.as_str().unwrap_or_default().to_string())).collect())
        .unwrap_or_default()
}

impl BuildResult {
    pub fn to_json(&self) -> Value {
        json!({
            "compile_failed": str_map(&self.compile_failed),
            "unaddressed": str_map(&self.unaddressed),
            "unplaceable": str_map(&self.unplaceable),
            "link_errors": Value::Object(self.link_errors.iter().map(|(k, v)| (k.clone(), json!(v))).collect()),
            "linker": self.linker,
            "sections": Value::Object(self.sections.iter().map(|(k, v)| (k.clone(), v.to_json())).collect()),
            "text_differences": self.text_differences.iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>(),
        })
    }
    pub fn from_json(v: &Value) -> BuildResult {
        BuildResult {
            compile_failed: read_str_map(v.get("compile_failed")),
            unaddressed: read_str_map(v.get("unaddressed")),
            unplaceable: read_str_map(v.get("unplaceable")),
            link_errors: v
                .get("link_errors")
                .and_then(|v| v.as_object())
                .map(|m| {
                    m.iter()
                        .map(|(k, v)| {
                            let lines = v.as_array().map(|a| a.iter().map(|l| l.as_str().unwrap_or_default().to_string()).collect());
                            (k.clone(), lines.unwrap_or_default())
                        })
                        .collect()
                })
                .unwrap_or_default(),
            linker: v.get("linker").and_then(|v| v.as_str()).unwrap_or_default().to_string(),
            sections: v
                .get("sections")
                .and_then(|v| v.as_object())
                .map(|m| m.iter().map(|(k, v)| (k.clone(), SectionStatus::from_json(v))).collect())
                .unwrap_or_default(),
            text_differences: v
                .get("text_differences")
                .and_then(|v| v.as_array())
                .map(|a| a.iter().map(|p| (p[0].as_i64().unwrap_or(0), p[1].as_i64().unwrap_or(0))).collect())
                .unwrap_or_default(),
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The reference image

/// The reference image and what the shell finds in it once (ladders, _fltused).
pub struct Reference {
    pub pe: Vec<u8>,
    pub sections: Vec<crate::pe::Section>,
    ladders: OnceLock<HashMap<String, i64>>,
    fltused: OnceLock<Option<i64>>,
}

pub const LADDERS: [(&str, u32, u32); 4] = [
    ("__savegprlr_", 0xF9C1FF68, 0xF9E1FF70),
    ("__restgprlr_", 0xE9C1FF68, 0xE9E1FF70),
    ("__savefpr_", 0xD9CCFF70, 0xD9ECFF78),
    ("__restfpr_", 0xC9CCFF70, 0xC9ECFF78),
];

pub const VMX_LADDERS: [(&str, u32, u32, i64, i64); 4] = [
    ("__savevmx_", 0x3960FEE0, 0x7DCB61CE, 14, 32),
    ("__savevmx_", 0x3960FC00, 0x100B61CB, 64, 128),
    ("__restvmx_", 0x3960FEE0, 0x7DCB60CE, 14, 32),
    ("__restvmx_", 0x3960FC00, 0x100B60CB, 64, 128),
];

/// Starts of the non-overlapping occurrences of `needle` in `hay` (re.finditer of an escaped literal).
fn find_all(hay: &[u8], needle: &[u8]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut at = 0;
    while at + needle.len() <= hay.len() {
        match hay[at..].windows(needle.len()).position(|w| w == needle) {
            Some(p) => {
                out.push(at + p);
                at += p + needle.len().max(1);
            }
            None => break,
        }
    }
    out
}

fn clamp_slice(d: &[u8], start: i64, end: i64) -> &[u8] {
    let len = d.len() as i64;
    let s = start.clamp(0, len) as usize;
    let e = end.clamp(0, len) as usize;
    if e <= s { &d[0..0] } else { &d[s..e] }
}

impl Reference {
    pub fn new(pe: Vec<u8>) -> Reference {
        let sections = crate::pe::pe_sections(&pe);
        Reference { pe, sections, ladders: OnceLock::new(), fltused: OnceLock::new() }
    }

    /// shell.code_sections: the executable sections
    pub fn code_sections(&self) -> impl Iterator<Item = &crate::pe::Section> {
        self.sections.iter().filter(|s| s.flags & CODE != 0)
    }

    /// shell.code_section: the code section holding [rva, rva + size)
    pub fn code_section(&self, rva: i64, size: i64) -> Option<&crate::pe::Section> {
        self.code_sections().find(|s| s.va <= rva && rva + size <= s.va + s.rsize.min(s.vsize))
    }

    /// shell.ladders: {name: RVA} of the register save/restore helpers
    pub fn ladders(&self) -> &HashMap<String, i64> {
        self.ladders.get_or_init(|| {
            let mut out = HashMap::new();
            let text = self.sections.iter().find(|s| s.name == ".text").expect("StopIteration: .text");
            let (start, end) = (text.va, text.va + text.vsize);
            let body = clamp_slice(&self.pe, start, end);
            for (prefix, first, second) in LADDERS {
                let mut needle = first.to_be_bytes().to_vec();
                needle.extend_from_slice(&second.to_be_bytes());
                let hits: Vec<usize> = find_all(body, &needle).into_iter().filter(|h| h % 4 == 0).collect();
                if hits.len() == 1 {
                    for r in 14..32 {
                        out.insert(format!("{prefix}{r}"), start + hits[0] as i64 + 4 * (r - 14));
                    }
                }
            }
            for (prefix, first, second, r_start, r_end) in VMX_LADDERS {
                let mut needle = first.to_be_bytes().to_vec();
                needle.extend_from_slice(&second.to_be_bytes());
                let hits: Vec<usize> = find_all(body, &needle).into_iter().filter(|h| h % 4 == 0).collect();
                if hits.len() == 1 {
                    for r in r_start..r_end {
                        out.insert(format!("{prefix}{r}"), start + hits[0] as i64 + 8 * (r - r_start));
                    }
                }
            }
            out
        })
    }

    /// shell.tls_index: RVA of _tls_index (the TLS directory's AddressOfIndex)
    pub fn tls_index(&self) -> Option<i64> {
        let pe = &self.pe;
        let e = u32le(pe, 0x3C) as usize;
        let optional = e + 24;
        let directory = u32le(pe, optional + 96 + 9 * 8) as usize;
        if directory == 0 {
            None
        } else {
            Some(u32be(pe, directory + 8) as i64 - BASE)
        }
    }

    /// shell.fltused: RVA of _fltused (0x9875 then _ldused's 0x9873, once in .data)
    pub fn fltused(&self) -> Option<i64> {
        *self.fltused.get_or_init(|| {
            let data = self.sections.iter().find(|s| s.name == ".data").expect("StopIteration: .data");
            let body = clamp_slice(&self.pe, data.va, data.va + data.rsize.min(data.vsize));
            let hits: Vec<usize> =
                find_all(body, &[0, 0, 0x98, 0x75, 0, 0, 0x98, 0x73]).into_iter().filter(|h| h % 4 == 0).collect();
            if hits.len() == 1 { Some(data.va + hits[0] as i64) } else { None }
        })
    }

    fn tls_va(&self) -> Option<i64> {
        self.sections.iter().find(|s| s.name == ".tls").map(|s| s.va)
    }
}

/// What compile_matched reads besides the records: the reference, extents and names (precheck's context()).
pub struct Context {
    pub reference: Arc<Reference>,
    pub extents: HashMap<i64, i64>,
    pub names: HashMap<String, i64>,
}

impl Context {
    pub fn extent(&self, rva: i64) -> i64 {
        *self.extents.get(&rva).unwrap_or_else(|| panic!("KeyError: {rva}"))
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Names

static NAMED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^(?:(?:PTR_)?(?:sub|fn|FUN|LAB|dat|g|DAT|PTR|str|ref|off)_([0-9a-fA-F]+)|(?:PTR|s)_\w+_([0-9a-fA-F]{8}))$")
        .unwrap()
});
static DIRECTIVE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"//[ \t]*@address[ \t]+(-?0x[0-9a-fA-F]+)[ \t]+(\S+)").unwrap());

/// The project's names with a source's `// @address` directives over them ({**names, **directives(text)}).
pub struct Known<'a> {
    pub names: &'a HashMap<String, i64>,
    pub directives: HashMap<String, i64>,
}

impl Known<'_> {
    fn get(&self, n: &str) -> Option<i64> {
        self.directives.get(n).or_else(|| self.names.get(n)).copied()
    }
    fn contains(&self, n: &str) -> bool {
        self.directives.contains_key(n) || self.names.contains_key(n)
    }
}

/// shell.directives: {name: RVA} of a source's `// @address 0x... name` lines
pub fn directives(text: &str) -> HashMap<String, i64> {
    DIRECTIVE.captures_iter(text).map(|m| (m[2].to_string(), py_int16(&m[1]).unwrap())).collect()
}

/// The same in source order (a name given twice keeps its first place and its last address, as in `directives`):
/// where a source names one address twice (functions the linker folds into one, game_options.cpp's 0x1c24b0), a
/// choice among them is the same in every run
pub fn directive_list(text: &str) -> Vec<(String, i64)> {
    DIRECTIVE.captures_iter(text).map(|m| (m[2].to_string(), py_int16(&m[1]).unwrap())).collect::<IndexMap<String, i64>>().into_iter().collect()
}

/// shell.named: the RVA a symbol's name gives, or None
pub fn named(name: &str, known: &Known) -> Option<i64> {
    let base = if let Some(rest) = name.strip_prefix('?') {
        rest.split('@').next().unwrap()
    } else if name.starts_with('_') && !name.starts_with("__") {
        &name[1..]
    } else {
        name
    };
    if known.contains(name) || known.contains(base) {
        return known.get(name).or_else(|| known.get(base));
    }
    let m = NAMED.captures(base)?;
    let digits = m.get(1).or_else(|| m.get(2)).unwrap().as_str();
    let value = py_int16(digits).unwrap();
    Some(if value >= BASE { value - BASE } else { value })
}

fn sext(value: i64, bits: u32) -> i64 {
    let v = value & ((1i64 << bits) - 1);
    if v >> (bits - 1) != 0 { v - (1i64 << bits) } else { v }
}

fn word(data: &[u8], at: u32) -> i64 {
    let at = (at & !3) as usize;
    if at + 4 > data.len() {
        panic!("struct.error: unpack_from requires a buffer of at least {} bytes", at + 4);
    }
    u32be(data, at) as i64
}

/// The name the object defines a record's function under: the record's symbol itself when the object defines it,
/// else the one external code symbol C++-decorated from it as a free function (`?FUN_82287140@@YA_NPAUs_table@@PBX@Z`
/// for `FUN_82287140`, any signature). A `/TP` function not declared `extern "C"` is only ever defined decorated,
/// while `// @address 0x... FUN_82...` lines (and so done.sh/pc.sh) name it plainly. None: the object defines
/// neither, or several decorated candidates (overloads), so which one is meant is not known.
pub fn defined_symbol<'a>(obj: &'a Coff, symbol: &str) -> Option<&'a str> {
    if let Some(s) = obj.symbols.values().find(|s| s.name == symbol && s.section > 0) {
        return Some(&s.name);
    }
    let prefix = format!("?{symbol}@@");
    let mut hits = obj.symbols.values().filter(|s| {
        s.section > 0
            && s.storage == 2
            && s.name.starts_with(&prefix)
            && obj.sections.get(&(s.section as usize)).is_some_and(|sec| sec.flags & CODE != 0)
    });
    let first = hits.next()?;
    if hits.next().is_some() {
        return None;
    }
    Some(&first.name)
}

/// shell.witnesses: {symbol index: RVA} for every symbol the function's code relocates against, read from retail's
/// instructions. Err: the message of the Python's ValueError (or StopIteration's empty one).
pub fn witnesses(obj: &Coff, symbol: &str, rva: i64, reference: &[u8], image: &Reference) -> Result<IndexMap<usize, i64>, String> {
    let own = obj.symbols.values().find(|s| s.name == symbol && s.section > 0).map(|s| s.section).ok_or_else(String::new)?;
    let section = &obj.sections[&(own as usize)];
    let code = &section.data;
    let relocations = &section.relocations;
    let mut table: Vec<(u32, u16, u32, Option<i64>)> = Vec::new();
    for (n, &(offset, index, kind)) in relocations.iter().enumerate() {
        if kind == PAIR {
            continue;
        }
        let pair = relocations.get(n + 1).filter(|r| r.2 == PAIR);
        table.push((offset, kind, index, pair.map(|p| sext(p.1 as i64, 16))));
    }
    let tls = image.tls_va();
    let mut found: IndexMap<usize, i64> = IndexMap::new();
    for (n, &(offset, kind, index, pair)) in table.iter().enumerate() {
        let sym = obj.symbols.get(&(index as usize)).unwrap_or_else(|| panic!("KeyError: {index}"));
        if sym.section == own || offset as usize + 4 > reference.len() {
            continue;
        }
        let insn = word(code, offset);
        let retail = word(reference, offset);
        let address = match kind {
            REL24 => {
                rva + (offset & !3) as i64 + sext(retail & 0x03FF_FFFC, 26) - sext(insn & 0x03FF_FFFC, 26) - offset as i64
            }
            REFHI | REFLO => {
                let partner = if kind == REFHI { REFLO } else { REFHI };
                let mate = if kind == REFHI {
                    table[n + 1..].iter().find(|t| t.1 == partner && t.2 == index).map(|t| t.0)
                } else {
                    table[..n].iter().rev().find(|t| t.1 == partner && t.2 == index).map(|t| t.0)
                };
                let Some(mate) = mate else { continue };
                let (high, low) = if kind == REFHI { (offset, mate) } else { (mate, offset) };
                let full = (((word(reference, high) & 0xFFFF) << 16) + sext(word(reference, low), 16)) & 0xFFFF_FFFF;
                let addend = if kind == REFHI {
                    ((insn & 0xFFFF) << 16) + pair.unwrap_or(0)
                } else {
                    let s = sext(insn, 16);
                    if s != 0 { s } else { pair.unwrap_or(0) }
                };
                full - addend - BASE
            }
            ADDR32 => retail - insn - BASE,
            SECREL16 if tls.is_some() => tls.unwrap() + sext(retail, 16) - sext(insn, 16),
            _ => continue,
        };
        let entry = *found.entry(index as usize).or_insert(address);
        if entry != address {
            return Err(format!("{} is encoded at {} and {}", sym.name, pyhex(entry), pyhex(address)));
        }
    }
    Ok(found)
}

/// shell.proven_static
#[allow(clippy::too_many_arguments)]
fn proven_static(
    obj: &Coff,
    index: usize,
    address: i64,
    pe: &[u8],
    rva: i64,
    own: i16,
    found: &IndexMap<usize, i64>,
    known: &Known,
) -> bool {
    let symbol = &obj.symbols[&index];
    let number = symbol.section;
    let section = &obj.sections[&(number as usize)];
    if section.flags & CODE != 0 || section.data.is_empty() || symbol.value as usize >= section.data.len() {
        return false;
    }
    if obj.symbols.iter().any(|(&i, s)| i != index && s.section == number && s.storage != 3) {
        return false;
    }
    // where retail has the whole section: the witnessed address less the symbol's offset in it
    let address = address - symbol.value as i64;
    // other statics sharing the section (a C file's `static` variables all land in one .data): each the function
    // relocates against must be witnessed at its own offset from that same start; one it does not reach must not be
    // reached from anywhere else in the object either (the section is dropped once its statics are externalized)
    for (&i, s) in &obj.symbols {
        if i == index || s.section != number || s.name == section.name {
            continue;
        }
        match found.get(&i) {
            Some(&at) => {
                if at != address + s.value as i64 {
                    return false;
                }
            }
            None => {
                if obj.sections.values().any(|sec| sec.relocations.iter().any(|&(_, target, _)| target as usize == i)) {
                    return false;
                }
            }
        }
    }
    let mut data = section.data.clone();
    for &(offset, target, kind) in &section.relocations {
        if kind != ADDR32 || offset as usize + 4 > data.len() {
            return false;
        }
        let Some(t) = obj.symbols.get(&(target as usize)) else { return false };
        let value = if t.section == own {
            rva + t.value as i64
        } else if let Some(&v) = found.get(&(target as usize)) {
            v
        } else {
            match named(&t.name, known) {
                Some(v) => v,
                None => return false,
            }
        };
        let o = offset as usize;
        let patched = ((u32be(&data, o) as i64 + value + BASE) & 0xFFFF_FFFF) as u32;
        data[o..o + 4].copy_from_slice(&patched.to_be_bytes());
    }
    clamp_slice(pe, address, address + data.len() as i64) == &data[..]
}

// ---------------------------------------------------------------------------------------------------------------
// Wine

pub enum Env {
    /// exactly these variables (compiles)
    Only(Vec<(String, String)>),
    /// the process's environment with these set (the link)
    Extend(Vec<(String, String)>),
}

/// A private, empty temporary directory for this build's compilers and linkers: `<work>/tmp`, made now and set as this
/// process's TMPDIR, which the links inherit and the compiles are given (`Env::Only`, `Project::environment`). wibo
/// resolves a path case-insensitively by listing its directory, so every temporary file cl.exe makes in a shared /tmp
/// (11,386 entries on 2026-11-12) costs a scan of all of it, and 24 compilers scanning at once spent 1,269 s of
/// kernel time per cold judge against 190 s of their own (lane MEM1, 2026-11-12). Call it before any thread starts.
pub fn use_private_tmpdir(work: &Path) {
    let dir = work.join("tmp");
    if fs::create_dir_all(&dir).is_ok() {
        std::env::set_var("TMPDIR", &dir);
    }
}

fn command_with(env: &Env, program: &str) -> Command {
    let mut c = Command::new(program);
    match env {
        Env::Only(vars) => {
            c.env_clear();
            c.envs(vars.iter().map(|(k, v)| (k, v)));
            // (the build's private temporary directory, use_private_tmpdir)
            if let Some(t) = std::env::var_os("TMPDIR") {
                if !vars.iter().any(|(k, _)| k == "TMPDIR") {
                    c.env("TMPDIR", t);
                }
            }
        }
        Env::Extend(vars) => {
            c.envs(vars.iter().map(|(k, v)| (k, v)));
        }
    }
    c
}

fn temporary_file() -> fs::File {
    static COUNTER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let dir = std::env::temp_dir();
    loop {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!(".shell-rs-{}-{n}", std::process::id()));
        if let Ok(f) = fs::OpenOptions::new().read(true).write(true).create_new(true).open(&path) {
            let _ = fs::remove_file(&path);
            return f;
        }
    }
}

fn wait_timeout(child: &mut std::process::Child, timeout: Option<Duration>, what: &str) {
    let Some(timeout) = timeout else {
        let _ = child.wait();
        return;
    };
    let started = Instant::now();
    loop {
        if let Ok(Some(_)) = child.try_wait() {
            return;
        }
        if started.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            system_exit(&format!("subprocess.TimeoutExpired: Command '{what}' timed out after {} seconds", timeout.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

pub fn resolve_wibo() -> Option<PathBuf> {
    if std::env::var("USE_WINE").ok().as_deref() == Some("1") {
        return None;
    }
    if let Ok(p) = std::env::var("WIBO") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join("wibo");
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = PathBuf::from(home).join(".local/bin/wibo");
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// shell.wine_run: a Wine command's output (stdout then stderr, as text, carriage returns dropped), through a file
pub fn wine_run(command: &[String], cwd: &Path, env: &Env) -> String {
    let mut out = temporary_file();
    let prog_buf;
    let prog = if command.first().map(|s| s.as_str()) == Some("wine") {
        if let Some(wibo) = resolve_wibo() {
            prog_buf = wibo.to_string_lossy().into_owned();
            prog_buf.as_str()
        } else {
            &command[0]
        }
    } else {
        &command[0]
    };
    let mut c = command_with(env, prog);
    c.args(&command[1..])
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::from(out.try_clone().unwrap()))
        .stderr(Stdio::from(out.try_clone().unwrap()));
    let mut child = c.spawn().unwrap_or_else(|e| system_exit(&format!("{prog}: {e}")));
    wait_timeout(&mut child, None, prog);
    let mut bytes = Vec::new();
    out.rewind().unwrap();
    out.read_to_end(&mut bytes).unwrap();
    String::from_utf8_lossy(&bytes).replace('\r', "")
}

/// shell.warm_wine: start the prefix's wineserver (kept 300 s) and desktop, detached
pub fn warm_wine(env: &Env) {
    if resolve_wibo().is_some() {
        return;
    }
    for (args, timeout) in [(vec!["wineserver", "-p300"], 60), (vec!["wine", "cmd", "/c", "exit"], 300)] {
        let mut c = command_with(env, "setsid");
        c.args(&args).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
        let mut child = c.spawn().unwrap_or_else(|e| system_exit(&format!("setsid: {e}")));
        wait_timeout(&mut child, Some(Duration::from_secs(timeout)), &args.join(" "));
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The shell

/// The checkout and the shell's paths (Python's module globals).
pub struct Shell {
    /// the checkout (Python's ROOT, resolved)
    pub root: PathBuf,
    /// bfb.json
    pub settings: Value,
    /// local/shell: build()'s default work folder; a gate's baseline and bisect folders are beside it
    pub work: PathBuf,
    /// local/shell.lock
    pub lock: PathBuf,
    /// local/shell-results: build_cached's results (`<key>.json`)
    pub results: PathBuf,
    /// local/shell-cache: compiled objects by content
    pub cache: PathBuf,
    /// local/xdk/XDK/bin/win32
    pub xdk: PathBuf,
    /// local/xdk-fastlink
    pub fastlink_out: PathBuf,
    holding: AtomicBool,
    reference: OnceLock<Arc<Reference>>,
}

/// The lock held (released on drop unless this Shell already held it).
pub struct LockGuard<'a> {
    shell: &'a Shell,
    file: Option<fs::File>,
}

impl Drop for LockGuard<'_> {
    fn drop(&mut self) {
        if let Some(f) = self.file.take() {
            self.shell.holding.store(false, Ordering::SeqCst);
            let _ = f.unlock();
        }
    }
}

/// compile_matched's result: ([(rva, symbol the object defines the function under, patched object)], {rva: compiler
/// output}, {rva: {symbol: rva}}, {rva: reason}); `data` holds each patched object's bytes (as written).
#[derive(Default)]
pub struct Matched {
    pub out: Vec<(i64, String, PathBuf)>,
    pub data: HashMap<PathBuf, Arc<Vec<u8>>>,
    pub failed: IndexMap<String, String>,
    pub addresses: IndexMap<String, IndexMap<String, i64>>,
    pub unplaceable: IndexMap<String, String>,
}

enum Outcome {
    Failed(String),
    Unplaceable(String, Vec<(String, i64)>),
    /// `symbol`: the name the object defines the function under (defined_symbol)
    Placed { addresses: Vec<(String, i64)>, patched: PathBuf, data: Vec<u8>, symbol: String },
}

impl Shell {
    pub fn new(root: &Path) -> Shell {
        let root = resolve(root);
        let settings: Value = serde_json::from_slice(
            &fs::read(root.join("bfb.json")).unwrap_or_else(|e| system_exit(&format!("{}/bfb.json: {e}", root.display()))),
        )
        .expect("bfb.json");
        Shell {
            work: root.join("local/shell"),
            lock: root.join("local/shell.lock"),
            results: root.join("local/shell-results"),
            cache: root.join("local/shell-cache"),
            xdk: root.join("local/xdk/XDK/bin/win32"),
            fastlink_out: root.join("local/xdk-fastlink"),
            root,
            settings,
            holding: AtomicBool::new(false),
            reference: OnceLock::new(),
        }
    }

    /// $LIFT_ROOT, else the first ancestor of the current folder with bfb.json
    pub fn discover() -> Shell {
        if let Ok(r) = std::env::var("LIFT_ROOT") {
            return Shell::new(Path::new(&r));
        }
        let here = std::env::current_dir().unwrap();
        let root = here.ancestors().find(|a| a.join("bfb.json").is_file() && a.join("tools").is_dir());
        Shell::new(root.unwrap_or_else(|| system_exit("no checkout (bfb.json) here or above; set LIFT_ROOT")))
    }

    /// bfb.path(key, default)
    pub fn path(&self, key: &str, default: &str) -> PathBuf {
        normalize_join(&self.root, self.settings.get(key).and_then(|v| v.as_str()).unwrap_or(default))
    }
    pub fn rooted(&self, rel: &str) -> PathBuf {
        normalize_join(&self.root, rel)
    }
    pub fn bfb_work(&self) -> PathBuf {
        self.path("work", "local/bfb/auto")
    }
    pub fn records_dir(&self) -> PathBuf {
        self.path("records", "metadata/matching/records.jsonl")
    }
    pub fn reference_path(&self) -> PathBuf {
        self.path("binary", "local/reference/default.pe")
    }
    fn compilers(&self) -> Vec<(String, String)> {
        self.settings["compilers"]
            .as_object()
            .expect("bfb.json compilers")
            .iter()
            .map(|(k, v)| (k.clone(), v.as_str().unwrap().to_string()))
            .collect()
    }
    fn includes(&self) -> Vec<String> {
        self.settings
            .get("include")
            .and_then(|v| v.as_array())
            .map(|a| a.iter().map(|v| v.as_str().unwrap().to_string()).collect())
            .unwrap_or_default()
    }

    /// The reference image, read once
    pub fn reference(&self) -> Arc<Reference> {
        self.reference
            .get_or_init(|| {
                let p = self.reference_path();
                Arc::new(Reference::new(fs::read(&p).unwrap_or_else(|e| system_exit(&format!("{}: {e}", p.display())))))
            })
            .clone()
    }

    /// bfb.extents()
    pub fn extents(&self) -> HashMap<i64, i64> {
        let table = self.path("extents", "local/bfb/extents.json");
        if !table.exists() {
            let engine = std::env::var("BFB_HS").ok().unwrap_or_else(|| "bfb-hs".into());
            let _ = Command::new(engine)
                .args(["extents", "--project"])
                .arg(self.root.join("bfb.json"))
                .current_dir(&self.root)
                .output();
        }
        let v: Value = serde_json::from_slice(&fs::read(&table).unwrap_or_else(|e| system_exit(&format!("{}: {e}", table.display()))))
            .expect("extents.json");
        v.as_object().unwrap().iter().map(|(k, v)| (py_int16(k).unwrap(), v.as_i64().unwrap())).collect()
    }

    /// {name: int(v, 16)} of local/bfb/names.json
    pub fn names(&self) -> HashMap<String, i64> {
        let p = self.path("names", "local/bfb/names.json");
        let v: Value = serde_json::from_slice(&fs::read(&p).unwrap_or_else(|e| system_exit(&format!("{}: {e}", p.display()))))
            .expect("names.json");
        v.as_object().unwrap().iter().map(|(k, v)| (k.clone(), py_int16(v.as_str().unwrap()).unwrap())).collect()
    }

    /// The reference, extents and names (read now; the reference once a Shell)
    pub fn context(&self) -> Context {
        Context { reference: self.reference(), extents: self.extents(), names: self.names() }
    }

    /// bfb.records(): every record on disk, by file name
    pub fn records_on_disk(&self) -> Vec<Record> {
        read_record_values(&self.records_dir()).into_iter().map(Record::from_value).collect()
    }

    /// bfb.shard_prefix(n): Wine prefix local/wine.shard<n>, a reflinked copy of the project's made at first use
    pub fn shard_prefix(&self, n: usize) -> PathBuf {
        let base = resolve(&self.rooted(self.settings["wineprefix"].as_str().expect("bfb.json wineprefix")));
        let name = format!("{}.shard{n}", base.file_name().unwrap().to_string_lossy());
        let prefix = base.with_file_name(&name);
        if !prefix.exists() {
            let parent = base.parent().unwrap();
            let scratch = (0..)
                .map(|i| parent.join(format!(".{name}.{}{i}", std::process::id())))
                .find(|p| fs::create_dir(p).is_ok())
                .unwrap();
            let _ = Command::new("cp").arg("-a").arg("--reflink=auto").arg(format!("{}/.", base.display())).arg(&scratch).output();
            if let Ok(users) = fs::read_dir(scratch.join("drive_c/users")) {
                for u in users.flatten() {
                    if let Ok(temp) = fs::read_dir(u.path().join("AppData/Local/Temp")) {
                        for q in temp.flatten() {
                            if q.file_name().to_string_lossy().starts_with("_CL_") {
                                let _ = fs::remove_file(q.path());
                            }
                        }
                    }
                }
            }
            if fs::rename(&scratch, &prefix).is_err() && !prefix.exists() {
                system_exit(&format!("could not make {}", prefix.display()));
            }
            if scratch.exists() {
                let _ = fs::remove_dir_all(&scratch);
            }
        }
        prefix
    }

    /// shell.locked: the shared shell work one process at a time; reentrant within this Shell
    pub fn locked(&self, log: Log) -> LockGuard<'_> {
        if self.holding.load(Ordering::SeqCst) {
            return LockGuard { shell: self, file: None };
        }
        if let Some(parent) = self.lock.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let file = fs::File::create(&self.lock).unwrap_or_else(|e| system_exit(&format!("{}: {e}", self.lock.display())));
        match file.try_lock() {
            Ok(()) => {}
            Err(fs::TryLockError::WouldBlock) => {
                log("gate: another gate is running (local/shell is shared by every worktree); waiting for it");
                file.lock().unwrap();
            }
            Err(fs::TryLockError::Error(e)) => system_exit(&format!("{}: {e}", self.lock.display())),
        }
        self.holding.store(true, Ordering::SeqCst);
        LockGuard { shell: self, file: Some(file) }
    }

    fn windows(p: &Path) -> String {
        format!("Z:{}", resolve(p).to_string_lossy().replace('/', "\\"))
    }

    /// shell.compile_objects: ({source: object path or None}, {source: compiler errors})
    pub fn compile_objects(&self, records: &[Record], work: &Path) -> (HashMap<PathBuf, Option<PathBuf>>, HashMap<PathBuf, String>) {
        let prelude = self.bfb_work().join("prelude");
        if !prelude.join("ghidra.h").exists() {
            system_exit(&format!("{}/ghidra.h is missing: any bfb-hs match or auto writes it", prelude.display()));
        }
        let compilers = self.compilers();
        let default = compilers[0].0.clone();
        let mut groups: IndexMap<(Vec<String>, String), Vec<PathBuf>> = IndexMap::new();
        for r in records {
            let label = r.compiler().map(str::to_string).unwrap_or_else(|| default.clone());
            groups.entry((r.flags(), label)).or_default().push(self.rooted(r.source()));
        }
        let environment = Env::Only(vec![
            ("PATH".into(), "/usr/bin:/bin".into()),
            ("HOME".into(), std::env::var("HOME").unwrap_or_default()),
            ("LANG".into(), "C.UTF-8".into()),
            ("WINEDEBUG".into(), "-all".into()),
            ("WINEDLLOVERRIDES".into(), "winemenubuilder.exe=d".into()),
            ("WINEPREFIX".into(), self.shard_prefix(0).to_string_lossy().into_owned()),
        ]);
        warm_wine(&environment);
        let mut includes = vec![format!("/I{}", Self::windows(&prelude))];
        includes.extend(self.includes().iter().map(|i| format!("/I{}", Self::windows(&self.rooted(i)))));
        let mut objects: HashMap<PathBuf, Option<PathBuf>> = HashMap::new();
        let mut errors: HashMap<PathBuf, String> = HashMap::new();
        let cache = &self.cache;
        let _ = fs::create_dir_all(cache);
        let prelude_text = fs::read(prelude.join("ghidra.h")).unwrap();
        let key = |source: &Path, flags: &[String], label: &str| -> String {
            let mut h = sha256::Sha256::new();
            h.update(&fs::read(source).unwrap_or_else(|e| panic!("FileNotFoundError: {}: {e}", source.display())));
            h.update(pyjson::dumps(&json!([flags, label]), None, false).as_bytes());
            h.update(&prelude_text);
            h.hexdigest()
        };
        let reused = work.join("objs").join("cached");
        fs::create_dir_all(&reused).unwrap();
        // The cached objects: every (group, source) in order; the last copy to a path is the one left.
        let mut copies: IndexMap<PathBuf, PathBuf> = IndexMap::new();
        let keys: Vec<((Vec<String>, String), Vec<(PathBuf, String)>)> = groups
            .iter()
            .map(|((flags, label), sources)| {
                let ks: Vec<Result<String, String>> = sources.par_iter().map(|s| quietly(|| key(s, flags, label))).collect();
                // the first failure in the Python's order is the one raised
                let ks = sources.iter().zip(ks).map(|(s, k)| (s.clone(), k.unwrap_or_else(|m| panic!("{m}")))).collect();
                ((flags.clone(), label.clone()), ks)
            })
            .collect();
        for ((flags, label), sources) in keys {
            let mut pending = Vec::new();
            for (source, k) in sources {
                let cached = cache.join(format!("{k}.obj"));
                if cached.exists() {
                    let target = reused.join(format!("{}.obj", stem(&source)));
                    objects.insert(source, Some(target.clone()));
                    copies.shift_remove(&target);
                    copies.insert(target, cached);
                } else {
                    pending.push(source);
                }
            }
            groups.insert((flags, label), pending);
        }
        copies.iter().collect::<Vec<_>>().par_iter().for_each(|(target, cached)| {
            fs::copy(cached, target).unwrap_or_else(|e| panic!("{}: {e}", cached.display()));
        });
        for ((flags, label), sources) in &groups {
            let compiler = self.rooted(&compilers.iter().find(|(k, _)| k == label).unwrap_or_else(|| panic!("KeyError: '{label}'")).1);
            for (n, chunk) in sources.chunks(200).enumerate() {
                let output = work.join("objs").join(format!("{}-{label}-{n}", flags.concat().replace('/', "")));
                fs::create_dir_all(&output).unwrap();
                for source in chunk {
                    let _ = fs::remove_file(output.join(format!("{}.obj", stem(source))));
                }
                let mut command = vec!["wine".to_string(), compiler.to_string_lossy().into_owned()];
                command.extend(self.settings["base_flags"].as_array().unwrap().iter().map(|f| f.as_str().unwrap().to_string()));
                command.extend(flags.iter().cloned());
                command.extend(includes.iter().cloned());
                command.push(format!("/Fo{}\\", Self::windows(&output)));
                command.extend(chunk.iter().map(|s| Self::windows(s)));
                let log = wine_run(&command, &output, &environment);
                for source in chunk {
                    let obj = output.join(format!("{}.obj", stem(source)));
                    if obj.exists() {
                        objects.insert(source.clone(), Some(obj.clone()));
                        let entry = cache.join(format!("{}.obj", key(source, flags, label)));
                        let partial = cache.join(format!(
                            "{}.{}.{:?}.tmp",
                            entry.file_name().unwrap().to_string_lossy(),
                            std::process::id(),
                            std::thread::current().id()
                        ));
                        fs::copy(&obj, &partial).unwrap();
                        fs::rename(&partial, &entry).unwrap();
                    } else {
                        objects.insert(source.clone(), None);
                        let name = format!("{}(", source.file_name().unwrap().to_string_lossy());
                        let lines: Vec<&str> =
                            py_splitlines(&log).into_iter().filter(|l| l.contains(&name) && l.contains("error")).collect();
                        let text = lines.join("\n");
                        errors.insert(source.clone(), if text.is_empty() { py_tail(&log, 800).to_string() } else { text });
                    }
                }
            }
        }
        (objects, errors)
    }

    /// shell.compile_matched
    pub fn compile_matched(&self, records: &[Record], work: &Path, ctx: &Context) -> Matched {
        let (objects, errors) = self.compile_objects(records, work);
        let image = &*ctx.reference;
        let pe = &image.pe;
        let outcomes: Vec<Result<Outcome, String>> = records
            .par_iter()
            .map(|r| quietly(|| {
                let rva = r.rva_int();
                let source = self.rooted(r.source());
                let Some(obj) = objects.get(&source).unwrap_or_else(|| panic!("KeyError: {}", source.display())) else {
                    return Outcome::Failed(errors[&source].clone());
                };
                let raw = fs::read(obj).unwrap_or_else(|e| panic!("{}: {e}", obj.display()));
                let parsed = read_coff(&raw);
                let text = fs::read_to_string(&source).unwrap_or_else(|e| panic!("{}: {e}", source.display()));
                let known = Known { names: &ctx.names, directives: directives(&text) };
                let extent = ctx.extent(rva);
                let Some(symbol) = defined_symbol(&parsed, r.symbol()).map(str::to_string) else {
                    let mut defined: Vec<&str> = parsed
                        .symbols
                        .values()
                        .filter(|s| {
                            s.section > 0
                                && s.storage == 2
                                && parsed.sections.get(&(s.section as usize)).is_some_and(|sec| sec.flags & CODE != 0)
                        })
                        .map(|s| s.name.as_str())
                        .collect();
                    defined.sort();
                    defined.dedup();
                    let shown: Vec<&str> = defined.iter().take(4).copied().collect();
                    return Outcome::Unplaceable(
                        format!(
                            "the object does not define the record's symbol {} (its functions: {})",
                            r.symbol(),
                            if shown.is_empty() { "none".to_string() } else { shown.join(", ") }
                        ),
                        vec![],
                    );
                };
                let found = match witnesses(&parsed, &symbol, rva, clamp_slice(pe, rva, rva + extent), image) {
                    Ok(f) => f,
                    Err(e) => return Outcome::Unplaceable(format!("relocation targets not read from retail: {e}"), vec![]),
                };
                let symbols = &parsed.symbols;
                let own = symbols.values().find(|s| s.name == symbol && s.section > 0).unwrap().section;
                let own_section = &parsed.sections[&(own as usize)];
                let field = own_section.flags & ALIGN_MASK;
                let align: i64 = if field != 0 { 1 << ((field >> 20) - 1) } else { 1 };
                if rva.rem_euclid(align) != 0 {
                    return Outcome::Unplaceable(format!("retail address not {align}-byte aligned as its code section is"), vec![]);
                }
                let mut content: IndexMap<String, i64> = IndexMap::new();
                let mut statics: Vec<String> = Vec::new();
                let mut copies: HashSet<i16> = HashSet::new();
                let mut addresses: Vec<(String, i64)> = Vec::new();
                for (&index, &address) in &found {
                    let s = &symbols[&index];
                    if s.section > 0
                        && s.section != own
                        && parsed.sections[&(s.section as usize)].flags & CODE != 0
                        && named(&s.name, &known) == Some(address)
                    {
                        content.insert(s.name.clone(), address);
                        copies.insert(s.section);
                    } else if s.section > 0 && named(&s.name, &known).is_none() {
                        if s.storage == 2 || proven_static(&parsed, index, address, pe, rva, own, &found, &known) {
                            content.insert(s.name.clone(), address);
                        } else {
                            statics.push(s.name.clone());
                        }
                    } else if s.section == 0 && s.storage == 2 {
                        addresses.push((s.name.clone(), address));
                    }
                }
                if !statics.is_empty() {
                    let shown: Vec<&str> = statics.iter().take(3).map(String::as_str).collect();
                    return Outcome::Unplaceable(
                        format!("object-local static data the shell cannot place: {}", shown.join(", ")),
                        addresses,
                    );
                }
                let mut data = remove_sections(&raw, &[".pdata"]);
                let sections = &parsed.sections;
                let called: HashSet<i16> = own_section
                    .relocations
                    .iter()
                    .filter_map(|&(_, index, _)| symbols.get(&(index as usize)).map(|s| s.section))
                    .collect();
                let mut extra: Vec<usize> = sections
                    .iter()
                    .filter(|(&n, sec)| sec.flags & CODE != 0 && n != own as usize && !sec.data.is_empty())
                    .map(|(&n, _)| n)
                    .collect();
                if extra.iter().any(|&n| called.contains(&(n as i16)) && !copies.contains(&(n as i16))) {
                    return Outcome::Unplaceable(
                        "calls code of its own object that retail does not have as a function".into(),
                        addresses,
                    );
                }
                let mut reached: HashSet<i64> = HashSet::from([own as i64]);
                let mut frontier: Vec<i64> = vec![own as i64];
                while let Some(at) = frontier.pop() {
                    let Some(sec) = sections.get(&(at as usize)).filter(|_| at > 0) else {
                        panic!("KeyError: {at}")
                    };
                    for &(_, index, _) in &sec.relocations {
                        let target = symbols.get(&(index as usize)).map_or(0, |s| s.section as i64);
                        if target > 0 && !reached.contains(&target) && !extra.contains(&(target as usize)) {
                            reached.insert(target);
                            frontier.push(target);
                        }
                    }
                }
                extra.extend(sections.iter().filter(|(&n, sec)| {
                    !reached.contains(&(n as i64))
                        && sec.flags & COMDAT != 0
                        && sec.flags & CODE == 0
                        && sec.flags & (INITIALIZED | UNINITIALIZED) != 0
                }).map(|(&n, _)| n));
                if !extra.is_empty() {
                    data = remove_numbered(&data, &extra);
                }
                if let Some(home) = image.code_section(rva, extent) {
                    if home.name != own_section.name {
                        data = rename_section(&data, own as usize, &home.name);
                    }
                }
                if !content.is_empty() {
                    let renamed: IndexMap<String, String> =
                        content.iter().map(|(n, &a)| (n.clone(), format!("__shell_{}", pyhex_bare(a)))).collect();
                    data = externalize(&data, &renamed).unwrap_or_else(|e| panic!("ValueError: {e}"));
                    for (n, &a) in &content {
                        addresses.push((renamed[n].clone(), a));
                    }
                }
                let patched = obj.with_extension("shell.obj");
                Outcome::Placed { addresses, patched, data, symbol }
            }))
            .collect();
        let mut m = Matched::default();
        let mut writes: IndexMap<PathBuf, Arc<Vec<u8>>> = IndexMap::new();
        // A record the Python crashes on (a KeyError, a struct.error) stops it there, its earlier records' objects
        // written: the first crash in record order is the one raised.
        let mut crash = None;
        for (r, outcome) in records.iter().zip(outcomes) {
            let outcome = match outcome {
                Ok(o) => o,
                Err(message) => {
                    crash = Some(message);
                    break;
                }
            };
            let rva = r.rva().to_string();
            let record_addresses = |list: Vec<(String, i64)>, m: &mut Matched| {
                if !list.is_empty() {
                    let entry = m.addresses.entry(rva.clone()).or_default();
                    for (n, a) in list {
                        entry.insert(n, a);
                    }
                }
            };
            match outcome {
                Outcome::Failed(e) => {
                    m.failed.insert(rva.clone(), e);
                }
                Outcome::Unplaceable(reason, list) => {
                    record_addresses(list, &mut m);
                    m.unplaceable.insert(rva.clone(), reason);
                }
                Outcome::Placed { addresses, patched, data, symbol } => {
                    record_addresses(addresses, &mut m);
                    let data = Arc::new(data);
                    writes.shift_remove(&patched);
                    writes.insert(patched.clone(), data.clone());
                    m.data.insert(patched.clone(), data);
                    m.out.push((r.rva_int(), symbol, patched));
                }
            }
        }
        let pid = std::process::id();
        writes.iter().collect::<Vec<_>>().par_iter().for_each(|(patched, data)| {
            let partial = patched.with_file_name(format!("{}.{pid}.tmp", patched.file_name().unwrap().to_string_lossy()));
            fs::write(&partial, &***data).unwrap_or_else(|e| panic!("{}: {e}", partial.display()));
            fs::rename(&partial, patched).unwrap();
        });
        // the bytes a later read of each path gives (the last write)
        for (p, d) in writes {
            m.data.insert(p, d);
        }
        if let Some(message) = crash {
            panic!("{message}");
        }
        m
    }

    /// shell.build_key: a digest of everything a shell build of `records` reads (the Python's own digest: this
    /// checkout's tools/shell.py and tools/bfb.py included)
    pub fn build_key(&self, records: &[Record]) -> String {
        let mut digest = sha256::Sha256::new();
        // the link step itself: bump when it changes what a build produces (padding objects for the headers)
        digest.update(b"shell-link: header padding v1\0");
        let mut records: Vec<&Record> = records.iter().filter(|r| r.comparison() != Some("ltcg_component")).collect();
        let add = |digest: &mut sha256::Sha256, path: &Path| {
            digest.update(path.as_os_str().as_encoded_bytes());
            digest.update(b"\0");
            if path.is_file() {
                let mut h = sha256::Sha256::new();
                h.update(&fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display())));
                digest.update(&h.digest());
            }
        };
        records.sort_by(|a, b| a.rva().cmp(b.rva()));
        for r in records {
            digest.update(pyjson::dumps(&r.to_value(), None, true).as_bytes());
            add(&mut digest, &self.rooted(r.source()));
        }
        for q in [
            self.reference_path(),
            self.path("extents", "local/bfb/extents.json"),
            self.path("names", "local/bfb/names.json"),
            self.root.join("bfb.json"),
        ] {
            add(&mut digest, &q);
        }
        let mut dirs = vec![self.bfb_work().join("prelude")];
        dirs.extend(self.includes().iter().map(|i| self.rooted(i)));
        for d in dirs {
            for q in rglob(&d) {
                add(&mut digest, &q);
            }
        }
        let mut tools: Vec<PathBuf> = self.compilers().iter().map(|(_, c)| self.rooted(c).parent().unwrap().to_path_buf()).collect();
        tools.push(self.xdk.clone());
        tools.sort_by(|a, b| path_parts_cmp(a, b));
        tools.dedup();
        for d in tools {
            for q in rglob(&d) {
                use std::os::unix::fs::MetadataExt;
                let st = fs::metadata(&q).unwrap_or_else(|e| panic!("{}: {e}", q.display()));
                let ns = st.mtime() as i128 * 1_000_000_000 + st.mtime_nsec() as i128;
                digest.update(q.as_os_str().as_encoded_bytes());
                digest.update(format!("\0{}\0{}\0", st.len(), ns).as_bytes());
            }
        }
        digest.hexdigest()
    }

    /// shell.build_cached: build(), its result kept by build_key(records) in `self.results`
    pub fn build_cached(&self, records: &[Record], work: &Path, log: Log) -> BuildResult {
        let key = self.build_key(records);
        let path = self.results.join(format!("{key}.json"));
        if path.exists() {
            if let Some(v) = fs::read(&path).ok().and_then(|b| serde_json::from_slice::<Value>(&b).ok()) {
                return BuildResult::from_json(&v);
            }
        }
        let result = self.build(records, work, log);
        if result.sections.is_empty() || result.linker.contains("LNK1201") {
            return result;
        }
        let _ = fs::create_dir_all(&self.results);
        let partial = self.results.join(format!("{key}.json.{}.{:?}.tmp", std::process::id(), std::thread::current().id()));
        fs::write(&partial, serde_json::to_vec(&result.to_json()).unwrap()).unwrap();
        fs::rename(&partial, &path).unwrap();
        result
    }

    /// shell.build: link the shell with `records` matched and compare it with the reference (under the lock)
    pub fn build(&self, records: &[Record], work: &Path, log: Log) -> BuildResult {
        let _guard = self.locked(log);
        self.build_unlocked(records, work, log)
    }

    /// shell._build
    pub fn build_unlocked(&self, records: &[Record], work: &Path, log: Log) -> BuildResult {
        let image = self.reference();
        let pe = &image.pe;
        let e = u32le(pe, 0x3C) as usize;
        let entry = u32le(pe, e + 24 + 16) as i64;
        let records: Vec<Record> = records.iter().filter(|r| r.comparison() != Some("ltcg_component")).cloned().collect();
        fs::create_dir_all(work).unwrap();
        let _ = fs::create_dir(work.join("objs"));
        let ctx = Context { reference: image.clone(), extents: self.extents(), names: self.names() };
        let compiled = self.compile_matched(&records, work, &ctx);
        let mut result = BuildResult { compile_failed: compiled.failed.clone(), ..Default::default() };
        result.unplaceable.extend(compiled.unplaceable.clone());
        let mut out = compiled.out.clone();
        out.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| path_parts_cmp(&a.2, &b.2)));
        let mut matched: Vec<(i64, String, PathBuf)> = Vec::new();
        let mut home: HashMap<i64, String> = HashMap::new();
        for (rva, symbol, path) in out {
            match image.code_section(rva, ctx.extent(rva)) {
                Some(section) => {
                    home.insert(rva, section.name.clone());
                    matched.push((rva, symbol, path));
                }
                None => {
                    result.unplaceable.insert(pyhex(rva), "not inside a code section (.text or BINK)".into());
                }
            }
        }

        let mut needed: IndexMap<String, i64> = IndexMap::new();
        let defined: HashSet<&str> = matched.iter().map(|(_, s, _)| s.as_str()).collect();
        let sources: HashMap<i64, PathBuf> = records.iter().map(|r| (r.rva_int(), self.rooted(r.source()))).collect();
        let empty = IndexMap::new();
        let symbol_tables: Vec<Coff> = matched.par_iter().map(|(_, _, path)| read_coff(&compiled.data[path])).collect();
        let directive_maps: Vec<HashMap<String, i64>> = matched
            .par_iter()
            .map(|(rva, _, _)| directives(&fs::read_to_string(&sources[rva]).unwrap_or_else(|e| panic!("{e}"))))
            .collect();
        for (((rva, _, _), parsed), dirs) in matched.iter().zip(&symbol_tables).zip(directive_maps) {
            let own = compiled.addresses.get(&pyhex(*rva)).unwrap_or(&empty);
            let known = Known { names: &ctx.names, directives: dirs };
            for s in parsed.symbols.values() {
                if s.section != 0 || s.storage != 2 || defined.contains(s.name.as_str()) {
                    continue;
                }
                let mut address = own.get(&s.name).copied();
                let by_name = named(&s.name, &known);
                if address.is_none() {
                    address = by_name;
                } else if by_name.is_some() && by_name != address && !s.name.starts_with("__shell_") {
                    result.unaddressed.insert(
                        pyhex(*rva),
                        format!("{} (named {}, retail encodes {})", s.name, pyhex(by_name.unwrap()), pyhex(address.unwrap())),
                    );
                    continue;
                }
                if address.is_none() {
                    address = image.ladders().get(&s.name).copied();
                }
                if address.is_none() && s.name == "_tls_index" {
                    address = image.tls_index();
                }
                if address.is_none() && s.name == "_fltused" {
                    address = image.fltused();
                }
                let Some(address) = address else {
                    result.unaddressed.insert(pyhex(*rva), s.name.clone());
                    continue;
                };
                let prior = *needed.entry(s.name.clone()).or_insert(address);
                if prior != address {
                    result.unaddressed.insert(pyhex(*rva), format!("{} ({} elsewhere, {} here)", s.name, pyhex(prior), pyhex(address)));
                }
            }
        }
        let mut alternates: IndexMap<String, String> = IndexMap::new();
        let mut starts: HashMap<i64, String> = HashMap::new();
        for (rva, symbol, _) in &matched {
            starts.insert(*rva, symbol.clone());
        }
        for (rva, symbol, _) in &matched {
            let plain = format!("FUN_{:08x}", rva + BASE);
            if *symbol != plain {
                alternates.insert(plain.clone(), symbol.clone());
                needed.shift_remove(&plain);
                result.unaddressed.retain(|_, v| *v != plain);
            }
        }
        for (name, address) in needed.clone() {
            if let Some(start) = starts.get(&address) {
                if *start != name {
                    alternates.insert(name.clone(), start.clone());
                    needed.shift_remove(&name);
                }
            }
        }
        if !result.unaddressed.is_empty() {
            return result;
        }
        needed.insert("entry_point".into(), entry);

        let mut blobs: Vec<String> = Vec::new();
        let mut objects: Vec<PathBuf> = Vec::new();
        let mut order: Vec<String> = Vec::new();
        let mut by_object: HashMap<String, String> = HashMap::new();
        for s in &image.sections {
            let (mut start, mut size) = (s.va, s.rsize.min(s.vsize));
            let extra = (s.vsize - size).max(0);
            if s.name == ".rdata" {
                start += DEBUG_DIRECTORY;
                size -= DEBUG_DIRECTORY;
            }
            let inside: Vec<(&String, i64)> =
                needed.iter().filter(|(_, &a)| start <= a && a < s.va + s.vsize).map(|(n, &a)| (n, a)).collect();
            let early: Vec<&str> = needed.iter().filter(|(_, &a)| s.va <= a && a < start).map(|(n, _)| n.as_str()).collect();
            if !early.is_empty() {
                system_exit(&format!("symbols inside the linker's debug directory: {}", early[..early.len().min(5)].join(", ")));
            }
            let name;
            if s.flags & CODE != 0 {
                let mut cuts: Vec<(i64, i64, Option<&String>, Option<&PathBuf>)> = matched
                    .iter()
                    .filter(|(rva, _, _)| home[rva] == s.name)
                    .map(|(rva, symbol, path)| (*rva, rva + ctx.extent(*rva), Some(symbol), Some(path)))
                    .collect();
                cuts.push((start + size, start + size, None, None));
                let mut cursor = start;
                let mut parts: Vec<Part> = Vec::new();
                let mut symbols: Vec<(String, usize, u32)> = Vec::new();
                for (low, high, symbol, path) in cuts {
                    if low > cursor {
                        let gap = format!("gap_{:08x}", cursor + BASE);
                        parts.push(Part {
                            name: s.name.clone(),
                            data: clamp_slice(pe, cursor, low).to_vec(),
                            uninitialized: 0,
                            flags: (s.flags & !ALIGN_MASK) | COMDAT | ALIGN_4,
                            comdat: Some(gap.clone()),
                            relocations: Vec::new(),
                            associative: None,
                        });
                        for &(n, a) in &inside {
                            if cursor <= a && a < low {
                                symbols.push((n.clone(), parts.len() - 1, (a - cursor) as u32));
                            }
                        }
                        order.push(gap);
                    }
                    if let (Some(symbol), Some(path)) = (symbol, path) {
                        order.push(symbol.clone());
                        objects.push(path.strip_prefix(work).expect("ValueError: not under the work folder").to_path_buf());
                        by_object.insert(path.file_name().unwrap().to_string_lossy().to_lowercase(), pyhex(low));
                    }
                    cursor = cursor.max(high);
                }
                name = if s.name == ".text" { "blob_text.obj".to_string() } else { format!("blob_{:08x}.obj", s.va) };
                fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
            } else {
                let mut parts = vec![Part {
                    name: s.name.clone(),
                    data: clamp_slice(pe, start, start + size).to_vec(),
                    uninitialized: 0,
                    flags: s.flags,
                    comdat: None,
                    relocations: Vec::new(),
                    associative: None,
                }];
                if extra > 0 {
                    parts.push(Part {
                        name: if s.name == ".data" { ".bss".into() } else { s.name.clone() },
                        data: Vec::new(),
                        uninitialized: extra as u32,
                        flags: (s.flags & !INITIALIZED) | UNINITIALIZED,
                        comdat: None,
                        relocations: Vec::new(),
                        associative: None,
                    });
                }
                let symbols: Vec<(String, usize, u32)> = inside.iter().map(|&(n, a)| (n.clone(), 0, (a - start) as u32)).collect();
                name = format!("blob_{:08x}.obj", s.va);
                fs::write(work.join(&name), coff(&parts, &symbols)).unwrap();
            }
            blobs.push(name);
        }
        fs::write(work.join("order.txt"), order.join("\n") + "\n").unwrap();
        log(&format!(
            "{} matched functions compiled; {} gap blobs in code sections; {} symbols defined in blobs",
            matched.len(),
            order.len() - matched.len(),
            needed.len()
        ));

        for stale in ["shell.xex", "shell.pe", "shell.map"] {
            let _ = fs::remove_file(work.join(stale));
        }
        let environment = Env::Extend(vec![
            ("WINEPREFIX".into(), self.shard_prefix(0).to_string_lossy().into_owned()),
            ("WINEDEBUG".into(), "-all".into()),
        ]);
        let mut arguments: Vec<String> = [
            "/NOLOGO", "/OUT:shell.xex", "/PE:shell.pe", "/MAP:shell.map", "/ENTRY:entry_point", "/NODEFAULTLIB", "/FIXED",
            "/BASE:0x82000000", "/ORDER:@order.txt", "/OPT:NOREF", "/OPT:NOICF",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        arguments.push(format!("/PDBALTPATH:{PDB}"));
        let mut sorted_alternates: Vec<(&String, &String)> = alternates.iter().collect();
        sorted_alternates.sort();
        arguments.extend(sorted_alternates.iter().map(|(a, b)| format!("/ALTERNATENAME:{a}={b}")));
        arguments.extend(blobs.iter().cloned());
        arguments.extend(objects.iter().map(|o| o.to_string_lossy().replace('/', "\\")));
        let rsp: String = arguments.iter().map(|a| if a.contains(' ') { format!("\"{a}\"\n") } else { format!("{a}\n") }).collect();
        fs::write(work.join("link.rsp"), rsp).unwrap();
        let linker = fastlink::linker(&self.xdk, &self.fastlink_out).unwrap_or_else(|| self.xdk.join("link.exe"));
        let command = vec!["wine".to_string(), linker.to_string_lossy().into_owned(), "@link.rsp".to_string()];
        warm_wine(&environment);
        result.linker = py_strip(&wine_run(&command, work, &environment)).to_string();
        for _ in 0..2 {
            if !result.linker.contains("LNK1201") {
                break;
            }
            let _ = fs::remove_file(work.join("shell.xdb"));
            result.linker = py_strip(&wine_run(&command, work, &environment)).to_string();
        }
        // The linker's tool-version ("Rich") table and the padding after it depend on how many objects each compiler
        // built, and with ~13,000 objects the PE header sometimes ends past retail's 0x400 of headers: every section
        // then moves by 0x200. Relink with empty padding objects (each changes that table) until the headers fit.
        let header_size = |image: &[u8]| -> Option<u32> {
            let at = u32::from_le_bytes(image.get(0x3c..0x40)?.try_into().ok()?) as usize;
            Some(u32::from_le_bytes(image.get(at + 84..at + 88)?.try_into().ok()?))
        };
        let wanted = header_size(pe);
        for pads in 1..=6 {
            let built = fs::read(work.join("shell.pe")).unwrap_or_default();
            if built.is_empty() || wanted.is_none() || header_size(&built) <= wanted {
                break;
            }
            let pad_dir = work.join("pad");
            if !pad_dir.join("pad.obj").exists() {
                fs::create_dir_all(&pad_dir).unwrap();
                fs::write(pad_dir.join("pad.cpp"), "/* an empty object: shell header padding */\n").unwrap();
                let compiler = self.rooted(&self.compilers()[0].1);
                let mut compile = vec!["wine".to_string(), compiler.to_string_lossy().into_owned()];
                compile.extend(self.settings["base_flags"].as_array().unwrap().iter().map(|f| f.as_str().unwrap().to_string()));
                compile.extend(["/TP".to_string(), format!("/Fo{}\\", Self::windows(&pad_dir)), Self::windows(&pad_dir.join("pad.cpp"))]);
                wine_run(&compile, &pad_dir, &environment);
            }
            let mut padded = fs::read_to_string(work.join("link.rsp")).unwrap();
            for n in 0..pads {
                let name = pad_dir.join(format!("pad{n}.obj"));
                let _ = fs::copy(pad_dir.join("pad.obj"), &name);
                padded.push_str(&format!("pad\\pad{n}.obj\n"));
            }
            fs::write(work.join("link-padded.rsp"), padded).unwrap();
            let _ = fs::remove_file(work.join("shell.xdb"));
            let padded_command = vec!["wine".to_string(), linker.to_string_lossy().into_owned(), "@link-padded.rsp".to_string()];
            result.linker = py_strip(&wine_run(&padded_command, work, &environment)).to_string();
        }
        static LINK_ERROR: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^(\S+\.shell\.obj) : error").unwrap());
        for line in py_splitlines(&result.linker) {
            if let Some(m) = LINK_ERROR.captures(line) {
                if let Some(rva) = by_object.get(&m[1].to_lowercase()) {
                    result.link_errors.entry(rva.clone()).or_default().push(line.to_string());
                }
            }
        }
        let built = work.join("shell.pe");
        if built.exists() {
            let (sections, text) = compare(pe, &fs::read(&built).unwrap());
            result.sections = sections;
            result.text_differences = text;
        }
        result
    }
}

thread_local! {
    static QUIET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// f(), a panic in it returned as its message (not printed): per-record work done in parallel reports the first
/// failure in record order, as the Python's sequential loop does.
pub fn quietly<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    static HOOK: OnceLock<()> = OnceLock::new();
    HOOK.get_or_init(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !QUIET.with(|q| q.get()) {
                previous(info);
            }
        }));
    });
    let before = QUIET.with(|q| q.replace(true));
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    QUIET.with(|q| q.set(before));
    out.map_err(|payload| {
        payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_else(|| "panic".into())
    })
}

fn stem(p: &Path) -> String {
    p.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
}

/// Path.rglob("*") sorted: every entry below `d` (symlinked folders listed, not entered)
pub fn rglob(d: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![d.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if e.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                stack.push(p.clone());
            }
            out.push(p);
        }
    }
    out.sort_by(|a, b| path_parts_cmp(a, b));
    out
}

// ---------------------------------------------------------------------------------------------------------------
// Comparison

/// shell.mapped: the PE loaded at its base
pub fn mapped(pe: &[u8]) -> Vec<u8> {
    let sections = crate::pe::pe_sections(pe);
    let mut image = vec![0u8; sections.iter().map(|s| s.va + s.vsize).max().unwrap_or(0) as usize];
    let e = u32le(pe, 0x3C) as usize;
    let optional = u16le(pe, e + 20) as usize;
    let headers = u32le(pe, e + 24 + 60) as usize;
    let splice = |image: &mut Vec<u8>, at: usize, n: usize, src: &[u8]| {
        let s = at.min(image.len());
        let t = (at + n).min(image.len()).max(s);
        image.splice(s..t, src.iter().copied());
    };
    splice(&mut image, 0, headers, &pe[..headers.min(pe.len())]);
    let count = u16le(pe, e + 6) as usize;
    for i in 0..count {
        let o = e + 24 + optional + 40 * i;
        let vsize = u32le(pe, o + 8) as usize;
        let va = u32le(pe, o + 12) as usize;
        let rsize = u32le(pe, o + 16) as usize;
        let raw = u32le(pe, o + 20) as usize;
        let n = rsize.min(vsize);
        let src = &pe[raw.min(pe.len())..(raw + n).min(pe.len())];
        splice(&mut image, va, n, src);
    }
    image
}

/// shell.differing_ranges: [(start, end)] RVAs where a and b differ, in 4-byte words
pub fn differing_ranges(a: &[u8], b: &[u8], base: i64) -> Vec<(i64, i64)> {
    let n = a.len().min(b.len()) / 4 * 4;
    let mut ranges: Vec<(i64, i64)> = Vec::new();
    for i in (0..n).step_by(4) {
        if a[i..i + 4] != b[i..i + 4] {
            let at = base + i as i64;
            match ranges.last_mut() {
                Some(last) if last.1 == at => last.1 = at + 4,
                _ => ranges.push((at, at + 4)),
            }
        }
    }
    if a.len() != b.len() || a[n..] != b[n..] {
        ranges.push((base + n as i64, base + a.len().max(b.len()) as i64));
    }
    ranges
}

/// shell.compare: ({section: status}, differing ranges in the code sections) of the built PE against the reference
pub fn compare(reference: &[u8], built: &[u8]) -> (IndexMap<String, SectionStatus>, Vec<(i64, i64)>) {
    let ours = mapped(built);
    let theirs = crate::pe::pe_sections(reference);
    let mut out: IndexMap<String, SectionStatus> = IndexMap::new();
    let mut text = Vec::new();
    for s in crate::pe::pe_sections(built) {
        let Some(r) = theirs.iter().rev().find(|r| r.name == s.name) else {
            out.insert(
                s.name.clone(),
                SectionStatus { extra: true, identical: false, va: Some(s.va), vsize: Some(s.vsize), ..Default::default() },
            );
            continue;
        };
        let a = clamp_slice(reference, r.va, r.va + r.vsize);
        let b = clamp_slice(&ours, s.va, s.va + s.vsize);
        let first = a.iter().zip(b).position(|(x, y)| x != y).map(|i| i as i64);
        out.insert(
            s.name.clone(),
            SectionStatus {
                va: Some(s.va),
                ref_va: Some(r.va),
                vsize: Some(s.vsize),
                ref_vsize: Some(r.vsize),
                identical: r.va == s.va && a == b,
                first,
                ..Default::default()
            },
        );
        if r.flags & CODE != 0 && a != b {
            text.extend(differing_ranges(a, b, r.va));
        }
    }
    for r in &theirs {
        if !out.contains_key(&r.name) {
            out.insert(r.name.clone(), SectionStatus::missing());
        }
    }
    (out, text)
}

// ---------------------------------------------------------------------------------------------------------------
// shell.py's main

/// shell.main's report of a result
pub fn report(result: &BuildResult) -> String {
    let mut s = String::new();
    for (rva, output) in &result.compile_failed {
        s += &format!("{rva}: no longer compiles\n{output}\n");
    }
    for (rva, symbol) in &result.unaddressed {
        s += &format!("{rva}: no address for {symbol}\n");
    }
    for (rva, reason) in &result.unplaceable {
        s += &format!("{rva}: not placed ({reason})\n");
    }
    if !result.linker.is_empty() {
        s += py_tail(&result.linker, 2000);
        s.push('\n');
    }
    for (name, st) in &result.sections {
        let detail = if st.extra {
            format!("extra section at {} ({} bytes)", pyhex(st.va.unwrap_or(0)), pyhex(st.vsize.unwrap_or(0)))
        } else if st.missing {
            "missing".to_string()
        } else {
            let w = |v: Option<i64>| format!("{:>9}", pyhex(v.unwrap_or(0)));
            format!(
                "va {} (ref {}) size {} (ref {}) {}",
                w(st.va),
                w(st.ref_va),
                w(st.vsize),
                w(st.ref_vsize),
                if st.identical {
                    "IDENTICAL".to_string()
                } else {
                    format!("differs (first byte {})", st.first.map_or("None".to_string(), |f| f.to_string()))
                }
            )
        };
        s += &format!("  {name:<9} {detail}\n");
    }
    let identical = !result.sections.is_empty() && result.sections.values().all(|s| s.identical);
    s += if identical { "ALL SECTIONS IDENTICAL\n" } else { "not identical\n" };
    s
}
