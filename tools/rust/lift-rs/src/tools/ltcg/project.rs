//! The project's files and the helpers tools/ltcg.py takes from tools/bfb.py and tools/shell.py: bfb.json, the
//! extent table, names, import stubs, records, the reference image, PE sections, a mapped image, COFF objects,
//! the linker's register ladders, _fltused, symbol names, and running Wine.

use super::py::{self, PyErr, R};
use crate::pe::{pe_sections, Section};
use indexmap::IndexMap;
use regex::Regex;
use serde_json::Value;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

pub const RETAIL_BASE: i64 = 0x8200_0000; // bfb.BASE
pub const CODE: u32 = 0x20;

/// The project: tools/bfb.py's module state (bfb.json, the reference image) and the files it reads.
pub struct Project {
    /// The project root (tools/ltcg.py's ROOT: the folder above tools/).
    pub root: PathBuf,
    pub settings: Value,
    /// bfb.REFERENCE_BYTES.
    pub reference: Vec<u8>,
    ladders: OnceLock<HashMap<String, i64>>,
    fltused: OnceLock<Option<i64>>,
    names: OnceLock<HashMap<String, i64>>,
    identifiers: OnceLock<HashSet<String>>,
    extra_symbols: OnceLock<HashMap<String, i64>>,
    retail_names_at: OnceLock<HashMap<i64, String>>,
    called_rvas: OnceLock<HashSet<i64>>,
    warm: Mutex<bool>,
}

fn load_json(path: &Path) -> R<Value> {
    let text = py::read_text(path)?;
    serde_json::from_str(&text).map_err(|e| PyErr::new("json.decoder.JSONDecodeError", e.to_string()))
}

impl Project {
    /// The project at ``root`` (bfb.json read, the reference image loaded, as importing tools/ltcg.py does).
    pub fn open(root: &Path) -> R<Project> {
        let root = py::resolve(root);
        let settings = load_json(&root.join("bfb.json"))?;
        let mut project = Project {
            root,
            settings,
            reference: Vec::new(),
            ladders: OnceLock::new(),
            fltused: OnceLock::new(),
            names: OnceLock::new(),
            identifiers: OnceLock::new(),
            extra_symbols: OnceLock::new(),
            retail_names_at: OnceLock::new(),
            called_rvas: OnceLock::new(),
            warm: Mutex::new(false),
        };
        project.reference = py::read_bytes(&project.path("binary", "local/reference/default.pe"))?;
        Ok(project)
    }

    /// The project root: $LTCG_ROOT, else the nearest folder at or above the working directory with bfb.json and tools/
    /// (the checkout tools/ltcg.py is run from, as the loop runs it: a scratch tree or bit's checkout works on itself),
    /// else the checkout this crate was built in.
    pub fn default_root() -> PathBuf {
        if let Some(r) = std::env::var_os("LTCG_ROOT") {
            return PathBuf::from(r);
        }
        if let Ok(here) = std::env::current_dir() {
            if let Some(root) = here.ancestors().find(|a| a.join("bfb.json").is_file() && a.join("tools").is_dir()) {
                return root.to_path_buf();
            }
        }
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
    }

    pub fn load_json(&self, path: &Path) -> R<Value> {
        load_json(path)
    }

    /// bfb.path(key, default).
    pub fn path(&self, key: &str, default: &str) -> PathBuf {
        let value = self.settings.get(key).and_then(|v| v.as_str()).unwrap_or(default);
        self.root.join(value)
    }

    /// bfb.WORK.
    pub fn bfb_work(&self) -> PathBuf {
        self.path("work", "local/bfb/auto")
    }

    /// bfb.RECORDS.
    pub fn records_dir(&self) -> PathBuf {
        self.path("records", "metadata/matching/records.jsonl")
    }

    /// bfb.extents(): {rva: size}.
    pub fn extents(&self) -> R<HashMap<i64, i64>> {
        let table = self.path("extents", "local/bfb/extents.json");
        if !table.exists() {
            let _ = self.engine_run(&["extents"], true)?;
        }
        let v = load_json(&table)?;
        let mut out = HashMap::new();
        if let Value::Object(map) = v {
            for (k, size) in map {
                out.insert(py::int16(&k)?, size.as_i64().unwrap_or(0));
            }
        }
        Ok(out)
    }

    /// bfb.records(): every record on disk, in file-name order (unreadable ones skipped).
    pub fn records(&self) -> Vec<Value> {
        // (the records table, one object a line, when `records` names a file)
        if self.records_dir().is_file() {
            return crate::tools::shell::read_record_values(&self.records_dir());
        }
        let mut paths = self.record_paths();
        paths.sort();
        use rayon::prelude::*;
        let read = |p: &PathBuf| -> Option<Value> {
            let text = String::from_utf8(std::fs::read(p).ok()?).ok()?;
            let text = if text.contains('\r') { text.replace("\r\n", "\n").replace('\r', "\n") } else { text };
            serde_json::from_str::<Value>(&text).ok()
        };
        // parsed in parallel, kept in file-name order
        paths.par_iter().map(read).collect::<Vec<_>>().into_iter().flatten().collect()
    }

    fn record_paths(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        if let Ok(dir) = std::fs::read_dir(self.records_dir()) {
            for entry in dir.flatten() {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                if name.starts_with("0x") && name.ends_with(".json") {
                    out.push(entry.path());
                }
            }
        }
        out
    }

    /// bfb.recorded(): the RVAs with a record.
    pub fn recorded(&self) -> HashSet<String> {
        if self.records_dir().is_file() {
            return crate::tools::shell::read_record_values(&self.records_dir())
                .iter()
                .filter_map(|v| v["rva"].as_str().map(String::from))
                .collect();
        }
        self.record_paths()
            .iter()
            .filter_map(|p| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
            .collect()
    }

    /// bfb.library(): RVAs names.json names.
    pub fn library(&self) -> R<HashSet<i64>> {
        let v = load_json(&self.path("names", "local/bfb/names.json"))?;
        let mut out = HashSet::new();
        if let Value::Object(map) = v {
            for (_, value) in map {
                out.insert(py::int16(value.as_str().unwrap_or(""))?);
            }
        }
        Ok(out)
    }

    /// names.json read now: {symbol: RVA}, in the file's order.
    pub fn names_now(&self) -> R<IndexMap<String, i64>> {
        let v = load_json(&self.path("names", "local/bfb/names.json"))?;
        let mut out = IndexMap::new();
        if let Value::Object(map) = v {
            for (k, value) in map {
                out.insert(k, py::int16(value.as_str().unwrap_or(""))?);
            }
        }
        Ok(out)
    }

    /// ltcg.named_rvas(): names.json, read once.
    pub fn named_rvas(&self) -> R<&HashMap<String, i64>> {
        if let Some(n) = self.names.get() {
            return Ok(n);
        }
        let names: HashMap<String, i64> = self.names_now()?.into_iter().collect();
        let _ = self.names.set(names);
        Ok(self.names.get().unwrap())
    }

    /// ltcg.named_identifiers().
    pub fn named_identifiers(&self) -> R<&HashSet<String>> {
        if let Some(n) = self.identifiers.get() {
            return Ok(n);
        }
        let mut found = HashSet::new();
        for key in self.named_rvas()?.keys() {
            if let Some(id) = identifier(key) {
                found.insert(id.to_string());
            }
        }
        let _ = self.identifiers.set(found);
        Ok(self.identifiers.get().unwrap())
    }

    /// Additional retail symbol -> RVA mappings from retail-names.tsv and data-owners.tsv (as wpl loads them),
    /// used by component LTCG so cleaned-up TUs using real C++ globals, vtables, and function names match wpl.
    pub fn extra_symbol_rvas(&self) -> &HashMap<String, i64> {
        self.extra_symbols.get_or_init(|| {
            let mut out: HashMap<String, i64> = HashMap::new();
            // 1. Function symbols from local/debugnames/retail-names.tsv (unique RVAs only, matching wpl.rs:5038-5054).
            let mut fn_at: HashMap<String, Option<i64>> = HashMap::new();
            if let Ok(text) = std::fs::read_to_string(self.root.join("local/debugnames/retail-names.tsv")) {
                for l in text.lines().skip(1) {
                    let c: Vec<&str> = l.split('\t').collect();
                    let Some(Ok(rva)) = c.first().map(|r| i64::from_str_radix(r.trim_start_matches("0x"), 16)) else {
                        continue;
                    };
                    let names = c
                        .get(6)
                        .into_iter()
                        .copied()
                        .chain(c.get(10).into_iter().flat_map(|a| a.split(['|', ',', ' '])));
                    for n in names.filter(|n| !n.is_empty() && *n != "-") {
                        let e = fn_at.entry(n.to_string()).or_insert(Some(rva));
                        if *e != Some(rva) {
                            *e = None;
                        }
                    }
                }
            }
            for (n, r) in fn_at {
                if let Some(rva) = r {
                    out.insert(n, rva);
                }
            }
            // 2. Data and vtable symbols from metadata/matching/data-owners.tsv (matching wpl.rs:2533-2589).
            let mut votes: HashMap<String, HashMap<i64, i64>> = HashMap::new();
            let mut direct: HashMap<String, HashMap<i64, i64>> = HashMap::new();
            if let Ok(text) = std::fs::read_to_string(self.root.join("metadata/matching/data-owners.tsv")) {
                for l in text.lines().skip(1) {
                    let c: Vec<&str> = l.split('\t').collect();
                    let (Some(va), Some(v), Some(sym), Some(off)) = (c.first(), c.get(2), c.get(4), c.get(5)) else {
                        continue;
                    };
                    let (Ok(va), Ok(v), Ok(off)) = (
                        i64::from_str_radix(va.trim_start_matches("0x"), 16),
                        v.parse::<i64>(),
                        off.parse::<i64>(),
                    ) else {
                        continue;
                    };
                    *votes.entry(sym.to_string()).or_default().entry(va - off - RETAIL_BASE).or_default() += v;
                    if off == 0 {
                        *direct.entry(sym.to_string()).or_default().entry(va - RETAIL_BASE).or_default() += v;
                    }
                }
            }
            for (s, m) in direct {
                votes.insert(s, m);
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
            let mut plain: HashMap<String, Option<i64>> = HashMap::new();
            for (s, &a) in &decorated {
                if let Some(n) = s
                    .strip_prefix('?')
                    .and_then(|r| r.split_once("@@3"))
                    .map(|(n, _)| n)
                    .filter(|n| !n.contains('@') && !n.starts_with('?'))
                {
                    let e = plain.entry(n.to_string()).or_insert(Some(a));
                    if *e != Some(a) {
                        *e = None;
                    }
                }
            }
            for (s, a) in decorated {
                out.insert(s, a);
            }
            for (n, a) in plain {
                if let Some(rva) = a {
                    out.entry(n).or_insert(rva);
                }
            }
            out
        })
    }

    /// Primary mangled/plain symbol per RVA from local/debugnames/retail-names.tsv (matching wpl.rs:2668-2677).
    pub fn retail_names_by_rva(&self) -> &HashMap<i64, String> {
        self.retail_names_at.get_or_init(|| {
            std::fs::read_to_string(self.root.join("local/debugnames/retail-names.tsv"))
                .unwrap_or_default()
                .lines()
                .skip(1)
                .filter_map(|l| {
                    let c: Vec<&str> = l.split('\t').collect();
                    Some((
                        i64::from_str_radix(c.first()?.trim_start_matches("0x"), 16).ok()?,
                        c.get(6).filter(|n| !n.is_empty() && **n != "-")?.to_string(),
                    ))
                })
                .collect()
        })
    }

    /// Every code RVA targeted by a direct branch (`b` / `bl`) anywhere in retail's code sections (matching wpl.rs:2724-2734).
    pub fn called_rvas(&self) -> &HashSet<i64> {
        self.called_rvas.get_or_init(|| {
            let mut called = HashSet::new();
            for s in pe_sections(&self.reference).into_iter().filter(|s| s.flags & CODE != 0) {
                for a in (s.va..s.va + s.rsize.min(s.vsize)).step_by(4) {
                    let idx = a as usize;
                    if idx + 4 <= self.reference.len() {
                        let w = u32::from_be_bytes(self.reference[idx..idx + 4].try_into().unwrap());
                        if w >> 26 == 18 && w & 2 == 0 {
                            let d = (w & 0x03ff_fffc) as i64;
                            called.insert(a + if d >= 0x0200_0000 { d - 0x0400_0000 } else { d });
                        }
                    }
                }
            }
            called
        })
    }

    /// ltcg.import_stubs(): {name: RVA} of the XEX's import stubs.
    pub fn import_stubs(&self) -> R<IndexMap<String, i64>> {
        let path = self.root.join("local/bfb/imports.json");
        if !path.exists() {
            return Ok(IndexMap::new());
        }
        let mut out = IndexMap::new();
        if let Value::Object(map) = load_json(&path)? {
            for (rva, r) in map {
                if r.get("kind").and_then(|k| k.as_str()) == Some("stub") {
                    let name = r.get("name").and_then(|n| n.as_str()).ok_or_else(|| PyErr::key("name"))?;
                    out.insert(name.to_string(), py::int16(&rva)?);
                }
            }
        }
        Ok(out)
    }

    /// ltcg.declared_asm().
    pub fn declared_asm(&self) -> R<HashSet<i64>> {
        if std::env::var_os("LTCG_NOASM").map_or(false, |v| !v.is_empty()) {
            return Ok(HashSet::new());
        }
        let mut out = HashSet::new();
        if let Some(rvas) = self.settings.get("uncompiled").and_then(|u| u.get("asm")).and_then(|a| a.get("rvas")) {
            if let Value::Array(items) = rvas {
                for r in items {
                    out.insert(py::int16(r.as_str().unwrap_or(""))?);
                }
            }
        }
        Ok(out)
    }

    /// The first compiler bfb.json lists.
    pub fn default_compiler(&self) -> String {
        // (LTCG_DEFAULT_COMPILER=label: another default, an experiment; retail's Rich header lists its LTCG objects
        // as built by 6021, none by 6130)
        if let Ok(v) = std::env::var("LTCG_DEFAULT_COMPILER") {
            return v;
        }
        self.settings
            .get("compilers")
            .and_then(|c| c.as_object())
            .and_then(|c| c.keys().next().cloned())
            .unwrap_or_default()
    }

    pub fn compiler_path(&self, label: &str) -> R<PathBuf> {
        let c = self.settings.get("compilers").and_then(|c| c.get(label)).and_then(|c| c.as_str());
        match c {
            Some(c) => Ok(self.root.join(c)),
            None => Err(PyErr::key(label)),
        }
    }

    pub fn string_list(&self, key: &str) -> Vec<String> {
        self.settings
            .get(key)
            .and_then(|v| v.as_array())
            .map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect())
            .unwrap_or_default()
    }

    /// bfb.text_range() (read from the reference's headers).
    pub fn text_range(&self) -> (i64, i64) {
        let head = &self.reference[..self.reference.len().min(0x1000)];
        let s = pe_sections(head).into_iter().find(|s| s.name == ".text").expect(".text");
        (s.va, s.va + s.vsize)
    }

    /// shell.ladders(pe): {name: RVA} of the register save/restore helpers (cached, as Python's default argument).
    pub fn ladders(&self, pe: &[u8]) -> &HashMap<String, i64> {
        self.ladders.get_or_init(|| {
            let mut cache = HashMap::new();
            let (start, end) = self.text_range();
            let body = py::slice(pe, start, end);
            for (prefix, first, second) in LADDERS {
                let mut needle = Vec::new();
                needle.extend_from_slice(&first.to_be_bytes());
                needle.extend_from_slice(&second.to_be_bytes());
                let hits: Vec<usize> = find_all(body, &needle).into_iter().filter(|h| h % 4 == 0).collect();
                if hits.len() == 1 {
                    for r in 14..32 {
                        cache.insert(format!("{}{}", prefix, r), start + hits[0] as i64 + 4 * (r - 14));
                    }
                }
            }
            for (prefix, first, second, r_start, r_end) in VMX_LADDERS {
                let mut needle = Vec::new();
                needle.extend_from_slice(&first.to_be_bytes());
                needle.extend_from_slice(&second.to_be_bytes());
                let hits: Vec<usize> = find_all(body, &needle).into_iter().filter(|h| h % 4 == 0).collect();
                if hits.len() == 1 {
                    for r in r_start..r_end {
                        cache.insert(format!("{}{}", prefix, r), start + hits[0] as i64 + 8 * (r - r_start));
                    }
                }
            }
            cache
        })
    }

    /// shell.fltused(pe).
    pub fn fltused(&self, pe: &[u8]) -> Option<i64> {
        *self.fltused.get_or_init(|| {
            let sections = pe_sections(pe);
            let data = sections.iter().find(|s| s.name == ".data").expect(".data");
            let body = py::slice(pe, data.va, data.va + data.rsize.min(data.vsize));
            let needle = [0u8, 0, 0x98, 0x75, 0, 0, 0x98, 0x73];
            let hits: Vec<usize> = find_all(body, &needle).into_iter().filter(|h| h % 4 == 0).collect();
            if hits.len() == 1 {
                Some(data.va + hits[0] as i64)
            } else {
                None
            }
        })
    }

    /// The Wine environment of a compile: the project's prefix, or $BFB_WINEPREFIX.
    pub fn environment(&self) -> Vec<(String, String)> {
        let prefix = match std::env::var("BFB_WINEPREFIX") {
            Ok(p) if !p.is_empty() => p,
            _ => self.root.join(self.settings.get("wineprefix").and_then(|v| v.as_str()).unwrap_or("")).to_string_lossy().into_owned(),
        };
        let mut env: Vec<(String, String)> = vec![
            ("PATH".into(), "/usr/bin:/bin".into()),
            ("HOME".into(), std::env::var("HOME").unwrap_or_default()),
            ("LANG".into(), "C.UTF-8".into()),
            ("WINEDEBUG".into(), "-all".into()),
            ("WINEDLLOVERRIDES".into(), "winemenubuilder.exe=d".into()),
            ("WINEPREFIX".into(), prefix),
        ];
        // (the build's private temporary directory, shell::use_private_tmpdir: never the shared /tmp)
        if let Ok(t) = std::env::var("TMPDIR") {
            env.push(("TMPDIR".into(), t));
        }
        env
    }

    /// ltcg.run: a Wine command's output, the prefix warmed first once a process (LTCG_WARM=0: the caller keeps the
    /// prefix's wineserver running; the warm-up's `wine cmd /c exit` is a fifth of a judgement)
    pub fn run(&self, command: &[String], cwd: &Path) -> R<String> {
        if std::env::var("LTCG_WARM").map_or(true, |v| v != "0") {
            let mut warm = self.warm.lock().unwrap();
            if !*warm {
                warm_wine(&self.environment());
                *warm = true;
            }
        }
        wine_run(command, cwd, &self.environment(), Some(600))
    }

    /// bfb.run: ``bfb-hs <command> --project bfb.json <args>`` (stdout).
    pub fn engine_run(&self, args: &[&str], check: bool) -> R<String> {
        let engine = match std::env::var("BFB_HS") {
            Ok(e) if !e.is_empty() => e,
            _ => which("bfb-hs").ok_or_else(|| {
                PyErr::new(
                    "SystemExit",
                    "bfb-hs not found: install it (byte-for-byte/haskell, cabal install exe:bfb-hs exe:bfb-author-hs) or set BFB_HS",
                )
            })?,
        };
        let project = self.root.join("bfb.json");
        let out = std::process::Command::new(&engine)
            .arg(args[0])
            .arg("--project")
            .arg(&project)
            .args(&args[1..])
            .current_dir(&self.root)
            .output()
            .map_err(|e| py::os_error(&e, Path::new(&engine)))?;
        let code = out.status.code().unwrap_or(-1);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        if check && code != 0 && code != 1 {
            let both = stdout.clone() + &String::from_utf8_lossy(&out.stderr);
            return Err(PyErr::new("SystemExit", format!("bfb-hs {} failed ({}):\n{}", args[0], code, py::tail_chars(&both, 3000))));
        }
        Ok(stdout)
    }
}

const LADDERS: [(&str, u32, u32); 4] = [
    ("__savegprlr_", 0xF9C1FF68, 0xF9E1FF70),
    ("__restgprlr_", 0xE9C1FF68, 0xE9E1FF70),
    ("__savefpr_", 0xD9CCFF70, 0xD9ECFF78),
    ("__restfpr_", 0xC9CCFF70, 0xC9ECFF78),
];

const VMX_LADDERS: [(&str, u32, u32, i64, i64); 4] = [
    ("__savevmx_", 0x3960FEE0, 0x7DCB61CE, 14, 32),
    ("__savevmx_", 0x3960FC00, 0x100B61CB, 64, 128),
    ("__restvmx_", 0x3960FEE0, 0x7DCB60CE, 14, 32),
    ("__restvmx_", 0x3960FC00, 0x100B60CB, 64, 128),
];

/// re.finditer(re.escape(needle), data): non-overlapping occurrences.
fn find_all(data: &[u8], needle: &[u8]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut at = 0;
    while at + needle.len() <= data.len() {
        match data[at..].windows(needle.len()).position(|w| w == needle) {
            Some(p) => {
                out.push(at + p);
                at += p + needle.len();
            }
            None => break,
        }
    }
    out
}

fn which(name: &str) -> Option<String> {
    let path = std::env::var("PATH").ok()?;
    for dir in path.split(':') {
        let candidate = Path::new(if dir.is_empty() { "." } else { dir }).join(name);
        if let Ok(m) = std::fs::metadata(&candidate) {
            use std::os::unix::fs::PermissionsExt;
            if m.is_file() && m.permissions().mode() & 0o111 != 0 {
                return Some(candidate.to_string_lossy().into_owned());
            }
        }
    }
    None
}

/// The identifier of a names.json symbol: ``?name@...`` or a plain C name.
pub fn identifier(key: &str) -> Option<&str> {
    static Q: OnceLock<Regex> = OnceLock::new();
    static C: OnceLock<Regex> = OnceLock::new();
    let q = Q.get_or_init(|| Regex::new(r"^\?([A-Za-z_]\w*)@").unwrap());
    let c = C.get_or_init(|| Regex::new(r"^([A-Za-z_]\w*)$").unwrap());
    if let Some(m) = q.captures(key) {
        return Some(m.get(1).unwrap().as_str());
    }
    c.captures(key).map(|m| m.get(1).unwrap().as_str())
}

/// Like ``identifier``, and also extracts the class/template/function name from MSVC constructors (``??0Class@...`` / ``??0?$Tmpl@...``),
/// destructors (``??1Class@...`` / ``??1?$Tmpl@...``), and function template specializations (``??$func@...``).
pub fn identifier_or_ctor_dtor(key: &str) -> Option<&str> {
    if let Some(id) = identifier(key) {
        return Some(id);
    }
    let rest = key
        .strip_prefix("??0")
        .or_else(|| key.strip_prefix("??1"))
        .or_else(|| key.strip_prefix("??$"))?;
    let head = rest.split('@').next().unwrap_or("");
    let id = head.strip_prefix("?$").unwrap_or(head);
    if !id.is_empty()
        && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !id.as_bytes()[0].is_ascii_digit()
    {
        Some(id)
    } else {
        None
    }
}

/// shell.code_section(pe, rva, size).
pub fn code_section(pe: &[u8], rva: i64, size: i64) -> Option<Section> {
    pe_sections(pe)
        .into_iter()
        .find(|s| s.flags & CODE != 0 && s.va <= rva && rva + size <= s.va + s.rsize.min(s.vsize))
}

/// shell.named(name, names): the RVA a symbol's name gives, or None.
pub fn named(name: &str, names: &HashMap<String, i64>) -> Option<i64> {
    static NAMED: OnceLock<Regex> = OnceLock::new();
    let re = NAMED.get_or_init(|| {
        Regex::new(r"^(?:(?:PTR_)?(?:sub|fn|FUN|LAB|dat|g|DAT|PTR|str|ref|off)_([0-9a-fA-F]+)|(?:PTR|s)_\w+_([0-9a-fA-F]{8}))$")
            .unwrap()
    });
    let base: &str = if let Some(rest) = name.strip_prefix('?') {
        rest.split('@').next().unwrap_or("")
    } else if name.starts_with('_') && !name.starts_with("__") {
        &name[1..]
    } else {
        name
    };
    if names.contains_key(name) || names.contains_key(base) {
        return names.get(name).or_else(|| names.get(base)).copied();
    }
    let m = re.captures(base)?;
    let digits = m.get(1).or_else(|| m.get(2)).unwrap().as_str();
    let value = i128::from_str_radix(digits, 16).unwrap_or(i128::MAX);
    let value = if value >= RETAIL_BASE as i128 { value - RETAIL_BASE as i128 } else { value };
    Some(value.clamp(i64::MIN as i128, i64::MAX as i128) as i64)
}

/// shell.directives(text): {name: RVA} of ``// @address`` lines.
pub fn directives(text: &str) -> R<IndexMap<String, i64>> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"//[ \t]*@address[ \t]+(-?0x[0-9a-fA-F]+)[ \t]+(\S+)").unwrap());
    let mut out = IndexMap::new();
    for m in re.captures_iter(text) {
        out.insert(m[2].to_string(), py::int16(&m[1])?);
    }
    Ok(out)
}

/// Record RVAs listed on a unit's header comment (``// lib/stem.obj: from the records 0x...``).
pub fn unit_records(text: &str) -> Vec<i64> {
    let mut out = Vec::new();
    for line in text.lines().take(5) {
        if let Some((_, rest)) = line.split_once("from the records ") {
            for tok in rest.split_whitespace() {
                if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                    if let Ok(rva) = i64::from_str_radix(hex, 16) {
                        out.push(rva);
                    }
                }
            }
            break;
        }
    }
    out
}

/// shell.mapped(pe): the PE loaded at its base (each section at its RVA).
pub fn mapped(pe: &[u8]) -> Vec<u8> {
    let sections = pe_sections(pe);
    let size = sections.iter().map(|s| s.va + s.vsize).max().unwrap_or(0).max(0) as usize;
    let mut image = vec![0u8; size];
    let e = u32::from_le_bytes([pe[0x3C], pe[0x3D], pe[0x3E], pe[0x3F]]) as i64;
    let headers = py::slice(pe, e + 24 + 60, e + 24 + 64);
    let headers = u32::from_le_bytes([headers[0], headers[1], headers[2], headers[3]]) as i64;
    assign(&mut image, 0, headers, py::slice(pe, 0, headers));
    for s in &sections {
        let n = s.rsize.min(s.vsize);
        let chunk = py::slice(pe, s.raw, s.raw + n).to_vec();
        assign(&mut image, s.va, s.va + n, &chunk);
    }
    image
}

/// image[start:stop] = data (a bytearray slice assignment: the image grows or shrinks when the lengths differ).
fn assign(image: &mut Vec<u8>, start: i64, stop: i64, data: &[u8]) {
    let n = image.len() as i64;
    let fix = |i: i64| if i < 0 { (i + n).max(0) } else { i.min(n) };
    let a = fix(start) as usize;
    let b = (fix(stop) as usize).max(a);
    image.splice(a..b, data.iter().copied());
}

/// shell.coff(parts, symbols): a PowerPC COFF object.
pub struct Part {
    pub name: String,
    pub data: Vec<u8>,
    pub uninitialized: u32,
    pub flags: u32,
    pub comdat: Option<String>,
}

pub fn coff(parts: &[Part], symbols: &[(String, i16, u32)]) -> Vec<u8> {
    let mut strings: Vec<u8> = vec![0, 0, 0, 0];
    let name_field = |name: &str, short_only: bool, strings: &mut Vec<u8>| -> Vec<u8> {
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
            let mut f = format!("/{}", offset).into_bytes();
            f.resize(8, 0);
            f
        } else {
            let mut f = vec![0, 0, 0, 0];
            f.extend_from_slice(&(offset as u32).to_le_bytes());
            f
        }
    };
    let header_size = 20 + 40 * parts.len();
    let (mut body, mut headers, mut cursor) = (Vec::new(), Vec::new(), header_size);
    for p in parts {
        let size = if !p.data.is_empty() { p.data.len() as u32 } else { p.uninitialized };
        let pointer = if !p.data.is_empty() { cursor as u32 } else { 0 };
        headers.extend(name_field(&p.name, true, &mut strings));
        for v in [0u32, 0, size, pointer, 0, 0] {
            headers.extend_from_slice(&v.to_le_bytes());
        }
        headers.extend_from_slice(&0u16.to_le_bytes());
        headers.extend_from_slice(&0u16.to_le_bytes());
        headers.extend_from_slice(&p.flags.to_le_bytes());
        if !p.data.is_empty() {
            body.extend_from_slice(&p.data);
            cursor += p.data.len();
        }
    }
    let (mut table, mut count) = (Vec::new(), 0u32);
    let symbol = |table: &mut Vec<u8>, field: Vec<u8>, value: u32, section: i16, kind: u16, class: u8, aux: u8| {
        table.extend(field);
        table.extend_from_slice(&value.to_le_bytes());
        table.extend_from_slice(&section.to_le_bytes());
        table.extend_from_slice(&kind.to_le_bytes());
        table.push(class);
        table.push(aux);
    };
    for (index, p) in parts.iter().enumerate() {
        if let Some(comdat) = &p.comdat {
            let f = name_field(&p.name, false, &mut strings);
            symbol(&mut table, f, 0, index as i16 + 1, 0, 3, 1);
            table.extend_from_slice(&(p.data.len() as u32).to_le_bytes());
            table.extend_from_slice(&0u16.to_le_bytes());
            table.extend_from_slice(&0u16.to_le_bytes());
            table.extend_from_slice(&0u32.to_le_bytes());
            table.extend_from_slice(&0u16.to_le_bytes());
            table.push(1);
            table.extend_from_slice(&[0, 0, 0]);
            let f = name_field(comdat, false, &mut strings);
            symbol(&mut table, f, 0, index as i16 + 1, 0x20, 2, 0);
            count += 3;
        }
    }
    for (name, part, offset) in symbols {
        let f = name_field(name, false, &mut strings);
        symbol(&mut table, f, *offset, part + 1, 0, 2, 0);
        count += 1;
    }
    let n = strings.len() as u32;
    strings[0..4].copy_from_slice(&n.to_le_bytes());
    let mut out = Vec::new();
    out.extend_from_slice(&0x1F2u16.to_le_bytes());
    out.extend_from_slice(&(parts.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&((header_size + body.len()) as u32).to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend(headers);
    out.extend(body);
    out.extend(table);
    out.extend(strings);
    out
}

/// shell.wine_run: the output (stdout then stderr, as text without carriage returns), written to a file.
pub fn wine_run(command: &[String], cwd: &Path, environment: &[(String, String)], timeout: Option<u64>) -> R<String> {
    let path = std::env::temp_dir().join(format!(
        "ltcg-rs-{}-{}.out",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0)
    ));
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .open(&path)
        .map_err(|e| py::os_error(&e, &path))?;
    let _ = std::fs::remove_file(&path); // TemporaryFile: unlinked at once, read through the handle
    let err = file.try_clone().map_err(|e| py::os_error(&e, &path))?;
    let mut reader = file.try_clone().map_err(|e| py::os_error(&e, &path))?;
    let prog_buf;
    let prog = if command.first().map(|s| s.as_str()) == Some("wine") {
        if let Some(wibo) = crate::tools::shell::resolve_wibo() {
            prog_buf = wibo.to_string_lossy().into_owned();
            prog_buf.as_str()
        } else {
            &command[0]
        }
    } else {
        &command[0]
    };
    let mut cmd = std::process::Command::new(prog);
    cmd.args(&command[1..])
        .current_dir(cwd)
        .env_clear()
        .envs(environment.iter().map(|(k, v)| (k.as_str(), v.as_str())))
        .stdin(std::process::Stdio::null())
        .stdout(file)
        .stderr(err);
    let mut child = cmd.spawn().map_err(|e| py::os_error(&e, Path::new(prog)))?;
    let started = std::time::Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if let Some(t) = timeout {
                    if started.elapsed().as_secs() >= t {
                        let _ = child.kill();
                        let _ = child.wait();
                        let shown: Vec<String> = command.iter().map(|c| py::repr(c)).collect();
                        return Err(PyErr::new(
                            "subprocess.TimeoutExpired",
                            format!("Command '[{}]' timed out after {} seconds", shown.join(", "), t),
                        ));
                    }
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            Err(e) => return Err(py::os_error(&e, Path::new(prog))),
        }
    }
    use std::io::{Read, Seek, SeekFrom};
    let mut data = Vec::new();
    reader.seek(SeekFrom::Start(0)).map_err(|e| py::os_error(&e, &path))?;
    reader.read_to_end(&mut data).map_err(|e| py::os_error(&e, &path))?;
    Ok(String::from_utf8_lossy(&data).replace('\r', ""))
}

/// shell.warm_wine: the prefix's wineserver (kept 300 s) and desktop, started detached.
pub fn warm_wine(environment: &[(String, String)]) {
    if crate::tools::shell::resolve_wibo().is_some() {
        return;
    }
    for args in [vec!["wineserver", "-p300"], vec!["wine", "cmd", "/c", "exit"]] {
        let _ = std::process::Command::new("setsid")
            .args(&args)
            .env_clear()
            .envs(environment.iter().map(|(k, v)| (k.as_str(), v.as_str())))
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status();
    }
}

/// ltcg.windows(path): the path as Wine's Z: drive names it (resolved).
pub fn windows(path: &Path) -> String {
    format!("Z:{}", py::resolve(path).to_string_lossy().replace('/', "\\"))
}
