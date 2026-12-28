//! Port of the removed tools/ltcg.py: link-time code generation components for the Xbox 360, a caller built with its callees.
//!
//! A component is the target's source and its callees' sources compiled with /GL (every member definition
//! __declspec(noinline)) and linked twice with the XDK linker's /LTCG at 0x83400000 (a probe link names what the
//! component does not define; a stub object then defines it: functions as a `blr` each, thread-local variables in
//! a .tls blob, other data as absolute symbols at retail's addresses). The target's linked code is compared with
//! retail at the target's address, branches and the component's own literals retargeted to retail's.
//!
//!     let ltcg = Ltcg::open(&Project::default_root())?;
//!     let result = ltcg.build(rva, &sources, None, false, None)?;   // ltcg.build: {"rva", "status", ...}
//!
//! The program (src/bin/ltcg.rs) takes tools/ltcg.py's command line and prints what it prints:
//!     ltcg <target rva> <target source> [callee source ... | none] [--diff] [--record] [--keep]
//!     ltcg batch --ready FILE [--jobs N] [--out FILE] [--cpp-only] [--record]
//!     ltcg propagated [--jobs N]
//!     ltcg scores [--jobs N] [--limit N]
//!     ltcg many --list FILE [--jobs N] [--out FILE]     (rows `rva` = the record's component, or `rva source
//!                                                         default|none|callee ...`; nothing recorded)
//!     ltcg escapes [NAME|0xADDRESS ...]                 (where retail lets a datum's address escape; alias.rs)
//! The project root is $LTCG_ROOT, else the checkout around the working directory, else the one the crate was built in.
//!
//! What the component adds to reproduce the whole program retail was generated from (each measured against every
//! recorded component, 10-03):
//! - retail's pooled constants for the target and its callees, one section per base (pool.rs);
//! - retail's address-taken globals and TLS slots, with a fallback build without them (alias.rs, build_best);
//! - every callee /EXPORT'ed, so LTCG cannot specialize it for the target alone (LTCG_EXPORT_CALLEES=0 or
//!   `// @ltcg-noexport-callees` turns it off);
//! - members bound by `// @address` marked noinline and their calls retargeted like names.json's;
//! - `// @ltcg-opaque NAME ...`: the callee sources defining NAME compiled as native code (LTCG knows nothing of
//!   their registers or side effects); `// @ltcg-opaque-regs NAME ...`: their bodies known but not their registers,
//!   called with the standard convention (opaque.rs); `// @ltcg-burn-regs NAME ...`: the same through a /GL call that
//!   writes no memory, so what the caller knows of memory survives the call (opaque.rs, 0x40a970); `// @ltcg-clobber-mem
//!   NAME ...`: the reverse, a store through an unknown pointer, registers known but memory not (opaque.rs, 0x318f30).

pub mod cli;
pub mod pool;
pub mod compare;
pub mod project;
pub mod py;
pub mod source;
pub mod ifstub;
pub mod alias;
pub mod opaque;
pub mod opaque_calls;

use compare::{Linked, BASE, SEH_HANDLER};
use indexmap::IndexMap;
use project::{Part, Project, RETAIL_BASE};
use py::{hex, PyErr, R};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

pub use project::Project as LtcgProject;

/// tools/ltcg.py with its project loaded.
pub struct Ltcg {
    pub project: Project,
    /// funclet_parents, read once.
    funclets: std::sync::OnceLock<BTreeMap<i64, i64>>,
    /// probe links by target and object contents: the no-alias retry links the same objects again
    probes: std::sync::Mutex<HashMap<String, (String, String)>>,
}

/// The stages of the automatic author, in its order: (language, narrow).
pub const STAGES: [(&str, bool); 4] = [("c++", false), ("c++", true), ("c", false), ("c", true)];

fn suffix(language: &str) -> &'static str {
    if language == "c++" {
        ".cpp"
    } else {
        ".c"
    }
}

fn env_true(name: &str) -> bool {
    std::env::var_os(name).map_or(false, |v| !v.is_empty())
}

/// LTCG_STOCK=1: the build as before 2026-10-01 (no object cache, the stock linker, an XEX).
fn stock() -> bool {
    std::env::var("LTCG_STOCK").map_or(false, |v| v == "1")
}

fn name_of(path: &Path) -> String {
    path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

fn stem_of(path: &Path) -> String {
    path.file_stem().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

fn get<'a>(v: &'a Value, key: &str) -> Option<&'a Value> {
    v.as_object().and_then(|m| m.get(key))
}

/// Python truthiness of a JSON value.
fn truthy(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(Value::Number(n)) => n.as_f64().map_or(false, |f| f != 0.0),
        Some(Value::String(s)) => !s.is_empty(),
        Some(Value::Array(a)) => !a.is_empty(),
        Some(Value::Object(o)) => !o.is_empty(),
    }
}

/// The strings of a JSON list (calls, registers).
fn strings(v: Option<&Value>) -> Vec<String> {
    v.and_then(|v| v.as_array())
        .map(|a| a.iter().map(|x| x.as_str().map(String::from).unwrap_or_else(|| x.to_string())).collect())
        .unwrap_or_default()
}

/// The result of a component build (ltcg.build): its JSON, in Python's key order.
pub type BuildResult = Map<String, Value>;

/// A pool of ``jobs`` workers over ``items``; results are handed to ``consume`` in the items' order as soon as
/// they are ready (concurrent.futures.ThreadPoolExecutor(jobs).map).
pub fn ordered_map<T: Send, U: Send>(
    jobs: i64,
    items: Vec<T>,
    f: impl Fn(T) -> U + Sync,
    mut consume: impl FnMut(usize, U) -> R<()>,
) -> R<()> {
    if jobs <= 0 {
        return Err(PyErr::new("ValueError", "max_workers must be greater than 0"));
    }
    let total = items.len();
    let queue = std::sync::Mutex::new(items.into_iter().enumerate().collect::<std::collections::VecDeque<_>>());
    let (send, receive) = std::sync::mpsc::channel::<(usize, U)>();
    let mut outcome = Ok(());
    std::thread::scope(|scope| {
        for _ in 0..(jobs as usize).min(total.max(1)) {
            let send = send.clone();
            let queue = &queue;
            let f = &f;
            scope.spawn(move || loop {
                let next = queue.lock().unwrap().pop_front();
                match next {
                    Some((i, item)) => {
                        if send.send((i, f(item))).is_err() {
                            break;
                        }
                    }
                    None => break,
                }
            });
        }
        drop(send);
        let mut pending: BTreeMap<usize, U> = BTreeMap::new();
        let mut next = 0;
        for (i, u) in receive.iter() {
            pending.insert(i, u);
            while let Some(u) = pending.remove(&next) {
                if outcome.is_ok() {
                    if let Err(e) = consume(next, u) {
                        outcome = Err(e);
                    }
                }
                next += 1;
            }
        }
    });
    outcome
}

impl Ltcg {
    pub fn open(root: &Path) -> R<Ltcg> {
        Ok(Ltcg { project: Project::open(root)?, funclets: std::sync::OnceLock::new(), probes: std::sync::Mutex::new(HashMap::new()) })
    }

    /// ltcg.WORK: local/bfb/ltcg.
    pub fn work_root(&self) -> PathBuf {
        self.project.root.join("local/bfb/ltcg")
    }

    fn reference(&self) -> &[u8] {
        &self.project.reference
    }

    pub fn flags_of(&self, text: &str) -> Vec<String> {
        source::flags_of(text)
    }

    pub fn compiler_of(&self, text: &str) -> String {
        source::compiler_of(text, &self.project.default_compiler())
    }

    /// ltcg.compile_sources: {source: object} of every source compiled with its own flags and /GL (cached objects
    /// copied in); an error when one does not compile.
    pub fn compile_sources(&self, sources: &[PathBuf], work: &Path) -> R<IndexMap<PathBuf, PathBuf>> {
        self.compile_sources_opaque(sources, work, &HashSet::new())
    }

    /// ``compile_sources`` with the sources in ``opaque`` compiled as native code (no /GL): LTCG then knows nothing
    /// of their bodies (registers, side effects), as `// @ltcg-opaque` asks.
    pub fn compile_sources_opaque(&self, sources: &[PathBuf], work: &Path, opaque: &HashSet<PathBuf>) -> R<IndexMap<PathBuf, PathBuf>> {
        let p = &self.project;
        let prelude = p.bfb_work().join("prelude");
        let include_dirs: Vec<PathBuf> = p.string_list("include").into_iter().map(|i| p.root.join(i)).collect();
        let mut includes = vec![format!("/I{}", project::windows(&prelude))];
        for dir in &include_dirs {
            includes.push(format!("/I{}", project::windows(dir)));
        }
        let mut groups: IndexMap<(Vec<String>, String), Vec<PathBuf>> = IndexMap::new();
        for source in sources {
            let text = py::read_text(source)?;
            let mut flags = self.flags_of(&text);
            if opaque.contains(source) {
                flags.push("/noGL".into());
            }
            groups.entry((flags, self.compiler_of(&text))).or_default().push(source.clone());
        }
        let mut objects: IndexMap<PathBuf, PathBuf> = IndexMap::new();
        // LTCG_NO_CACHE=1: every source compiled cold (acceptance builds). local/ltcg-cache (v1) is retired (stale
        // .obj left on failed compile); v2 is retired (missed angle-bracket #include <...> headers and compiler binary
        // hashes).
        let cold = std::env::var("LTCG_NO_CACHE").map_or(false, |v| v == "1");
        let run_cache = std::env::var("LTCG_RUN_CACHE").ok().filter(|s| !s.is_empty()).map(PathBuf::from);
        let cache = if stock() {
            None
        } else if cold {
            run_cache
        } else {
            Some(p.root.join("local/ltcg-cache-v3"))
        };
        let prelude_text = py::read_bytes(&prelude.join("ghidra.h"))?;
        let base_flags = p.string_list("base_flags");
        let mut search_dirs = Vec::with_capacity(1 + include_dirs.len());
        search_dirs.push(prelude.clone());
        search_dirs.extend(include_dirs.iter().cloned());
        let include_memo = IncludeMemo::new(&p.root, &search_dirs);
        let mut compiler_info: HashMap<String, (String, String)> = HashMap::new();
        if cache.is_some() {
            for (_, label) in groups.keys() {
                if !compiler_info.contains_key(label) {
                    let cpath = p.compiler_path(label)?;
                    let crel = cpath.strip_prefix(&p.root).unwrap_or(&cpath).to_string_lossy().into_owned();
                    let cfp = compiler_fingerprint(&cpath)?;
                    compiler_info.insert(label.clone(), (crel, cfp));
                }
            }
        }
        let key = |source: &Path, flags: &[String], label: &str| -> R<String> {
            let mut data = name_of(source).into_bytes();
            data.push(0);
            data.extend(py::read_bytes(source)?);
            let (compiler_rel, compiler_fp) = compiler_info
                .get(label)
                .ok_or_else(|| PyErr::key(label))?;
            data.extend(py::dumps(&json!([flags, label, base_flags, compiler_rel, compiler_fp]), None, false).into_bytes());
            data.extend_from_slice(&prelude_text);
            // Every transitive header included via "..." or <...> across the file's directory and /I search_dirs:
            data.extend(include_memo.digest(source));
            Ok(py::sha256_hex(&data))
        };
        for (n, ((flags, label), members)) in groups.iter().enumerate() {
            // objects from the older XDK compilers are native code in retail: their /GL intermediate code cannot be read by
            // the 6130 linker that links the image (rk01, 10-02: Rockall under xdk2110 is 0 diff compiled native, 9 bytes
            // off when 6130's link re-generates it). The cache key marks the native build.
            let opaque_group = flags.iter().any(|f| f == "/noGL");
            let native = NATIVE_LABELS.contains(&label.as_str()) || opaque_group;
            let flags: Vec<String> = flags.iter().filter(|f| *f != "/noGL" && !(native && f.eq_ignore_ascii_case("/GL"))).cloned().collect();
            let flags = &flags;
            let keyflags: Vec<String> = if native { flags.iter().cloned().chain(std::iter::once("/noGL".to_string())).collect() } else { flags.clone() };
            let output = work.join(format!("tu{}", n));
            py::mkdir_p(&output)?;
            // one object file per member: two members with one stem would compile to the same path
            let mut stems = HashSet::new();
            for source in members {
                if !stems.insert(stem_of(source)) {
                    return Err(PyErr::new("RuntimeError", format!("{}: two sources named {} in one compile group", name_of(source), stem_of(source))));
                }
            }
            use rayon::prelude::*;
            let member_results: Vec<R<(PathBuf, Option<PathBuf>)>> = members
                .par_iter()
                .map(|source| {
                    let cached = match &cache {
                        Some(c) => Some(c.join(key(source, &keyflags, label)? + ".obj")),
                        None => None,
                    };
                    match cached {
                        Some(c) if c.exists() => {
                            let obj = output.join(stem_of(source) + ".obj");
                            py::copyfile(&c, &obj)?;
                            Ok((source.clone(), Some(obj)))
                        }
                        _ => Ok((source.clone(), None)),
                    }
                })
                .collect();
            let mut pending = Vec::new();
            for res in member_results {
                let (source, maybe_obj) = res?;
                match maybe_obj {
                    Some(obj) => {
                        objects.insert(source, obj);
                    }
                    None => pending.push(source),
                }
            }
            if pending.is_empty() {
                continue;
            }
            // cl.exe leaves an existing object in place when the compile fails: remove each output first, so an object
            // found after the compile can only be this compile's
            for source in &pending {
                let obj = output.join(stem_of(source) + ".obj");
                if obj.exists() {
                    std::fs::remove_file(&obj).map_err(|e| py::os_error(&e, &obj))?;
                }
            }
            let mut command = vec!["wine".to_string(), p.compiler_path(label)?.to_string_lossy().into_owned()];
            command.extend(p.string_list("base_flags").into_iter().filter(|f| !(native && f.eq_ignore_ascii_case("/GL"))));
            command.extend(flags.iter().cloned());
            if !native {
                command.push("/GL".into());
            }
            command.extend(includes.iter().cloned());
            command.push(format!("/Fo{}\\", project::windows(&output)));
            // LTCG_JOBS=N (default 1): the group's sources split over N compiler runs at once (the judge's cold
            // builds). Each source compiles to its own object either way (/GL: its own intermediate code; no compile
            // sees another source), and the objects go to the link in group and member order below, as they do one
            // run at a time: the program linked is the same, only the wall time changes
            let jobs = std::env::var("LTCG_JOBS").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(1).clamp(1, 32).min(pending.len());
            let chunks: Vec<&[PathBuf]> = pending.chunks((pending.len() + jobs - 1) / jobs).collect();
            let with_sources = |chunk: &[PathBuf]| -> Vec<String> {
                let mut c = command.clone();
                c.extend(chunk.iter().map(|s| project::windows(s)));
                c
            };
            let logs: Vec<R<String>> = if chunks.len() == 1 {
                vec![p.run(&with_sources(chunks[0]), &output)]
            } else {
                std::thread::scope(|s| {
                    let handles: Vec<_> = chunks
                        .iter()
                        .map(|chunk| {
                            let cmd = with_sources(chunk);
                            let out = output.clone();
                            s.spawn(move || p.run(&cmd, &out))
                        })
                        .collect();
                    handles.into_iter().map(|h| h.join().unwrap_or_else(|_| Err(PyErr::new("RuntimeError", "a compile thread panicked")))).collect()
                })
            };
            let mut log = String::new();
            for l in logs {
                log.push_str(&l?);
                log.push('\n');
            }
            for source in &pending {
                let obj = output.join(stem_of(source) + ".obj");
                if !obj.exists() {
                    let errors: Vec<&str> = py::splitlines(&log).into_iter().filter(|l| l.contains("error")).collect();
                    return Err(PyErr::new(
                        "RuntimeError",
                        format!("{} does not compile:\n{}", name_of(source), py::tail_chars(&errors.join("\n"), 1500)),
                    ));
                }
                objects.insert(source.clone(), obj.clone());
                if let Some(c) = &cache {
                    // written under a temporary name, then renamed: another build may be reading it
                    py::mkdir_p(c)?;
                    let entry = c.join(key(source, &keyflags, label)? + ".obj");
                    let partial = c.join(format!("{}.{}-{}.tmp", name_of(&entry), std::process::id(), thread_ident()));
                    py::copyfile(&obj, &partial)?;
                    std::fs::rename(&partial, &entry).map_err(|e| py::os_error(&e, &partial))?;
                }
            }
        }
        // in group and member order, cached or not, as before the cache: the link order follows it, and LTCG code
        // generation can depend on it (0x3dc918 linked a mismatch with its target compiled and its callee cached)
        let mut ordered: IndexMap<PathBuf, PathBuf> = IndexMap::new();
        for members in groups.values() {
            for source in members {
                if !ordered.contains_key(source) {
                    ordered.insert(source.clone(), objects[source].clone());
                }
            }
        }
        Ok(ordered)
    }

    /// fastlink.linker(): the patched linker (rebuilt when its stamp is stale), or None.
    fn fast_linker(&self) -> Option<PathBuf> {
        let root = &self.project.root;
        crate::tools::shell::fastlink::linker(&root.join("local/xdk/XDK/bin/win32"), &root.join("local/xdk-fastlink"))
    }

    /// ltcg.link: (log, map text) of an /LTCG link of ``objects`` into ``name``.pe.
    pub fn link(&self, objects: &[PathBuf], target: &str, work: &Path, name: &str) -> R<(String, String)> {
        self.link_with(objects, target, work, name, &[])
    }

    /// ``link`` with more linker options (`/EXPORT:` of callees).
    pub fn link_with(&self, objects: &[PathBuf], target: &str, work: &Path, name: &str, extra: &[String]) -> R<(String, String)> {
        for stale in [format!("{}.pe", name), format!("{}.map", name), format!("{}.xex", name)] {
            let _ = std::fs::remove_file(work.join(stale));
        }
        let stock = stock();
        let linker = if stock { None } else { self.fast_linker() };
        let linker = linker.unwrap_or_else(|| self.project.root.join("local/xdk/XDK/bin/win32").join("link.exe"));
        let mut command: Vec<String> = vec!["wine".into(), linker.to_string_lossy().into_owned()];
        for a in ["/NOLOGO", "/LTCG", "/DLL", "/NOENTRY", "/NODEFAULTLIB"] {
            command.push(a.into());
        }
        command.push(format!("/BASE:{:#x}", BASE));
        command.push("/OPT:NOICF".into());
        command.push("/OPT:REF".into());
        command.push(format!("/INCLUDE:{}", target));
        command.push(format!("/MAP:{}.map", name));
        if stock {
            command.push(format!("/OUT:{}.xex", name));
            command.push(format!("/PE:{}.pe", name));
        } else {
            command.push("/XEX:NO".into());
            command.push(format!("/OUT:{}.pe", name));
        }
        if name == "probe" {
            command.push("/FORCE:UNRESOLVED".into());
        }
        command.extend(extra.iter().cloned());
        command.extend(objects.iter().map(|o| project::windows(o)));
        let log = self.project.run(&command, work)?;
        let map = work.join(format!("{}.map", name));
        let mapped = if map.exists() { py::read_text_replace(&map)? } else { String::new() };
        Ok((log, mapped))
    }

    /// ltcg.stubs: an object defining every name outside the component. (object path, {stub name: retail RVA},
    /// [names with no address]).
    pub fn stubs(
        &self,
        names: &BTreeSet<String>,
        pe: &[u8],
        known: &HashMap<String, i64>,
        work: &Path,
    ) -> R<(PathBuf, IndexMap<String, i64>, Vec<String>)> {
        let sections = crate::pe::pe_sections(pe);
        let code: Vec<(i64, i64)> = sections.iter().filter(|s| s.flags & 0x20 != 0).map(|s| (s.va, s.va + s.vsize)).collect();
        let tls = sections
            .iter()
            .find(|s| s.name == ".tls")
            .ok_or_else(|| PyErr::new("StopIteration", ""))?
            .clone();
        let (mut functions, mut thread, mut absolute, mut missing) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut where_: IndexMap<String, i64> = IndexMap::new();
        for name in names {
            if name == "_tls_index" {
                continue;
            }
            let mut rva = project::named(name, known);
            if rva.is_none() {
                rva = self.project.ladders(&self.project.reference).get(name).copied();
            }
            if rva.is_none() && name == "_fltused" {
                rva = self.project.fltused(pe);
            }
            let rva = match rva {
                Some(r) => r,
                None => {
                    missing.push(name.clone());
                    continue;
                }
            };
            where_.insert(name.clone(), rva);
            if code.iter().any(|(a, b)| *a <= rva && rva < *b) {
                functions.push(name.clone());
            } else if tls.va <= rva && rva < tls.va + tls.vsize {
                thread.push((name.clone(), rva - tls.va));
            } else {
                absolute.push((name.clone(), rva));
            }
        }
        let mut body: Vec<u8> = Vec::new();
        let mut function_symbols: Vec<(String, i16, u32)> = Vec::new();
        let assembly = self.project.declared_asm()?;
        let extents = self.project.extents()?;
        let listed: Vec<String> = if functions.is_empty() { vec!["bfb_stub_padding".into()] } else { functions };
        for name in &listed {
            function_symbols.push((name.clone(), 0, body.len() as u32));
            let rva = where_.get(name).copied();
            match rva {
                Some(r) if assembly.contains(&r) => {
                    let size = extents.get(&r).copied().unwrap_or(0);
                    if size == 0 || size % 4 != 0 || project::code_section(pe, r, size).is_none() {
                        return Err(PyErr::new("ValueError", format!("declared assembly {} has no valid code extent", hex(r))));
                    }
                    body.extend_from_slice(py::slice(pe, r, r + size));
                }
                _ => body.extend_from_slice(&[0x4e, 0x80, 0x00, 0x20]),
            }
        }
        let parts = vec![
            Part { name: ".text".into(), data: body, uninitialized: 0, flags: 0x60500020, comdat: None },
            Part { name: ".tls".into(), data: vec![0; tls.vsize.max(4) as usize], uninitialized: 0, flags: 0xC0300040, comdat: None },
            Part { name: ".data".into(), data: vec![0; 4], uninitialized: 0, flags: 0xC0300040, comdat: None },
        ];
        let mut defined = function_symbols;
        defined.extend(thread.iter().map(|(n, o)| (n.clone(), 1i16, *o as u32)));
        defined.push(("_tls_index".into(), 2, 0));
        let mut obj = project::coff(&parts, &defined);
        if !absolute.is_empty() {
            let pairs: Vec<(String, i64)> = absolute.iter().map(|(n, r)| (n.clone(), RETAIL_BASE + r)).collect();
            obj = add_absolute(&obj, &pairs);
        }
        let path = work.join("stubs.obj");
        py::write_bytes(&path, &obj)?;
        Ok((path, where_, missing))
    }

    /// The data the component names (stubbed at ``where_``) whose address its alias unit takes, (name,
    /// thread-local) in name order (alias.rs: LTCG_ALIAS and the sources' `@ltcg-alias` / `@ltcg-noalias`).
    pub fn alias_names(&self, texts: &[String], where_: &IndexMap<String, i64>, pe: &[u8]) -> R<Vec<(String, bool)>> {
        let mode = alias::mode();
        if mode == alias::Mode::Off {
            return Ok(Vec::new());
        }
        let d = alias::directives(texts);
        if d.none {
            return Ok(Vec::new());
        }
        let sections = crate::pe::pe_sections(pe);
        let code: Vec<(i64, i64)> = sections.iter().filter(|s| s.flags & 0x20 != 0).map(|s| (s.va, s.va + s.vsize)).collect();
        let tls = sections.iter().find(|s| s.name == ".tls").map(|s| (s.va, s.va + s.vsize));
        let escapes = if mode == alias::Mode::Retail { Some(alias::escaped(pe, &self.project.extents()?)) } else { None };
        let mut out = Vec::new();
        for (name, &rva) in where_ {
            if code.iter().any(|(a, b)| *a <= rva && rva < *b) || !alias::plain(name) || name.starts_with("__") {
                continue;
            }
            let thread = tls.map_or(false, |(a, b)| a <= rva && rva < b);
            // read-only data (retail's constants) never changes: whether its address is taken does not matter to
            // retail's code, and a source that declares it as plain data would reload it
            let writable = sections.iter().any(|s| s.flags & 0x8000_0000 != 0 && s.va <= rva && rva < s.va + s.vsize);
            let chosen = d.all
                || mode == alias::Mode::All
                || d.add.contains(name)
                || writable && escapes.map_or(false, |e| {
                    if thread {
                        e.tls.contains(&(rva - tls.unwrap().0))
                    } else {
                        e.absolute.contains(&(rva + RETAIL_BASE))
                    }
                });
            if chosen && !d.remove.contains(name) {
                out.push((name.clone(), thread));
            }
        }
        out.sort();
        Ok(out)
    }

    /// ltcg.build: the component of ``sources`` (the first defines the target at ``rva``) compared with retail. A
    /// folder of its own is made for the build and removed afterwards, unless ``work`` names one or ``keep``
    /// (default: $LTCG_KEEP) asks to keep it.
    pub fn build(&self, rva: i64, sources: &[String], work: Option<&Path>, diff: bool, keep: Option<bool>) -> R<BuildResult> {
        let keep = keep.unwrap_or_else(|| env_true("LTCG_KEEP"));
        if work.is_some() || keep {
            return self.build_in(rva, sources, work, diff);
        }
        let root = self.work_root();
        py::mkdir_p(&root)?;
        let mut texts = Vec::new();
        for s in sources {
            texts.push(py::read_text(Path::new(s))?);
        }
        let key = &py::sha256_hex(texts.join("\0").as_bytes())[..16];
        let scratch = py::mkdtemp(&format!("{:x}-{}-", rva, key), &root)?;
        let result = self.build_in(rva, sources, Some(&scratch), diff);
        let _ = std::fs::remove_dir_all(&scratch);
        let mut result = result?;
        result.shift_remove("work");
        Ok(result)
    }

    /// {funclet rva: parent rva}: the targets (extents) retail's SEH scope tables name as a scope's handler (a
    /// `__finally` funclet or an `__except` filter) or target, for every function whose section starts with the
    /// `__C_specific_handler` prefix (handler word, scope-table word at rva-8 / rva-4); and, for C++ exception
    /// handling (a FuncInfo as the second prefix word), its unwind actions and catch handlers. The compiler emits such a
    /// funclet as code of its parent's section after the parent's body: no source defines it on its own, the
    /// parent's build produces it.
    pub fn funclet_parents(&self) -> R<BTreeMap<i64, i64>> {
        if let Some(m) = self.funclets.get() {
            return Ok(m.clone());
        }
        let pe = self.reference();
        let extents = self.project.extents()?;
        let mut out = BTreeMap::new();
        if let Some(&stub) = self.project.import_stubs()?.get(SEH_HANDLER) {
            let handler = (stub + RETAIL_BASE) as u32;
            let n = pe.len() as i64;
            let mut starts: Vec<i64> = extents.keys().copied().collect();
            starts.sort();
            for &f in &starts {
                if f < 8 || f > n {
                    continue;
                }
                if py::word(pe, f - 8)? != handler {
                    // C++ exception handling: the second word is the FuncInfo (magic 0x1993052x); its unwind map's
                    // actions and its try blocks' catch handlers are funclets
                    let info = py::word(pe, f - 4)? as i64 - RETAIL_BASE;
                    if info < 0 || info + 20 > n || py::word(pe, info)? >> 4 != 0x0199_3052 {
                        continue;
                    }
                    let mut code = Vec::new();
                    let (states, unwind) = (py::word(pe, info + 4)? as i64, py::word(pe, info + 8)? as i64 - RETAIL_BASE);
                    if (0..4096).contains(&states) && unwind >= 0 && unwind + 8 * states <= n {
                        for i in 0..states {
                            code.push(py::word(pe, unwind + 8 * i + 4)? as i64 - RETAIL_BASE);
                        }
                    }
                    let (tries, map) = (py::word(pe, info + 12)? as i64, py::word(pe, info + 16)? as i64 - RETAIL_BASE);
                    if (0..4096).contains(&tries) && map >= 0 && map + 20 * tries <= n {
                        for t in 0..tries {
                            let catches = py::word(pe, map + 20 * t + 12)? as i64;
                            let handlers = py::word(pe, map + 20 * t + 16)? as i64 - RETAIL_BASE;
                            if (0..256).contains(&catches) && handlers >= 0 && handlers + 16 * catches <= n {
                                for c in 0..catches {
                                    code.push(py::word(pe, handlers + 16 * c + 12)? as i64 - RETAIL_BASE);
                                }
                            }
                        }
                    }
                    for at in code {
                        if at != f && extents.contains_key(&at) {
                            out.entry(at).or_insert(f);
                        }
                    }
                    continue;
                }
                let table = py::word(pe, f - 4)? as i64 - RETAIL_BASE;
                if table < 0 || table + 4 > n {
                    continue;
                }
                let count = py::word(pe, table)? as i64;
                if !(0 < count && count < 256) || table + 4 + 16 * count > n {
                    continue;
                }
                for i in 0..count {
                    for k in [2, 3] {
                        let at = py::word(pe, table + 4 + 16 * i + 4 * k)? as i64 - RETAIL_BASE;
                        if at != f && extents.contains_key(&at) {
                            out.entry(at).or_insert(f);
                        }
                    }
                }
            }
        }
        let _ = self.funclets.set(out.clone());
        Ok(out)
    }

    /// The parent of the funclet at ``rva`` (None for any other target).
    pub fn funclet_parent(&self, rva: i64) -> R<Option<i64>> {
        Ok(self.funclet_parents()?.get(&rva).copied())
    }

    /// ``build`` of a funclet: its parent's component (``sources``, the first defining the parent) built and
    /// compared, then the funclet's own bytes taken from the parent's linked code. Exact when the parent's build is
    /// exact (its comparison already covers code past the parent's extent) and reaches over the funclet.
    fn build_funclet(&self, rva: i64, parent: i64, sources: &[String], work: Option<&Path>, diff: bool) -> R<BuildResult> {
        let end = rva + *self.project.extents()?.get(&rva).ok_or_else(|| PyErr::key_int(rva))?;
        let inner = self.build_best(parent, sources, work, true, Some(end))?;
        let mut result = Map::new();
        result.insert("rva".into(), json!(hex(rva)));
        result.insert("funclet_of".into(), json!(hex(parent)));
        let parent_status = inner.get("status").and_then(|s| s.as_str()).unwrap_or("").to_string();
        let candidate: Vec<u8> = match inner.get("candidate") {
            Some(Value::String(h)) => (0..h.len() / 2).filter_map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).ok()).collect(),
            _ => {
                // nothing linked (unaddressed, link_failed): the parent's outcome as it is
                for (k, v) in inner {
                    if k != "rva" {
                        result.insert(k, v);
                    }
                }
                return Ok(result);
            }
        };
        let extent = *self.project.extents()?.get(&rva).ok_or_else(|| PyErr::key_int(rva))?;
        let offset = (rva - parent) as usize;
        let own: Vec<u8> = candidate.get(offset..).map(|c| c[..c.len().min(extent as usize)].to_vec()).unwrap_or_default();
        let reference = py::slice(self.reference(), rva, rva + extent);
        let differing = own.iter().zip(reference).filter(|(a, b)| a != b).count() as i64 + (extent - own.len() as i64).abs();
        let mut notes: Vec<Value> = Vec::new();
        if (own.len() as i64) < extent {
            notes.push(json!(format!("the parent's linked code ends {} bytes into the funclet", own.len())));
        }
        if parent_status != "exact" {
            let parent_bytes = inner.get("differing_bytes").cloned().unwrap_or(Value::Null);
            notes.push(json!(format!("parent {} {} ({} bytes differ)", hex(parent), parent_status, parent_bytes)));
        }
        let exact = differing == 0 && notes.is_empty();
        result.insert("status".into(), json!(if exact { "exact" } else { "mismatch" }));
        result.insert("differing_bytes".into(), json!(differing));
        result.insert("candidate_size".into(), json!(own.len()));
        result.insert("size".into(), json!(extent));
        result.insert("notes".into(), json!(notes));
        if let Some(w) = inner.get("work") {
            result.insert("work".into(), w.clone());
        }
        if diff {
            result.insert("candidate".into(), json!(own.iter().map(|b| format!("{:02x}", b)).collect::<String>()));
        }
        Ok(result)
    }

    /// ltcg.build_in: ``build`` in the folder ``work`` (default: ``<rva>-<key>`` under local/bfb/ltcg), kept.
    /// A funclet target (``funclet_parents``) is built as its parent's component (``build_funclet``).
    pub fn build_in(&self, rva: i64, sources: &[String], work: Option<&Path>, diff: bool) -> R<BuildResult> {
        if let Some(parent) = self.funclet_parent(rva)? {
            return self.build_funclet(rva, parent, sources, work, diff);
        }
        self.build_best(rva, sources, work, diff, None)
    }

    /// ``build_span`` with retail's address-taken data (alias.rs) and, when that is not exact, again without
    /// them (in ``work``/noalias): the better of the two (exact, else fewer differing bytes; the aliased one on a
    /// tie). Sources written against the component without the alias unit keep matching (0x2c70e8, 0xaa188: retail
    /// passes their TLS slots to 0x1ec830, yet their recorded sources match only without it), and those that need
    /// it get it (0xe3c98, 0xe66f8, 0x5052d0).
    fn build_best(&self, rva: i64, sources: &[String], work: Option<&Path>, diff: bool, cover: Option<i64>) -> R<BuildResult> {
        let first = self.build_span(rva, sources, work, diff, cover, true)?;
        let exact = |r: &BuildResult| r.get("status").and_then(|s| s.as_str()) == Some("exact");
        if exact(&first) || !first.contains_key("alias") || alias::mode() == alias::Mode::All {
            return Ok(first);
        }
        let inner = match work {
            Some(w) => w.join("noalias"),
            None => {
                let mut texts = Vec::new();
                for s in sources {
                    texts.push(py::read_text(Path::new(s))?);
                }
                let key = &py::sha256_hex(texts.join("\0").as_bytes())[..16];
                self.work_root().join(format!("{:x}-{}", rva, key)).join("noalias")
            }
        };
        let second = self.build_span(rva, sources, Some(&inner), diff, cover, false)?;
        let bytes = |r: &BuildResult| r.get("differing_bytes").and_then(|v| v.as_i64()).unwrap_or(i64::MAX);
        if exact(&second) || bytes(&second) < bytes(&first) {
            let mut second = second;
            second.insert("alias_tried".into(), first.get("alias").cloned().unwrap_or(Value::Null));
            return Ok(second);
        }
        Ok(first)
    }

    /// ``build_in`` of a target whose comparison reaches at least to ``cover`` (an rva): the code the component
    /// places after the target (its exception funclets, whether the compiler gave them symbols of their own, as
    /// C++ catch funclets, or not, as SEH funclets) compared with retail's at the same offsets.
    fn build_span(&self, rva: i64, sources: &[String], work: Option<&Path>, diff: bool, cover: Option<i64>, alias_on: bool) -> R<BuildResult> {
        let p = &self.project;
        let names_all = p.names_now()?;
        let mut texts = Vec::new();
        for s in sources {
            texts.push(py::read_text(Path::new(s))?);
        }
        let key = &py::sha256_hex(texts.join("\0").as_bytes())[..16];
        let work = match work {
            Some(w) => w.to_path_buf(),
            None => self.work_root().join(format!("{:x}-{}", rva, key)),
        };
        py::mkdir_p(&work.join("src"))?;
        // (the work folder is shared per rva and source hash: the order a previous run linked in is not this run's)
        let _ = std::fs::remove_file(work.join(LINK_ORDER_FILE));
        let mut copies = Vec::new();
        let exports = source::exported(&texts);
        let keep = source::inlinable(&texts);
        // functions the sources bind by `// @address <rva> <name>` (C++ members, overloads): members of the
        // component like names.json's, so their definitions are marked noinline too (else LTCG inlines a member
        // callee retail calls) and the comparison retargets calls to them (0x417d08 calling the member
        // c_network_connection::get_outgoing_packet)
        let code_sections: Vec<(i64, i64)> =
            crate::pe::pe_sections(self.reference()).iter().filter(|s| s.flags & 0x20 != 0).map(|s| (s.va, s.va + s.vsize)).collect();
        let mut bound: HashMap<String, i64> = HashMap::new();
        let mut all_directives: HashMap<String, i64> = HashMap::new();
        let retail_by_rva = p.retail_names_by_rva();
        let called = p.called_rvas();
        for text in &texts {
            for (name, at) in project::directives(text)? {
                all_directives.insert(name.clone(), at);
                if code_sections.iter().any(|(a, b)| *a <= at && at < *b) {
                    bound.insert(name, at);
                }
            }
            for rec_rva in project::unit_records(text) {
                if code_sections.iter().any(|(a, b)| *a <= rec_rva && rec_rva < *b) {
                    if let Some(sym) = retail_by_rva.get(&rec_rva) {
                        if rec_rva == rva || called.contains(&rec_rva) {
                            bound.entry(sym.clone()).or_insert(rec_rva);
                        }
                    }
                }
            }
        }
        let named_ids = p.named_identifiers()?;
        let mut extra_ids: Vec<String> = bound
            .iter()
            .filter_map(|(n, &at)| {
                if let Some(id) = project::identifier(n) {
                    Some(id)
                } else if at == rva || called.contains(&at) {
                    project::identifier_or_ctor_dtor(n)
                } else {
                    None
                }
            })
            .filter(|id| !named_ids.contains(*id))
            .map(String::from)
            .collect();
        for (n, &at) in names_all.iter().chain(p.extra_symbol_rvas().iter()) {
            if at == rva || called.contains(&at) {
                if let Some(id) = project::identifier_or_ctor_dtor(n) {
                    if !named_ids.contains(id) {
                        extra_ids.push(id.to_string());
                    }
                }
            }
        }
        let widened: HashSet<String>;
        let identifiers: &HashSet<String> = if extra_ids.is_empty() {
            named_ids
        } else {
            widened = named_ids.iter().cloned().chain(extra_ids).collect();
            &widened
        };
        for (s, text) in sources.iter().zip(&texts) {
            let copy = work.join("src").join(name_of(Path::new(s)));
            let marked = source::noinline(text, &keep, identifiers)?;
            let written = if exports.is_empty() { marked } else { source::export(&marked, &exports)? };
            py::write_bytes(&copy, written.as_bytes())?;
            copies.push(copy);
        }
        let mut known: HashMap<String, i64> = p.extra_symbol_rvas().clone();
        known.extend(p.import_stubs()?);
        known.extend(names_all.iter().map(|(k, v)| (k.clone(), *v)));
        known.extend(all_directives.iter().map(|(k, v)| (k.clone(), *v)));
        let mut names_map: HashMap<String, i64> = p.extra_symbol_rvas().clone();
        names_map.extend(names_all.iter().map(|(k, v)| (k.clone(), *v)));
        names_map.extend(bound.iter().map(|(k, v)| (k.clone(), *v)));
        let first = texts.first().ok_or_else(|| PyErr::new("IndexError", "list index out of range"))?;
        let target = source::target_symbol(rva, first, &names_map)?;
        // retail's pooled float constants: one translation unit per shared base the target's retail code uses
        let pooled = if pool::enabled(first) {
            let extents = p.extents()?;
            let extent = *extents.get(&rva).ok_or_else(|| PyErr::key_int(rva))?;
            let mut groups = pool::groups_named(self.reference(), rva, extent, &pool::named_datums(first));
            // the callees' pooled constants too (pool::callees_enabled)
            if pool::callees_enabled() && texts.len() > 1 {
                let mut by_identifier: HashMap<&str, Vec<i64>> = HashMap::new();
                for (name, &at) in names_all.iter() {
                    if let Some(id) = project::identifier(name) {
                        by_identifier.entry(id).or_default().push(at);
                    }
                }
                for text in texts.iter().skip(1) {
                    if !pool::enabled(text) {
                        continue;
                    }
                    let mut callees: Vec<i64> = Vec::new();
                    for name in source::defined_names(text)? {
                        if let Some(h) = name.strip_prefix("FUN_") {
                            if let Ok(va) = i64::from_str_radix(h, 16) {
                                callees.push(va - RETAIL_BASE);
                            }
                        } else if let Some(at) = by_identifier.get(name.as_str()).filter(|a| a.len() == 1) {
                            callees.push(at[0]);
                        }
                    }
                    callees.extend(project::directives(text)?.values().copied().filter(|a| bound.values().any(|b| b == a)));
                    callees.sort();
                    callees.dedup();
                    for callee in callees {
                        if callee == rva {
                            continue;
                        }
                        if let Some(&size) = extents.get(&callee) {
                            pool::merge(&mut groups, pool::groups(self.reference(), callee, size));
                        }
                    }
                }
            }
            let mut flags: Vec<String> =
                source::flags_of(first).into_iter().filter(|f| f != "/TC" && f != "/TP").collect();
            flags.insert(0, "/TP".into());
            // the datums the target names (@ltcg-pool-datum) that retail reaches from a group's base: into that group's
            // section, wherever the component defines them (the target, or a constants unit like retail's real_math.obj:
            // 0x34eba0 reloads k_real_epsilon in its loop, which a definition in the target would let it hoist)
            if groups.iter().any(|g| g.iter().any(|c| c.name.is_some())) {
                for copy in copies.iter() {
                    let text = py::read_text(copy)?;
                    let placed = pool::place_datums(&text, &groups);
                    if placed != text {
                        py::write_bytes(copy, placed.as_bytes())?;
                    }
                }
            }
            pool::pool_sources(&groups, &flags)
        } else {
            Vec::new()
        };
        // `@ltcg-alias NAME` for a datum the component defines itself (the alias unit takes only stubbed data): the
        // defining copy exports a function returning its address. Read-only data too, internal linkage included:
        // retail passes &global_identity4x3 all over and copies global_damage_owner_unknown from a shared pool base,
        // so c2 keeps 0x318f30's copies of them in order behind the stores through its pointer parameter
        if alias::mode() != alias::Mode::Off {
            let d = alias::directives(&texts);
            for copy in copies.iter() {
                let text = py::read_text(copy)?;
                let mut added = String::new();
                for name in &d.add {
                    if d.remove.contains(name) || !alias::plain(name) {
                        continue;
                    }
                    let defines = regex::Regex::new(&format!(r"(?m)^[^/\n]*\bconst\b[^;{{}}\n]*\b{}\s*=", regex::escape(name)))
                        .map_or(false, |r| r.is_match(&text));
                    if defines {
                        added.push_str(&format!(
                            "\nextern \"C\" __declspec(dllexport) const void *bfb_alias_{1}_{0}(void) {{ return &{0}; }} /* ltcg @ltcg-alias */\n",
                            name,
                            stem_of(copy)
                        ));
                    }
                }
                if !added.is_empty() {
                    py::write_bytes(copy, (text + &added).as_bytes())?;
                }
            }
        }
        let sources_only = copies.len();
        for (name, text) in &pooled {
            let path = work.join("src").join(name);
            py::write_bytes(&path, text.as_bytes())?;
            copies.push(path);
        }
        // callees named by `// @ltcg-opaque NAME ...` (FUN_ names or identifiers): their sources compiled as native
        // code, so LTCG has no knowledge of their registers or side effects (retail keeps values in non-volatile
        // registers across such a callee). `// @ltcg-opaque-regs NAME ...`: their bodies known to LTCG but their
        // registers not, the standard convention assumed at the call (opaque.rs; 0x51a9d8 calling normalize2d)
        let mut opaque: HashSet<PathBuf> = HashSet::new();
        let mut clobber: Option<PathBuf> = None;
        {
            static RE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
            let re = RE.get_or_init(|| regex::Regex::new(r"(?m)^\s*//\s*@ltcg-(opaque|opaque-regs|burn-regs|clobber-mem)\s+([^\n]+)$").unwrap());
            let mut wanted: HashSet<String> = HashSet::new();
            let mut regs: HashSet<String> = HashSet::new();
            let mut burn: HashSet<String> = HashSet::new();
            let mut mem: HashSet<String> = HashSet::new();
            for (n, t) in texts.iter().enumerate() {
                for m in re.captures_iter(t) {
                    let into = match &m[1] {
                        "opaque-regs" => &mut regs,
                        "burn-regs" => &mut burn,
                        // the target's own only: what a caller knew of a callee depended on LTCG's order (retail's
                        // 0x318f30 lost 0xac748's mod/ref, 0x34bb00 and its caller 0x34eba0 kept it)
                        "clobber-mem" if n == 0 => &mut mem,
                        "clobber-mem" => continue,
                        _ => &mut wanted,
                    };
                    into.extend(m[2].split_whitespace().map(String::from));
                }
            }
            // the target's own @ltcg-burn-regs names win over a callee source's @ltcg-opaque(-regs) of the same name
            // (0x324588: normalize3d, which the recorded 0x28c500 marks @ltcg-opaque)
            if let Some(t) = texts.first() {
                for m in re.captures_iter(t) {
                    if &m[1] == "burn-regs" {
                        for n in m[2].split_whitespace() {
                            wanted.remove(n);
                            regs.remove(n);
                        }
                    }
                }
            }
            let mut rewritten = false;
            let mut burned = false;
            let mut mem_clobbered = false;
            if !wanted.is_empty() || !regs.is_empty() || !burn.is_empty() || !mem.is_empty() {
                for (k, text) in texts.iter().enumerate().skip(1) {
                    let mut names = source::defined_names(text)?;
                    names.extend(project::directives(text)?.keys().filter_map(|n| project::identifier(n).map(String::from)));
                    // (a definition already marked noinline is no match of defined_names)
                    let defines = |n: &str| {
                        regex::Regex::new(&format!(r"\b{}\s*\([^;{{}}]*\)\s*(?:const\s*)?\{{", regex::escape(n))).map_or(false, |r| r.is_match(text))
                    };
                    let named = |set: &HashSet<String>| names.iter().any(|n| set.contains(n)) || set.iter().any(|n| defines(n));
                    if named(&wanted) {
                        opaque.insert(copies[k].clone());
                    } else if named(&regs) {
                        let marked = py::read_text(&copies[k])?;
                        match opaque::clobbered(&marked, &regs) {
                            Some(new) => {
                                py::write_bytes(&copies[k], new.as_bytes())?;
                                rewritten = true;
                            }
                            None => eprintln!("ltcg: @ltcg-opaque-regs: no definition to mark in {}", name_of(&copies[k])),
                        }
                    } else if named(&burn) {
                        let marked = py::read_text(&copies[k])?;
                        match opaque::burned(&marked, &burn) {
                            Some(new) => {
                                py::write_bytes(&copies[k], new.as_bytes())?;
                                burned = true;
                            }
                            None => eprintln!("ltcg: @ltcg-burn-regs: no definition to mark in {}", name_of(&copies[k])),
                        }
                    } else if named(&mem) {
                        let marked = py::read_text(&copies[k])?;
                        match opaque::memory_clobbered(&marked, &mem) {
                            Some(new) => {
                                py::write_bytes(&copies[k], new.as_bytes())?;
                                mem_clobbered = true;
                            }
                            None => eprintln!("ltcg: @ltcg-clobber-mem: no definition to mark in {}", name_of(&copies[k])),
                        }
                    }
                }
            }
            // the pointer the clobber-mem callees store through: one more (/GL) source of the component
            if mem_clobbered {
                let path = work.join("src").join(opaque::CLOBBER_MEM_FILE);
                py::write_bytes(&path, opaque::CLOBBER_MEM_SOURCE.as_bytes())?;
                copies.push(path);
            }
            // the burn function is /GL: one more source of the component
            if burned {
                let path = work.join("src").join(opaque::BURN_FILE);
                py::write_bytes(&path, opaque::BURN_SOURCE.as_bytes())?;
                copies.push(path);
            }
            if rewritten {
                let path = work.join("src").join(opaque::CLOBBER_FILE);
                py::write_bytes(&path, opaque::CLOBBER_SOURCE.as_bytes())?;
                clobber = Some(path);
            }
        }
        let mut objects: Vec<PathBuf> = match self.compile_sources_opaque(&copies, &work, &opaque) {
            Ok(o) => o.into_values().collect(),
            // a pool the compiler rejects: build as without it, and say so
            Err(e) if copies.len() > sources_only => {
                eprintln!("ltcg: retail's constant pool did not compile; built without it ({})", py::head_chars(&format!("{e:?}"), 600));
                copies.truncate(sources_only);
                self.compile_sources_opaque(&copies, &work, &opaque)?.into_values().collect()
            }
            Err(e) => return Err(e),
        };
        // the native function the opaque callees call (opaque.rs), last in the link
        if let Some(path) = &clobber {
            let native: HashSet<PathBuf> = [path.clone()].into_iter().collect();
            objects.extend(self.compile_sources_opaque(&[path.clone()], &work, &native)?.into_values());
        }
        // (a probe of the same objects in this process: its log and map again)
        let probe_key = {
            let mut data = target.clone().into_bytes();
            for o in &objects {
                data.push(0);
                data.extend(py::read_bytes(o)?);
            }
            py::sha256_hex(&data)
        };
        let cached_probe = self.probes.lock().unwrap().get(&probe_key).cloned();
        let (log, probe_map) = match cached_probe {
            Some(p) => p,
            None => {
                let p = self.link(&objects, &target, &work, "probe")?;
                self.probes.lock().unwrap().insert(probe_key, p.clone());
                p
            }
        };
        let mut unresolved = unresolved_names(&log);
        let pe_bytes = self.reference();
        let (mut stub, mut where_, mut missing) = self.stubs(&unresolved, pe_bytes, &known, &work)?;
        let mut result = Map::new();
        result.insert("rva".into(), json!(hex(rva)));
        let mut all = objects.clone();
        // retail's address-taken data (alias.rs): one more translation unit takes the address of the data it names
        let aliased = if missing.is_empty() && alias_on { self.alias_names(&texts, &where_, pe_bytes)? } else { Vec::new() };
        let mut alias_list: Vec<String> = Vec::new();
        if let Some((name, text)) = alias::alias_source(&aliased) {
            let path = work.join("src").join(name);
            py::write_bytes(&path, text.as_bytes())?;
            match self.compile_sources(&[path], &work) {
                Ok(o) => {
                    all.extend(o.into_values());
                    alias_list = aliased.iter().map(|(n, _)| n.clone()).collect();
                }
                Err(e) => eprintln!("ltcg: the alias unit did not compile; built without it ({})", py::head_chars(&format!("{e:?}"), 600)),
            }
        }
        // the callees exported (export_callees: by default): retail's callees have callers all over the program, so
        // LTCG cannot specialize them for the target's constant arguments or drop parameters the target alone does
        // not vary (0x3d88f8 with 0x3d9cd0)
        let mut extra: Vec<String> = Vec::new();
        if missing.is_empty() && export_callees(first) {
            let stems: HashSet<String> = copies[..sources_only].iter().map(|c| stem_of(c) + ".obj").collect();
            extra = callee_functions(&probe_map, &stems, &target).into_iter().map(|n| format!("/EXPORT:{}", n)).collect();
        }
        if !missing.is_empty() {
            result.insert("status".into(), json!("unaddressed"));
            result.insert("detail".into(), json!(missing.iter().take(5).collect::<Vec<_>>()));
            return Ok(result);
        }
        let objects_now = all.clone();
        all.push(stub.clone());
        write_link_order(&all, &work)?;
        let (mut log, mut mapped) = self.link_with(&all, &target, &work, "component", &extra)?;
        let component = work.join("component.pe");
        // the alias unit and the exports change the code generated, and with it the register save helpers it calls:
        // names the probe did not see are stubbed too and the component linked again
        if !component.exists() && (!alias_list.is_empty() || !extra.is_empty()) {
            let more = unresolved_names(&log);
            if !more.is_empty() && !more.is_subset(&unresolved) {
                unresolved.extend(more);
                (stub, where_, missing) = self.stubs(&unresolved, pe_bytes, &known, &work)?;
                if !missing.is_empty() {
                    result.insert("status".into(), json!("unaddressed"));
                    result.insert("detail".into(), json!(missing.iter().take(5).collect::<Vec<_>>()));
                    return Ok(result);
                }
                all = objects_now;
                all.push(stub);
                write_link_order(&all, &work)?;
                (log, mapped) = self.link_with(&all, &target, &work, "component", &extra)?;
            }
        }
        if !component.exists() {
            result.insert("status".into(), json!("link_failed"));
            result.insert("detail".into(), json!(py::tail_chars(&log, 1500)));
            return Ok(result);
        }
        let table = compare::symbols(&mapped);
        let mut by_address = HashMap::new();
        for (name, va) in &table {
            by_address.insert(*va, name.clone());
        }
        let mut owners: Vec<(i64, String)> = table.iter().map(|(n, v)| (*v, n.clone())).collect();
        owners.sort();
        let linked_image = project::mapped(&py::read_bytes(&component)?);
        let data = compare::contributions(&mapped, &linked_image);
        let linked = Linked { image: &linked_image, by_address, owners, data, where_ };
        let at = *table.get(&target).ok_or_else(|| PyErr::key(&target))?;
        let extent = *p.extents()?.get(&rva).ok_or_else(|| PyErr::key_int(rva))?;
        let mut values: Vec<i64> = table.values().copied().collect();
        values.sort();
        let following: Vec<i64> = values.into_iter().filter(|v| *v > at).collect();
        let mut size = if let Some(f) = following.first() { f - at } else { extent };
        // the next function's handler prefix (structured EH, or a C++ catch funclet's) is its own
        let handlers: Vec<i64> = [SEH_HANDLER, "__CxxFrameHandler"].iter().filter_map(|n| table.get(*n).copied()).collect();
        if let Some(f) = following.first() {
            if size > 8 && handlers.iter().any(|h| linked.at(f - 8, 4) == (*h as u32).to_be_bytes() && (*h >> 32) == 0) {
                size -= 8;
            }
        }
        let body = linked.at(at, size);
        while size > 4 && py::slice(body, size - 4, size) == [0, 0, 0, 0] && size > extent {
            size -= 4;
        }
        if let Some(end) = cover {
            size = size.max(end - rva);
        }
        let reference = py::slice(pe_bytes, rva, rva + extent.max(size));
        let mut names_with_bound: HashMap<String, i64> = p.extra_symbol_rvas().clone();
        names_with_bound.extend(p.named_rvas()?.iter().map(|(k, v)| (k.clone(), *v)));
        names_with_bound.extend(bound.iter().map(|(k, v)| (k.clone(), *v)));
        names_with_bound.extend(all_directives.iter().map(|(k, v)| (k.clone(), *v)));
        let (mut candidate, mut notes) = compare::translate(linked.at(at, size), at, rva, reference, &linked, &names_with_bound, pe_bytes);
        // a span over funclets (cover) contains their 8-byte handler prefixes: the handler's address and a pointer
        // to the function's EH data, both relocations; take retail's words there (the shell's gate checks the data)
        if cover.is_some() {
            for &f in following.iter().filter(|&&f| f - 8 >= at && f - at <= size) {
                if handlers.iter().any(|h| linked.at(f - 8, 4) == (*h as u32).to_be_bytes() && (*h >> 32) == 0) {
                    let o = (f - 8 - at) as usize;
                    if o + 8 <= candidate.len() && o + 8 <= reference.len() {
                        candidate[o..o + 8].copy_from_slice(&reference[o..o + 8]);
                    }
                }
            }
        }
        let differing = candidate.iter().zip(reference).filter(|(a, b)| a != b).count() as i64
            + (candidate.len() as i64 - reference.len() as i64).abs();
        let stubs_now = p.import_stubs()?;
        if let Some(seh) = compare::seh_problem(rva, at, candidate.len() as i64, &table, &linked, pe_bytes, &stubs_now)? {
            notes.push(seh);
        }
        let exact = differing == 0 && notes.is_empty();
        result.insert("status".into(), json!(if exact { "exact" } else { "mismatch" }));
        result.insert("differing_bytes".into(), json!(differing));
        // the same comparison with registers renamed consistently: how far the code is from retail's up to
        // register allocation (0 = only colouring differs)
        result.insert("regblind_differing".into(), json!(if differing == 0 { 0 } else { compare::regblind(&candidate, reference) }));
        result.insert("candidate_size".into(), json!(candidate.len()));
        result.insert("size".into(), json!(extent));
        result.insert("notes".into(), json!(notes));
        if !alias_list.is_empty() {
            result.insert("alias".into(), json!(alias_list));
        }
        result.insert("work".into(), json!(work.to_string_lossy()));
        if diff {
            result.insert("candidate".into(), json!(candidate.iter().map(|b| format!("{:02x}", b)).collect::<String>()));
        }
        Ok(result)
    }

    /// ltcg.disassemble: [(address, word hex, text)] of PowerPC code (objdump).
    pub fn disassemble(&self, code: &[u8], va: i64) -> R<Vec<(i64, String, String)>> {
        let scratch = self.work_root().join(format!("disasm-{}.bin", std::process::id()));
        py::mkdir_p(&self.work_root())?;
        py::write_bytes(&scratch, code)?;
        let out = std::process::Command::new("powerpc64-linux-gnu-objdump")
            .args(["-D", "-b", "binary", "-m", "powerpc:common64", "-EB", &format!("--adjust-vma={:#x}", va)])
            .arg(&scratch)
            .output()
            .map_err(|e| py::os_error(&e, Path::new("powerpc64-linux-gnu-objdump")))?;
        let _ = std::fs::remove_file(&scratch);
        static RE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
        let re = RE.get_or_init(|| regex::Regex::new(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} ){4})\s*(.*)").unwrap());
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let mut rows = Vec::new();
        for line in py::splitlines(&text) {
            if let Some(m) = re.captures(line) {
                rows.push((
                    i64::from_str_radix(&m[1], 16).unwrap_or(0),
                    m[2].replace(' ', ""),
                    {
                        let word = u32::from_str_radix(&m[2].replace(' ', ""), 16).unwrap_or(0);
                        crate::vmx128::decode(word).unwrap_or_else(|| m[3].split_whitespace().collect::<Vec<_>>().join(" "))
                    },
                ));
            }
        }
        Ok(rows)
    }

    /// ltcg.side_by_side: retail on the left, the component's code on the right, ``!`` on differing words.
    pub fn side_by_side(&self, candidate: &[u8], reference: &[u8], va: i64) -> R<Vec<String>> {
        let ours = self.disassemble(candidate, va)?;
        let theirs = self.disassemble(reference, va)?;
        let empty = (0, String::new(), String::new());
        let mut lines = Vec::new();
        for i in 0..ours.len().max(theirs.len()) {
            let a = theirs.get(i).unwrap_or(&empty);
            let b = ours.get(i).unwrap_or(&empty);
            lines.push(format!(
                "{} {:08x}  {:<52}  {}",
                if a.1 != b.1 { '!' } else { ' ' },
                va + 4 * i as i64,
                py::head_chars(&a.2, 52),
                py::head_chars(&b.2, 52)
            ));
        }
        Ok(lines)
    }

    /// The aligned diff: the words regblind leaves unaligned, in hunks with two aligned words of context each side
    /// (`-` retail only, at its address; `+` ours only, at its offset; aligned words differ at most in registers).
    pub fn aligned_diff(&self, candidate: &[u8], reference: &[u8], va: i64) -> R<Vec<String>> {
        let ours = self.disassemble(candidate, va)?;
        let theirs = self.disassemble(reference, va)?;
        let al = compare::shape_alignment(candidate, reference);
        let text = |v: &Vec<(i64, String, String)>, k: usize| v.get(k).map_or(String::new(), |x| x.2.clone());
        let near: Vec<bool> = (0..al.len()).map(|p| (p.saturating_sub(2)..(p + 3).min(al.len())).any(|q| al[q].0.is_none() || al[q].1.is_none())).collect();
        let mut lines = Vec::new();
        let mut open = false;
        for (p, &(c, r)) in al.iter().enumerate() {
            if !near[p] {
                open = false;
                continue;
            }
            if !open {
                let at = al[p..].iter().find_map(|x| x.1).map_or(va + 4 * theirs.len() as i64, |j| va + 4 * j as i64);
                lines.push(format!("@@ {at:08x}"));
                open = true;
            }
            lines.push(match (c, r) {
                (Some(i), Some(j)) => format!("  {:08x}  {:<44}  {}", va + 4 * j as i64, py::head_chars(&text(&theirs, j), 44), text(&ours, i)),
                (None, Some(j)) => format!("- {:08x}  {}", va + 4 * j as i64, text(&theirs, j)),
                (Some(i), None) => format!("+   +{:05x}  {:<44}  {}", 4 * i, "", text(&ours, i)),
                (None, None) => String::new(),
            });
        }
        Ok(lines)
    }

    pub fn interfaces(&self) -> R<Value> {
        self.project.load_json(&self.project.root.join("local/bfb/interfaces.json"))
    }

    /// ltcg.blocked: {callee RVA: registers} for calls retail keeps registers across though the callee may
    /// change every volatile register.
    pub fn blocked(&self, rva: i64, interfaces: &Value) -> R<BTreeMap<i64, BTreeSet<String>>> {
        let mut rows: BTreeMap<i64, BTreeSet<String>> = BTreeMap::new();
        let entry = get(interfaces, &hex(rva));
        if let Some(Value::Object(kept)) = entry.and_then(|e| get(e, "kept")) {
            for (site, registers) in kept {
                let s = py::int16(site)?;
                let word = py::word(self.reference(), s)?;
                if word >> 26 == 18 {
                    let callee = s + py::sext((word & 0x03FF_FFFC) as i64, 26);
                    let writes = get(interfaces, &hex(callee)).and_then(|e| get(e, "writes")).cloned().unwrap_or(json!("all"));
                    if writes == json!("all") {
                        rows.entry(callee).or_default().extend(strings(Some(registers)));
                    }
                }
            }
        }
        Ok(rows)
    }

    /// ltcg.closure: the functions below ``rva`` whose retail interface is narrow.
    pub fn closure(&self, rva: i64, interfaces: &Value) -> R<BTreeSet<i64>> {
        let asm = self.project.declared_asm()?;
        let mut seen = BTreeSet::new();
        let mut stack = vec![rva];
        while let Some(top) = stack.pop() {
            for callee in strings(get(interfaces, &hex(top)).and_then(|e| get(e, "calls"))) {
                let entry = get(interfaces, &callee);
                let c = py::int16(&callee)?;
                if truthy(entry) {
                    let writes = get(entry.unwrap(), "writes").ok_or_else(|| PyErr::key("writes"))?;
                    if writes != &json!("all") && !seen.contains(&c) {
                        seen.insert(c);
                        if !asm.contains(&c) {
                            stack.push(c);
                        }
                    }
                }
            }
        }
        Ok(seen)
    }

    /// ltcg.ready: every callee kept across has a narrow interface, and every function in the narrow callee
    /// tree is in ``done`` or declared assembly.
    pub fn ready(&self, rva: i64, interfaces: &Value, done: &HashSet<i64>) -> R<bool> {
        if !self.blocked(rva, interfaces)?.is_empty() {
            return Ok(false);
        }
        let asm = self.project.declared_asm()?;
        Ok(self.closure(rva, interfaces)?.iter().all(|c| done.contains(c) || asm.contains(c)))
    }

    fn records_by_rva(&self) -> R<HashMap<i64, Value>> {
        let mut out = HashMap::new();
        for r in self.project.records() {
            let rva = get(&r, "rva").and_then(|v| v.as_str()).ok_or_else(|| PyErr::key("rva"))?;
            out.insert(py::int16(rva)?, r);
        }
        Ok(out)
    }

    /// ltcg.component_sources: ``target`` and the exact sources of its narrow callee tree (and its other direct
    /// callees with exact sources), resolved; and the members of the tree with neither a source nor assembly.
    pub fn component_sources(&self, rva: i64, target: &Path) -> R<(Vec<PathBuf>, Vec<i64>)> {
        let interfaces = self.interfaces()?;
        let records = self.records_by_rva()?;
        let needed: Vec<i64> = self.closure(rva, &interfaces)?.into_iter().collect();
        let library = self.project.library()?;
        let mut direct = Vec::new();
        for c in strings(get(&interfaces, &hex(rva)).and_then(|e| get(e, "calls"))) {
            direct.push(py::int16(&c)?);
        }
        let extra: Vec<i64> = direct
            .into_iter()
            .filter(|c| records.contains_key(c) && !needed.contains(c) && !library.contains(c) && *c != rva)
            .collect();
        let mut own_rvas: HashSet<i64> = HashSet::new();
        if let Ok(target_text) = py::read_text(target) {
            own_rvas.extend(project::unit_records(&target_text));
            if let Ok(dirs) = project::directives(&target_text) {
                own_rvas.extend(dirs.into_values());
            }
            if let Ok(defs) = source::defined_names(&target_text) {
                for d in defs {
                    if let Some(h) = d.strip_prefix("FUN_") {
                        if let Ok(va) = i64::from_str_radix(h, 16) {
                            own_rvas.insert(va - RETAIL_BASE);
                        }
                    }
                }
            }
        }
        let mut sources = vec![target.to_path_buf()];
        for c in needed.iter().chain(extra.iter()) {
            if own_rvas.contains(c) {
                continue;
            }
            if let Some(r) = records.get(c) {
                let s = get(r, "source").and_then(|v| v.as_str()).ok_or_else(|| PyErr::key("source"))?;
                sources.push(self.project.root.join(s));
            }
        }
        let mut unique: Vec<PathBuf> = Vec::new();
        for s in sources {
            let r = py::resolve(&s);
            if !unique.contains(&r) {
                unique.push(r);
            }
        }
        let asm = self.project.declared_asm()?;
        let missing = needed.into_iter().filter(|c| !records.contains_key(c) && !asm.contains(c)).collect();
        Ok((unique, missing))
    }

    /// The record ltcg.record writes for an exact component (its JSON).
    pub fn record_entry(&self, rva: i64, sources: &[PathBuf], result: &BuildResult, provenance: &str, today: &str) -> R<Value> {
        let root = &self.project.root;
        let mut entries = Vec::new();
        for s in sources {
            let text = py::read_text(s)?;
            let mut e = Map::new();
            e.insert("source".into(), json!(py::relative_to(&py::resolve(s), root)?));
            e.insert("sha256".into(), json!(py::sha256_hex(&py::read_bytes(s)?)));
            e.insert("flags".into(), json!(self.flags_of(&text)));
            entries.push(Value::Object(e));
        }
        let first = sources.first().ok_or_else(|| PyErr::new("IndexError", "list index out of range"))?;
        let target = py::read_text(first)?;
        let mut entry = Map::new();
        entry.insert("rva".into(), json!(hex(rva)));
        entry.insert("symbol".into(), json!(source::target_symbol(rva, &target, self.project.named_rvas()?)?));
        entry.insert("source".into(), entries[0]["source"].clone());
        entry.insert("source_sha256".into(), entries[0]["sha256"].clone());
        entry.insert("flags".into(), json!(self.flags_of(&target)));
        entry.insert("size".into(), result.get("size").cloned().ok_or_else(|| PyErr::key("size"))?);
        entry.insert("compiler".into(), json!(self.compiler_of(&target)));
        entry.insert("comparison".into(), json!("ltcg_component"));
        entry.insert("component".into(), Value::Array(entries));
        entry.insert("targets".into(), json!([hex(rva)]));
        if let Some(parent) = result.get("funclet_of") {
            // a funclet: its bytes are its parent's component's (the same sources); the parent's record places them
            entry.insert("funclet_of".into(), parent.clone());
        }
        entry.insert("keep".into(), json!([]));
        entry.insert("opaque".into(), json!([]));
        entry.insert("engine".into(), json!("tools/ltcg.py (XDK link /LTCG)"));
        entry.insert("provenance".into(), json!(provenance));
        entry.insert("recorded".into(), json!(today));
        Ok(Value::Object(entry))
    }

    /// ltcg.record: write the target's record (an LTCG component) into ``records`` (default: bfb.RECORDS).
    pub fn record(&self, rva: i64, sources: &[PathBuf], result: &BuildResult, provenance: &str, records: Option<&Path>) -> R<()> {
        let entry = self.record_entry(rva, sources, result, provenance, &today())?;
        let dir = records.map(Path::to_path_buf).unwrap_or_else(|| self.project.records_dir());
        let path = dir.join(format!("{}.json", hex(rva)));
        py::write_bytes(&path, (py::dumps(&entry, Some(1), false) + "\n").as_bytes())
    }

    /// bfb.source_path(rva, suffix).
    pub fn source_path(&self, rva: i64, suffix: &str) -> PathBuf {
        self.project.path("sources", "legacy/src").join(format!("{:x}", rva >> 16)).join(format!("sub_{:x}{}", rva, suffix))
    }

    /// bfb.generate: {rva: {stage: {"source", "anchors"} or {"error"}}} of the automatic author (nothing compiled).
    pub fn generate(&self, rvas: &[i64], jobs: i64) -> R<HashMap<i64, Value>> {
        let groups: Vec<Vec<i64>> = rvas.chunks(400).map(|c| c.to_vec()).collect();
        let mut found = HashMap::new();
        let mut failure = None;
        ordered_map(
            (jobs / 2).max(1),
            groups,
            |group| -> R<Value> {
                let mut args: Vec<String> = vec!["auto".into(), "--dump".into()];
                for rva in group {
                    args.push("--rva".into());
                    args.push(hex(rva));
                }
                let refs: Vec<&str> = args.iter().map(String::as_str).collect();
                let out = self.project.engine_run(&refs, true)?;
                let lines = py::splitlines(out.trim());
                let last = lines.last().ok_or_else(|| PyErr::new("IndexError", "list index out of range"))?;
                serde_json::from_str(last).map_err(|e| PyErr::new("json.decoder.JSONDecodeError", e.to_string()))
            },
            |_, rows| {
                match rows {
                    Ok(Value::Object(map)) => {
                        for (k, v) in map {
                            found.insert(py::int16(&k)?, v);
                        }
                    }
                    Ok(_) => {}
                    Err(e) => {
                        if failure.is_none() {
                            failure = Some(e);
                        }
                    }
                }
                Ok(())
            },
        )?;
        match failure {
            Some(e) => Err(e),
            None => Ok(found),
        }
    }

    /// ltcg.attempt: components for ``rvas`` from every automatic candidate. {rva: (score, label, sources, result)}.
    pub fn attempt(&self, rvas: &[i64], jobs: i64, stages: &[(&str, bool)]) -> R<IndexMap<i64, (i64, String, Vec<String>, Value)>> {
        let generated = self.generate(rvas, jobs)?;
        let mut tasks: Vec<(i64, String, Vec<String>)> = Vec::new();
        for &rva in rvas {
            for &(language, narrow) in stages {
                let row = generated
                    .get(&rva)
                    .and_then(|s| get(s, &format!("{}{}", language, if narrow { " narrow" } else { "" })))
                    .cloned()
                    .unwrap_or(json!({}));
                let text = match get(&row, "source") {
                    Some(Value::String(t)) => t.clone(),
                    _ => continue,
                };
                let anchors = get(&row, "anchors").cloned().unwrap_or(json!({}));
                for flags in self.project.settings.get("flag_sets").and_then(|f| f.as_array()).cloned().unwrap_or_default() {
                    let mut full = vec![if language == "c++" { "/TP".to_string() } else { "/TC".to_string() }];
                    full.extend(strings(Some(&flags)));
                    let label = format!("{}{}-{}", language, if narrow { "-narrow" } else { "" }, full.concat().replace('/', ""));
                    let path = self
                        .work_root()
                        .join("candidates")
                        .join(format!("{:x}", rva))
                        .join(&label)
                        .join(format!("sub_{:x}{}", rva, suffix(language)));
                    py::mkdir_p(path.parent().unwrap())?;
                    py::write_bytes(&path, (header(&full, &anchors) + &text).as_bytes())?;
                    let sources = self.component_sources(rva, &path)?.0;
                    tasks.push((rva, label, sources.iter().map(|s| s.to_string_lossy().into_owned()).collect()));
                }
            }
        }
        let mut best: IndexMap<i64, (i64, String, Vec<String>, Value)> = IndexMap::new();
        ordered_map(
            jobs,
            tasks,
            |(rva, label, sources)| {
                let result = match self.build(rva, &sources, None, false, None) {
                    Ok(r) => Value::Object(r),
                    Err(e) => json!({"status": "failed", "detail": py::head_chars(&e.msg, 300)}),
                };
                (rva, label, sources, result)
            },
            |_, (rva, label, sources, result)| {
                let score = if get(&result, "status") == Some(&json!("exact")) {
                    0
                } else {
                    get(&result, "differing_bytes").and_then(|v| v.as_i64()).unwrap_or(1_000_000)
                };
                if best.get(&rva).map_or(true, |b| score < b.0) {
                    best.insert(rva, (score, label, sources, result));
                }
                Ok(())
            },
        )?;
        Ok(best)
    }
}

/// bfb.header(flags, anchors): the directive lines before a candidate.
pub fn header(flags: &[String], anchors: &Value) -> String {
    let mut lines = Vec::new();
    if !flags.is_empty() {
        lines.push(format!("// @flags {}", flags.join(" ")));
    }
    if let Value::Object(map) = anchors {
        let mut items: Vec<(&String, i64)> = map.iter().map(|(n, v)| (n, v.as_i64().unwrap_or(0))).collect();
        items.sort();
        for (n, v) in items {
            lines.push(format!("// @address {}{:#x} {}", if v < 0 { "-" } else { "" }, v.unsigned_abs(), n));
        }
    }
    lines.iter().map(|l| format!("{}\n", l)).collect()
}

/// Compiler labels (bfb.json) whose objects retail links as native code, not /GL intermediate code.
const NATIVE_LABELS: &[&str] = &["xdk1640", "xdk2110", "xdk2638"];  // not xdk3424: Havok components are exact with /GL

/// The names link.exe reports unresolved.
pub fn unresolved_names(log: &str) -> BTreeSet<String> {
    static RE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let re = RE.get_or_init(|| regex::Regex::new(r#"unresolved external symbol (?:"[^"]*" \()?([^\s()"]+)"#).unwrap());
    re.captures_iter(log).map(|m| m[1].to_string()).collect()
}

/// ltcg.add_absolute: ``obj`` with absolute symbols appended.
pub fn add_absolute(obj: &[u8], pairs: &[(String, i64)]) -> Vec<u8> {
    let mut data = obj.to_vec();
    let rd = |d: &[u8], o: usize| u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]);
    let (table, count) = (rd(&data, 8) as usize, rd(&data, 12));
    let strings_at = table + 18 * count as usize;
    let mut strings = data[strings_at..].to_vec();
    let mut records = Vec::new();
    for (name, value) in pairs {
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
        records.extend_from_slice(&((*value & 0xFFFF_FFFF) as u32).to_le_bytes());
        records.extend_from_slice(&(-1i16).to_le_bytes());
        records.extend_from_slice(&0u16.to_le_bytes());
        records.push(2);
        records.push(0);
    }
    let n = strings.len() as u32;
    strings[0..4].copy_from_slice(&n.to_le_bytes());
    data[12..16].copy_from_slice(&(count + pairs.len() as u32).to_le_bytes());
    data.truncate(strings_at);
    data.extend(records);
    data.extend(strings);
    data
}

/// ltcg.lcs_length: the longest common subsequence of two byte strings (bit-parallel, Hyyro 2004).
pub fn lcs_length(a: &[u8], b: &[u8]) -> usize {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let n = b.len();
    if n == 0 {
        return 0;
    }
    let words = (n + 63) / 64;
    let mut masks = vec![vec![0u64; words]; 256];
    for (i, &c) in b.iter().enumerate() {
        masks[c as usize][i / 64] |= 1u64 << (i % 64);
    }
    let top = if n % 64 == 0 { u64::MAX } else { (1u64 << (n % 64)) - 1 };
    let mut v = vec![u64::MAX; words];
    v[words - 1] = top;
    let mut sum = vec![0u64; words];
    let mut diff = vec![0u64; words];
    for &c in a {
        let mask = &masks[c as usize];
        let (mut carry, mut borrow) = (0u64, 0u64);
        for k in 0..words {
            let u = v[k] & mask[k];
            let (s1, o1) = v[k].overflowing_add(u);
            let (s2, o2) = s1.overflowing_add(carry);
            sum[k] = s2;
            carry = (o1 || o2) as u64;
            let (d1, b1) = v[k].overflowing_sub(u);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[k] = d2;
            borrow = (b1 || b2) as u64;
        }
        for k in 0..words {
            v[k] = sum[k] | diff[k];
        }
        v[words - 1] &= top;
    }
    n - v.iter().map(|x| x.count_ones() as usize).sum::<usize>()
}

/// date.today().isoformat() (local time).
pub fn today() -> String {
    std::process::Command::new("date")
        .arg("+%Y-%m-%d")
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default()
}

/// tools/quality.py's measure, as ltcg.py scores reads it: the game functions ({rva: size}) and each one's
/// (status, score).
pub fn quality_measure(ltcg: &Ltcg) -> R<(IndexMap<i64, i64>, HashMap<i64, (String, f64)>)> {
    let p = &ltcg.project;
    let (low, high) = p.text_range();
    let library = p.library()?;
    let mut ranges = Vec::new();
    if let Some(Value::Object(origins)) = p.settings.get("origins") {
        for (_, entry) in origins {
            let items = match entry {
                Value::Object(_) => get(entry, "ranges").and_then(|r| r.as_array()).cloned().unwrap_or_default(),
                Value::Array(a) => a.clone(),
                _ => Vec::new(),
            };
            for text in items {
                let t = match &text {
                    Value::String(s) => s.clone(),
                    other => other.to_string(),
                };
                let (start, end) = t.split_once('-').unwrap_or((&t, ""));
                ranges.push((py::int16(start)?, py::int16(end)?));
            }
        }
    }
    // extents in the file's order
    let table = p.path("extents", "local/bfb/extents.json");
    if !table.exists() {
        let _ = p.engine_run(&["extents"], true)?;
    }
    let mut functions = IndexMap::new();
    if let Value::Object(map) = p.load_json(&table)? {
        for (k, size) in map {
            let rva = py::int16(&k)?;
            let size = size.as_i64().unwrap_or(0);
            if low <= rva && rva < high && !library.contains(&rva) && !ranges.iter().any(|(s, e)| *s <= rva && rva < *e) {
                functions.insert(rva, size);
            }
        }
    }
    let exact: HashSet<i64> = p.recorded().iter().filter_map(|r| py::int16(r).ok()).collect();
    let index_path = p.bfb_work().join("targets.json");
    let index = if index_path.exists() { p.load_json(&index_path)? } else { json!({}) };
    let kinds = standalone_kinds(ltcg, &functions)?;
    let components = p.root.join("local/bfb/quality/ltcg.json");
    let components = if components.exists() { p.load_json(&components)? } else { json!({}) };
    let mut out = HashMap::new();
    for (&rva, &size) in &functions {
        let entry = get(&index, &hex(rva));
        let row = if exact.contains(&rva) {
            ("exact".to_string(), 1.0)
        } else if let Some(k) = kinds.get(&rva) {
            (k.clone(), 0.0)
        } else if entry.is_none() || get(entry.unwrap(), "status") == Some(&json!("recorded")) {
            ("never_attempted".to_string(), 0.0)
        } else if get(entry.unwrap(), "status") == Some(&json!("mismatch")) {
            let e = entry.unwrap();
            let total = size as f64 + get(e, "candidate_size").and_then(|v| v.as_f64()).unwrap_or(size as f64);
            let mut score = (1.0 - get(e, "distance").and_then(|v| v.as_f64()).unwrap_or(total) / total).max(0.0);
            let component = get(&components, &hex(rva));
            if let Some(c) = component {
                let similarity = get(c, "similarity").and_then(|v| v.as_f64()).unwrap_or(0.0);
                if get(c, "source") == get(e, "source") && similarity > score {
                    score = similarity;
                }
            }
            ("mismatch".to_string(), score)
        } else {
            let status = get(entry.unwrap(), "status").and_then(|v| v.as_str()).unwrap_or("unknown").to_string();
            (status, 0.0)
        };
        out.insert(rva, row);
    }
    Ok((functions, out))
}

/// quality.standalone_kinds: funclets, linker helpers and declared assembly among ``functions``.
fn standalone_kinds(ltcg: &Ltcg, functions: &IndexMap<i64, i64>) -> R<HashMap<i64, String>> {
    let pe = ltcg.reference();
    let mut found: HashMap<i64, String> = HashMap::new();
    for (&rva, &size) in functions {
        let count = (size.div_euclid(4)).clamp(0, 8);
        let mut words = Vec::new();
        for i in 0..count {
            words.push(py::word(pe, rva + 4 * i)?);
        }
        if words.is_empty() {
            continue;
        }
        for &w in &words {
            if w == 0x7D88_02A6 {
                break;
            }
            if w >> 26 == 14 && (w >> 16) & 31 == 12 && (w >> 21) & 31 != 12 {
                found.insert(rva, "funclet".into());
                break;
            }
        }
        if words.len() >= 4 && words[0] >> 24 == 0x01 && words[1] >> 24 == 0x02 && words[2] == 0x7D69_03A6 && words[3] == 0x4E80_0420 {
            found.insert(rva, "linker_helper".into());
            continue;
        }
        if words.len() >= 2 && words[0] >> 16 == 0x3960 {
            let w = words[1];
            if w >> 26 == 31 && matches!((w >> 1) & 0x3FF, 103 | 231) && (w >> 16) & 31 == 11 && (w >> 11) & 31 == 12 {
                found.insert(rva, "linker_helper".into());
                continue;
            }
        }
        let first = words[0];
        let (opcode, base) = (first >> 26, (first >> 16) & 31);
        if !found.contains_key(&rva)
            && base == 12
            && (matches!(opcode, 50 | 54 | 58 | 62 | 4) || (opcode == 31 && matches!((first >> 1) & 0x3FF, 103 | 231)))
        {
            found.insert(rva, "linker_helper".into());
        }
        let register = ((first >> 21) & 31) as i64;
        let displacement = (first & 0xFFFC) as i64 - if first & 0x8000 != 0 { 0x10000 } else { 0 };
        let following = py::word(pe, rva + 4)?;
        if !found.contains_key(&rva) && matches!(opcode, 58 | 62) && base == 1 && first & 3 == 0 && 14 <= register && displacement == 8 * register - 0x108 {
            let expected = if register == 31 {
                if opcode == 58 {
                    0x8181_FFF8u64
                } else {
                    0x9181_FFF8
                }
            } else {
                first as u64 + (1 << 21) + 8
            };
            if following as u64 == expected {
                found.insert(rva, "linker_helper".into());
            }
        }
    }
    const STACK_PROBE: i64 = 0x5957A4;
    if functions.contains_key(&STACK_PROBE) {
        found.insert(STACK_PROBE, "linker_helper".into());
    }
    if let Some(Value::Array(rvas)) = ltcg.project.settings.get("uncompiled").and_then(|u| get(u, "asm")).and_then(|a| get(a, "rvas")) {
        for r in rvas {
            let address = match r {
                Value::Number(n) => n.as_i64().unwrap_or(0),
                Value::String(s) => py::int16(s)?,
                _ => continue,
            };
            if functions.contains_key(&address) {
                found.insert(address, "asm".into());
            }
        }
    }
    Ok(found)
}

/// threading.get_ident()'s role in the cache's temporary names: a number of this thread's own.
fn thread_ident() -> u64 {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(1);
    thread_local! { static ID: u64 = NEXT.fetch_add(1, Ordering::Relaxed); }
    ID.with(|id| *id)
}

/// Whether to export the component's callees: by default (all 1520 recorded components stay exact with it), not
/// with LTCG_EXPORT_CALLEES=0 or `// @ltcg-noexport-callees` in the target's source.
fn export_callees(target_text: &str) -> bool {
    match std::env::var("LTCG_EXPORT_CALLEES").as_deref() {
        Ok("1") => true,
        Ok("0") => false,
        _ => !target_text.contains("@ltcg-noexport-callees"),
    }
}

/// The public functions a link map places in ``objects`` (object file names), the target left out.
fn callee_functions(map: &str, objects: &HashSet<String>, target: &str) -> Vec<String> {
    static RE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let re = RE.get_or_init(|| regex::Regex::new(r"^\s*[0-9a-f]{4}:[0-9a-f]{8}\s+(\S+)\s+[0-9a-f]{8}\s+f\s+(?:i\s+)?(\S+)\s*$").unwrap());
    let mut out = Vec::new();
    for line in map.lines() {
        if line.contains("Static symbols") {
            break;
        }
        if let Some(m) = re.captures(line) {
            let object = m[2].rsplit(':').next().unwrap_or("");
            if objects.contains(object) && &m[1] != target && !out.iter().any(|n: &String| n == &m[1]) {
                out.push(m[1].to_string());
            }
        }
    }
    out
}

/// Resolve `rel` inside `base_dir`, trying exact case first and falling back to component-by-component ASCII
/// case-insensitive matching so Windows/XDK headers (`<WinDef.h>`, `C1XX.DLL`, `sys\types.h`) resolve on Linux.
fn resolve_rel_path(base_dir: &Path, rel: &Path) -> Option<PathBuf> {
    let direct = base_dir.join(rel);
    if direct.is_file() {
        return Some(direct);
    }
    let mut cur = base_dir.to_path_buf();
    let comps: Vec<_> = rel.components().collect();
    if comps.is_empty() {
        return None;
    }
    for (idx, comp) in comps.iter().enumerate() {
        let is_last = idx + 1 == comps.len();
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                cur.pop();
            }
            std::path::Component::Normal(os_name) => {
                let exact = cur.join(os_name);
                if (is_last && exact.is_file()) || (!is_last && exact.is_dir()) {
                    cur = exact;
                    continue;
                }
                let target = os_name.to_string_lossy();
                let entries = std::fs::read_dir(&cur).ok()?;
                let mut matched = None;
                for entry in entries.flatten() {
                    let ename = entry.file_name();
                    if ename.to_string_lossy().eq_ignore_ascii_case(&target) {
                        let p = entry.path();
                        if (is_last && p.is_file()) || (!is_last && p.is_dir()) {
                            matched = Some(p);
                            break;
                        }
                    }
                }
                cur = matched?;
            }
            _ => return None,
        }
    }
    cur.is_file().then_some(cur)
}

/// SHA-256 fingerprint of `cl.exe` and its companion front-end / back-end DLLs (`c1.dll`, `c1xx.dll`, `c2.dll`)
/// so any compiler binary update or toolchain swap immediately invalidates cached `/GL` objects.
pub fn compiler_fingerprint(cl_exe: &Path) -> R<String> {
    let mut buf = Vec::new();
    let bytes = py::read_bytes(cl_exe)?;
    buf.extend_from_slice(b"cl.exe\0");
    buf.extend_from_slice(py::sha256_hex(&bytes).as_bytes());
    buf.push(b'\n');
    if let Some(dir) = cl_exe.parent() {
        for dll in ["c1.dll", "c1xx.dll", "c2.dll"] {
            if let Some(found) = resolve_rel_path(dir, Path::new(dll)) {
                if let Ok(dbytes) = std::fs::read(&found) {
                    buf.extend_from_slice(dll.as_bytes());
                    buf.push(0);
                    buf.extend_from_slice(py::sha256_hex(&dbytes).as_bytes());
                    buf.push(b'\n');
                }
            }
        }
    }
    Ok(py::sha256_hex(&buf))
}

struct ParsedIncludeFile {
    label: String,
    sha256_hex: String,
    /// `(is_quoted, normalized_target)` in source appearance order.
    includes: Vec<(bool, String)>,
}

/// Thread-safe per-build memoizer for transitive `#include "..."` and `#include <...>` dependency digests.
/// Each header file on disk (including shared XDK headers like `<xtl.h>` and project headers under `include/`) is read,
/// SHA-256 hashed, and scanned for nested `#include` directives at most once across all parallel compile tasks.
pub struct IncludeMemo {
    root: PathBuf,
    search_dirs: Vec<PathBuf>,
    parsed: std::sync::Mutex<HashMap<PathBuf, std::sync::Arc<ParsedIncludeFile>>>,
    resolved: std::sync::Mutex<HashMap<(Option<PathBuf>, bool, String), Option<PathBuf>>>,
}

impl IncludeMemo {
    pub fn new(root: &Path, search_dirs: &[PathBuf]) -> Self {
        Self {
            root: root.to_path_buf(),
            search_dirs: search_dirs.to_vec(),
            parsed: std::sync::Mutex::new(HashMap::new()),
            resolved: std::sync::Mutex::new(HashMap::new()),
        }
    }

    fn resolve_include(&self, from_dir: Option<&Path>, is_quoted: bool, target: &str) -> Option<PathBuf> {
        let key_dir = if is_quoted { from_dir.map(Path::to_path_buf) } else { None };
        let cache_key = (key_dir.clone(), is_quoted, target.to_string());
        if let Some(cached) = self.resolved.lock().unwrap().get(&cache_key).cloned() {
            return cached;
        }
        let named = Path::new(target);
        let found = if named.is_absolute() {
            named.is_file().then(|| named.to_path_buf())
        } else {
            let local_hit = if is_quoted {
                key_dir.as_deref().and_then(|d| resolve_rel_path(d, named))
            } else {
                None
            };
            local_hit.or_else(|| self.search_dirs.iter().find_map(|d| resolve_rel_path(d, named)))
        };
        self.resolved.lock().unwrap().insert(cache_key, found.clone());
        found
    }

    fn parse_file(&self, path: &Path) -> Option<std::sync::Arc<ParsedIncludeFile>> {
        use std::sync::{Arc, LazyLock};
        static INCLUDE: LazyLock<regex::Regex> = LazyLock::new(|| {
            regex::Regex::new(r#"(?m)^\s*#\s*include\s*(?:"([^"]+)"|<([^>]+)>)"#).unwrap()
        });
        if let Some(cached) = self.parsed.lock().unwrap().get(path).cloned() {
            return Some(cached);
        }
        let bytes = std::fs::read(path).ok()?;
        let sha256_hex = py::sha256_hex(&bytes);
        let text = String::from_utf8_lossy(&bytes);
        let mut includes = Vec::new();
        for m in INCLUDE.captures_iter(&text) {
            let (is_quoted, raw) = if let Some(q) = m.get(1) {
                (true, q.as_str())
            } else if let Some(a) = m.get(2) {
                (false, a.as_str())
            } else {
                continue;
            };
            let norm = raw.trim().replace('\\', "/");
            if !norm.is_empty() {
                includes.push((is_quoted, norm));
            }
        }
        let label = path
            .strip_prefix(&self.root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        let entry = Arc::new(ParsedIncludeFile { label, sha256_hex, includes });
        let mut guard = self.parsed.lock().unwrap();
        Some(guard.entry(path.to_path_buf()).or_insert_with(|| Arc::clone(&entry)).clone())
    }

    /// Deterministic transitive header digest bytes (`<rel_label>\0<sha256_hex>\n` per reachable header in BFS order).
    /// Labels are stripped of `root` so fresh judge archive trees (`local/judge/<run>/tree/...`) share cache keys with
    /// the main checkout.
    pub fn digest(&self, source: &Path) -> Vec<u8> {
        use std::collections::VecDeque;
        let mut out = Vec::new();
        let mut seen: HashSet<PathBuf> = HashSet::new();
        seen.insert(source.to_path_buf());
        let mut pending = VecDeque::from([source.to_path_buf()]);
        while let Some(file) = pending.pop_front() {
            let Some(parsed) = self.parse_file(&file) else { continue };
            let from_dir = file.parent();
            for (is_quoted, target) in &parsed.includes {
                let Some(path) = self.resolve_include(from_dir, *is_quoted, target) else { continue };
                if seen.insert(path.clone()) && seen.len() <= 2048 {
                    if let Some(hdr) = self.parse_file(&path) {
                        out.extend_from_slice(hdr.label.as_bytes());
                        out.push(0);
                        out.extend_from_slice(hdr.sha256_hex.as_bytes());
                        out.push(b'\n');
                        pending.push_back(path);
                    }
                }
            }
        }
        out
    }
}

/// The file in the work folder naming the objects of the component link in their command-line order.
const LINK_ORDER_FILE: &str = "objects.txt";

/// Writes ``work``/objects.txt: the objects of the component link, one per line, in the order they go to the linker
/// (relative to ``work``, e.g. `tu0/work.obj`, else the file name). Under /LTCG the object order is the order LTCG
/// compiles the modules in and gathers their interprocedural summaries: a re-link of the kept objects (c2reveal,
/// c7solve) gives back the judged build only in this order (the component map lists objects by section, .rdata
/// before .text, and leaves out the objects with no public symbol left).
fn write_link_order(objects: &[PathBuf], work: &Path) -> R<()> {
    let mut text = String::new();
    for o in objects {
        let rel = match o.strip_prefix(work) {
            Ok(r) => r.to_string_lossy().into_owned(),
            Err(_) => name_of(o),
        };
        text.push_str(&rel);
        text.push('\n');
    }
    py::write_bytes(&work.join(LINK_ORDER_FILE), text.as_bytes())
}
