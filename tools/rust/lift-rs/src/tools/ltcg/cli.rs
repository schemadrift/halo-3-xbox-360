//! tools/ltcg.py's command line (main, batch, propagated, scores): the same arguments (argparse's rules for
//! abbreviations, ``--opt=value`` and ``--``), the same printed text and exit status. An exception tools/ltcg.py
//! would not catch ends the program as Python's traceback does: its last line on stderr, exit status 1.

use super::py::{self, hex, PyErr, R};
use super::{lcs_length, quality_measure, BuildResult, Ltcg, STAGES};
use indexmap::IndexMap;
use serde_json::{json, Map, Value};
use std::collections::HashMap;
use std::io::Write;
use std::path::{Path, PathBuf};

const MAIN_USAGE: &str = "usage: ltcg.py [-h] [--diff] [--adiff] [--record] [--keep] rva source [callees ...]\n";
const MAIN_HELP: &str = "\nBuild a target with its callees under /LTCG and compare it.\n\npositional arguments:\n  rva\n  source      the target's source\n  callees     callee sources (default: the exact sources of its narrow callee\n              tree; `none`: the target alone)\n\noptions:\n  -h, --help  show this help message and exit\n  --diff\n  --adiff     the aligned diff: words left unaligned by shape (registers ignored)\n  --record    record the target when exact\n  --keep      keep the build folder under local/bfb/ltcg\n";
const BATCH_USAGE: &str = "usage: ltcg.py [-h] --ready READY [--jobs JOBS] [--out OUT] [--cpp-only]\n               [--record]\n";
const BATCH_HELP: &str = "\noptions:\n  -h, --help     show this help message and exit\n  --ready READY  file of hex RVAs\n  --jobs JOBS\n  --out OUT\n  --cpp-only     only the C++ stages (half the builds)\n  --record       record exact targets\n";
const PROPAGATED_USAGE: &str = "usage: ltcg.py [-h] [--jobs JOBS]\n";
const PROPAGATED_HELP: &str = "\noptions:\n  -h, --help   show this help message and exit\n  --jobs JOBS\n";
const SCORES_USAGE: &str = "usage: ltcg.py [-h] [--jobs JOBS] [--limit LIMIT]\n";
const SCORES_HELP: &str = "\noptions:\n  -h, --help     show this help message and exit\n  --jobs JOBS\n  --limit LIMIT\n";

/// How the program ends early: argparse's exit (status, text for stdout or stderr) or an uncaught exception.
pub enum Exit {
    Usage { code: i32, stdout: String, stderr: String },
    Error(PyErr),
}

impl From<PyErr> for Exit {
    fn from(e: PyErr) -> Exit {
        Exit::Error(e)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Flag,
    Str,
    Int,
}

struct Opt {
    name: &'static str,
    kind: Kind,
    required: bool,
}

/// The values argparse parsed: options by name (flags "1" when given) and the positional strings.
struct Parsed {
    options: HashMap<&'static str, String>,
    positionals: Vec<String>,
}

fn usage_error(usage: &str, message: &str) -> Exit {
    Exit::Usage { code: 2, stdout: String::new(), stderr: format!("{}ltcg.py: error: {}\n", usage, message) }
}

/// argparse over ``args`` (Python 3.14's rules for the parsers tools/ltcg.py declares).
fn parse(args: &[String], options: &[Opt], positional: &[&str], usage: &str, help: &str) -> Result<Parsed, Exit> {
    let negative = regex::Regex::new(r"^-\d+$|^-\d*\.\d+$").unwrap();
    let mut parsed = Parsed { options: HashMap::new(), positionals: Vec::new() };
    let mut extras: Vec<String> = Vec::new();
    let mut i = 0;
    let mut only_positional = false;
    while i < args.len() {
        let arg = &args[i];
        i += 1;
        if only_positional {
            parsed.positionals.push(arg.clone());
            continue;
        }
        if arg == "--" {
            only_positional = true;
            continue;
        }
        if !arg.starts_with('-') || arg == "-" || negative.is_match(arg) {
            parsed.positionals.push(arg.clone());
            continue;
        }
        let (name, explicit) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        // -h / --help and the parser's options, exact or a unique prefix of a long option
        let mut all: Vec<&str> = vec!["-h", "--help"];
        all.extend(options.iter().map(|o| o.name));
        let matched: Vec<&str> = if all.contains(&name.as_str()) {
            vec![all.iter().find(|n| **n == name).copied().unwrap()]
        } else if name.starts_with("--") {
            all.iter().filter(|n| n.starts_with("--") && n.starts_with(name.as_str())).copied().collect()
        } else {
            Vec::new()
        };
        if matched.len() > 1 {
            let joined = matched.join(", ");
            return Err(usage_error(usage, &format!("ambiguous option: {} could match {}", name, joined)));
        }
        let Some(&option) = matched.first() else {
            extras.push(arg.clone());
            continue;
        };
        if option == "-h" || option == "--help" {
            return Err(Exit::Usage { code: 0, stdout: format!("{}{}", usage, help), stderr: String::new() });
        }
        let opt = options.iter().find(|o| o.name == option).unwrap();
        match opt.kind {
            Kind::Flag => {
                if let Some(v) = explicit {
                    return Err(usage_error(usage, &format!("argument {}: ignored explicit argument {}", option, py::repr(&v))));
                }
                parsed.options.insert(opt.name, "1".into());
            }
            Kind::Str | Kind::Int => {
                let value = match explicit {
                    Some(v) => v,
                    None => {
                        let next = args.get(i);
                        match next {
                            Some(n) if !(n.starts_with('-') && n != "-" && !negative.is_match(n)) => {
                                i += 1;
                                n.clone()
                            }
                            _ => return Err(usage_error(usage, &format!("argument {}: expected one argument", option))),
                        }
                    }
                };
                if opt.kind == Kind::Int && int10(&value).is_none() {
                    return Err(usage_error(usage, &format!("argument {}: invalid int value: {}", option, py::repr(&value))));
                }
                parsed.options.insert(opt.name, value);
            }
        }
    }
    let mut missing: Vec<String> = Vec::new();
    for (k, name) in positional.iter().enumerate() {
        if !name.ends_with('*') && parsed.positionals.len() <= k {
            missing.push(name.to_string());
        }
    }
    for o in options {
        if o.required && !parsed.options.contains_key(o.name) {
            missing.push(o.name.to_string());
        }
    }
    if !missing.is_empty() {
        return Err(usage_error(usage, &format!("the following arguments are required: {}", missing.join(", "))));
    }
    let takes_rest = positional.last().map_or(false, |p| p.ends_with('*'));
    if !takes_rest && parsed.positionals.len() > positional.len() {
        extras.extend(parsed.positionals.drain(positional.len()..));
    }
    if !extras.is_empty() {
        return Err(usage_error(usage, &format!("unrecognized arguments: {}", extras.join(" "))));
    }
    Ok(parsed)
}

/// int(text) as argparse's type=int reads it.
fn int10(text: &str) -> Option<i64> {
    let t = text.trim();
    let (neg, digits) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    if digits.is_empty() || digits.starts_with('_') || digits.ends_with('_') || digits.contains("__") {
        return None;
    }
    let clean: String = digits.chars().filter(|c| *c != '_').collect();
    if !clean.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let v: i64 = clean.parse().ok()?;
    Some(if neg { -v } else { v })
}

fn out(text: &str) {
    let stdout = std::io::stdout();
    let mut lock = stdout.lock();
    let _ = lock.write_all(text.as_bytes());
    let _ = lock.write_all(b"\n");
    let _ = lock.flush();
}

/// The program: tools/ltcg.py's ``__main__`` (exit status returned).
pub fn main(args: &[String]) -> i32 {
    let outcome = run(args);
    match outcome {
        Ok(code) => code,
        Err(Exit::Usage { code, stdout, stderr }) => {
            print!("{}", stdout);
            eprint!("{}", stderr);
            let _ = std::io::stdout().flush();
            code
        }
        Err(Exit::Error(e)) => {
            let _ = std::io::stdout().flush();
            if e.kind == "SystemExit" {
                eprintln!("{}", e.msg);
            } else {
                eprintln!("Traceback (most recent call last):\n  (tools/rust/lift-rs ltcg)\n{}", e.traceback_line());
            }
            1
        }
    }
}

fn run(args: &[String]) -> Result<i32, Exit> {
    let first = args.first().map(String::as_str);
    if first == Some("native-objects") {
        if args.len() != 4 {
            return Err(usage_error("usage: ltcg native-objects UNITS WORK OBJECTS\n", "expected three paths"));
        }
        let work = py::resolve(Path::new(&args[2]));
        // (the build's private temporary directory, set before any thread starts: shell::use_private_tmpdir)
        std::fs::create_dir_all(&work).map_err(|e| py::os_error(&e, &work))?;
        crate::tools::shell::use_private_tmpdir(&work);
        let ltcg = Ltcg::open(&super::project::Project::default_root())?;
        let sources: Vec<PathBuf> = py::read_text(Path::new(&args[1]))?.lines()
            .filter(|s| !s.trim().is_empty()).map(|s| ltcg.project.root.join(s.trim())).collect();
        let native = sources.iter().cloned().collect();
        let objects = ltcg.compile_sources_opaque(&sources, &work, &native)?;
        let manifest = objects.values().map(|p| format!("{}\n", p.display())).collect::<String>();
        std::fs::write(&args[3], manifest).map_err(|e| py::os_error(&e, Path::new(&args[3])))?;
        return Ok(0);
    }
    if first == Some("scores") {
        return scores_main(&args[1..]);
    }
    if first == Some("batch") {
        return batch_main(&args[1..]);
    }
    if first == Some("propagated") {
        return propagated_main(&args[1..]);
    }
    if first == Some("funclets") {
        return funclets_main(&args[1..]);
    }
    if first == Some("many") {
        return many_main(&args[1..]);
    }
    if first == Some("escapes") {
        return escapes_main(&args[1..]);
    }
    let options = [
        Opt { name: "--diff", kind: Kind::Flag, required: false },
        Opt { name: "--adiff", kind: Kind::Flag, required: false },
        Opt { name: "--record", kind: Kind::Flag, required: false },
        Opt { name: "--keep", kind: Kind::Flag, required: false },
    ];
    let parsed = parse(args, &options, &["rva", "source", "callees*"], MAIN_USAGE, MAIN_HELP)?;
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let keep = parsed.options.contains_key("--keep");
    let rva = py::int16(&parsed.positionals[0])?;
    let source = parsed.positionals[1].clone();
    let callees = &parsed.positionals[2..];
    // a funclet is built as its parent: the parent's callee tree, the parent's retail interface
    let built = ltcg.funclet_parent(rva)?.unwrap_or(rva);
    // `none` as the only callee: the target alone (a component of one source, as when no callee is recorded)
    let (sources, missing): (Vec<PathBuf>, Vec<i64>) = if !callees.is_empty() {
        let mut s = vec![PathBuf::from(&source)];
        s.extend(callees.iter().filter(|c| !(callees.len() == 1 && c.as_str() == "none")).map(PathBuf::from));
        (s, Vec::new())
    } else {
        ltcg.component_sources(built, Path::new(&source))?
    };
    if !missing.is_empty() {
        out(&format!(
            "callees without an exact source (the component may not reproduce retail's registers): {}",
            missing.iter().map(|c| hex(*c)).collect::<Vec<_>>().join(", ")
        ));
    }
    let stuck = ltcg.blocked(built, &ltcg.interfaces()?)?;
    if !stuck.is_empty() {
        out(&format!(
            "retail keeps registers across calls this build cannot reproduce (callee interface unknown): {}",
            stuck
                .iter()
                .map(|(c, r)| format!("{} ({})", hex(*c), r.iter().cloned().collect::<Vec<_>>().join(", ")))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let shown: Vec<String> = sources.iter().map(|s| s.to_string_lossy().into_owned()).collect();
    let mut result = ltcg.build(rva, &shown, None, true, if keep { Some(true) } else { None })?;
    let candidate = match result.shift_remove("candidate") {
        Some(Value::String(h)) => (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect(),
        _ => Vec::new(),
    };
    if parsed.options.contains_key("--diff") && !candidate.is_empty() {
        let size = result.get("size").and_then(|v| v.as_i64()).ok_or_else(|| PyErr::key("size"))?;
        let reference = py::slice(&ltcg.project.reference, rva, rva + size.max(candidate.len() as i64)).to_vec();
        out(&ltcg.side_by_side(&candidate, &reference, rva + super::project::RETAIL_BASE)?.join("\n"));
    }
    // the aligned diff (regblind's alignment): only the unaligned words, in hunks
    if parsed.options.contains_key("--adiff") && !candidate.is_empty() {
        let size = result.get("size").and_then(|v| v.as_i64()).ok_or_else(|| PyErr::key("size"))?;
        let reference = py::slice(&ltcg.project.reference, rva, rva + size).to_vec();
        out(&ltcg.aligned_diff(&candidate, &reference, rva + super::project::RETAIL_BASE)?.join("\n"));
    }
    out(&py::dumps(&Value::Object(result.clone()), Some(1), false));
    if parsed.options.contains_key("--record") {
        if result.get("status") == Some(&json!("exact")) {
            ltcg.record(rva, &sources, &result, "authored", None)?;
            match result.get("funclet_of").and_then(|p| p.as_str()) {
                Some(p) => out(&format!("recorded {:#x} as a funclet of {} (its LTCG component of {} sources)", rva, p, sources.len())),
                None => out(&format!("recorded {:#x} as an LTCG component of {} sources", rva, sources.len())),
            }
        } else {
            out("not recorded: not exact");
            return Ok(1);
        }
    }
    Ok(0)
}

fn jobs_of(parsed: &Parsed, default: i64) -> i64 {
    parsed.options.get("--jobs").and_then(|v| int10(v)).unwrap_or(default)
}

fn batch_main(args: &[String]) -> Result<i32, Exit> {
    let options = [
        Opt { name: "--ready", kind: Kind::Str, required: true },
        Opt { name: "--jobs", kind: Kind::Int, required: false },
        Opt { name: "--out", kind: Kind::Str, required: false },
        Opt { name: "--cpp-only", kind: Kind::Flag, required: false },
        Opt { name: "--record", kind: Kind::Flag, required: false },
    ];
    let parsed = parse(args, &options, &[], BATCH_USAGE, BATCH_HELP)?;
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let jobs = jobs_of(&parsed, 8);
    let out_path = match parsed.options.get("--out") {
        Some(o) => PathBuf::from(o),
        None => ltcg.project.root.join("local/bfb/ltcg-attempt.json"),
    };
    let ready = py::read_text(Path::new(&parsed.options["--ready"]))?;
    let mut rvas = Vec::new();
    for x in ready.split_whitespace() {
        rvas.push(py::int16(x)?);
    }
    let stages: Vec<(&str, bool)> = if parsed.options.contains_key("--cpp-only") {
        STAGES.iter().filter(|s| s.0 == "c++").copied().collect()
    } else {
        STAGES.to_vec()
    };
    let best = ltcg.attempt(&rvas, jobs, &stages)?;
    let mut best = best;
    if parsed.options.contains_key("--record") {
        for (&rva, (score, _label, sources, _result)) in best.iter_mut() {
            if *score == 0 {
                let first = PathBuf::from(&sources[0]);
                let ext = first.extension().map(|e| format!(".{}", e.to_string_lossy())).unwrap_or_default();
                let final_path = ltcg.source_path(rva, &ext);
                py::mkdir_p(final_path.parent().unwrap())?;
                py::copyfile(&first, &final_path)?;
                let mut again_sources = vec![final_path.to_string_lossy().into_owned()];
                again_sources.extend(sources[1..].iter().cloned());
                *sources = again_sources.clone();
                let again = ltcg.build(rva, &again_sources, None, false, None)?;
                if again.get("status") == Some(&json!("exact")) {
                    let paths: Vec<PathBuf> = again_sources.iter().map(PathBuf::from).collect();
                    ltcg.record(rva, &paths, &again, "automatic (ltcg component)", None)?;
                } else {
                    std::fs::remove_file(&final_path).map_err(|e| py::os_error(&e, &final_path))?;
                }
            }
        }
    }
    let mut table = Map::new();
    for (rva, (score, label, sources, result)) in &best {
        table.insert(hex(*rva), json!([score, label, sources, result]));
    }
    py::write_bytes(&out_path, py::dumps(&Value::Object(table), Some(1), false).as_bytes())?;
    let mut counts: IndexMap<&str, i64> = IndexMap::new();
    for (score, _, _, _) in best.values() {
        let k = if *score == 0 {
            "exact"
        } else if *score < 1_000_000 {
            "mismatch"
        } else {
            "failed"
        };
        *counts.entry(k).or_insert(0) += 1;
    }
    let shown: Vec<String> = counts.iter().map(|(k, v)| format!("'{}': {}", k, v)).collect();
    out(&format!("{{{}}} of {}", shown.join(", "), rvas.len()));
    Ok(0)
}

/// Path.glob("*/*/sub_*.*") under ``base`` (directory order, as os.scandir lists).
fn glob_propagate(base: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let list = |dir: &Path| -> Vec<std::fs::DirEntry> {
        std::fs::read_dir(dir).map(|d| d.flatten().collect()).unwrap_or_default()
    };
    for a in list(base) {
        if !a.path().is_dir() {
            continue;
        }
        for b in list(&a.path()) {
            if !b.path().is_dir() {
                continue;
            }
            for c in list(&b.path()) {
                let name = c.file_name().to_string_lossy().into_owned();
                if name.starts_with("sub_") && name[4..].contains('.') {
                    out.push(c.path());
                }
            }
        }
    }
    out
}

fn propagated_main(args: &[String]) -> Result<i32, Exit> {
    let options = [Opt { name: "--jobs", kind: Kind::Int, required: false }];
    let parsed = parse(args, &options, &[], PROPAGATED_USAGE, PROPAGATED_HELP)?;
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let jobs = jobs_of(&parsed, 6);
    let interfaces = ltcg.interfaces()?;
    let done: std::collections::HashSet<i64> = ltcg.project.recorded().iter().filter_map(|r| py::int16(r).ok()).collect();
    let mut found: IndexMap<i64, Vec<PathBuf>> = IndexMap::new();
    for path in glob_propagate(&ltcg.project.bfb_work().join("propagate")) {
        let stem = path.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
        let rva = py::int16(stem.get(4..).unwrap_or(""))?;
        if !done.contains(&rva) && ltcg.funclet_parent(rva)?.is_none() && ltcg.blocked(rva, &interfaces)?.is_empty() {
            found.entry(rva).or_default().push(path);
        }
    }
    out(&format!("{} unmatched targets with propagated sources", found.len()));
    let one = |(rva, paths): (i64, Vec<PathBuf>)| -> R<Option<i64>> {
        for path in paths {
            let (sources, _) = ltcg.component_sources(rva, &path)?;
            let shown: Vec<String> = sources.iter().map(|s| s.to_string_lossy().into_owned()).collect();
            let result = match ltcg.build(rva, &shown, None, false, None) {
                Ok(r) => r,
                Err(_) => continue,
            };
            if result.get("status") == Some(&json!("exact")) {
                let ext = path.extension().map(|e| format!(".{}", e.to_string_lossy())).unwrap_or_default();
                let final_path = ltcg.source_path(rva, &ext);
                py::mkdir_p(final_path.parent().unwrap())?;
                py::copyfile(&path, &final_path)?;
                let (sources, _) = ltcg.component_sources(rva, &final_path)?;
                let shown: Vec<String> = sources.iter().map(|s| s.to_string_lossy().into_owned()).collect();
                let result = ltcg.build(rva, &shown, None, false, None)?;
                if result.get("status") == Some(&json!("exact")) {
                    ltcg.record(rva, &sources, &result, "propagated (ltcg component)", None)?;
                    return Ok(Some(rva));
                }
                std::fs::remove_file(&final_path).map_err(|e| py::os_error(&e, &final_path))?;
            }
        }
        Ok(None)
    };
    let mut exact = Vec::new();
    super::ordered_map(jobs, found.into_iter().collect(), one, |_, r| {
        if let Some(rva) = r? {
            exact.push(rva);
        }
        Ok(())
    })?;
    out(&format!("{} exact: {}", exact.len(), exact.iter().map(|r| hex(*r)).collect::<Vec<_>>().join(", ")));
    Ok(0)
}

fn scores_main(args: &[String]) -> Result<i32, Exit> {
    let options = [
        Opt { name: "--jobs", kind: Kind::Int, required: false },
        Opt { name: "--limit", kind: Kind::Int, required: false },
    ];
    let parsed = parse(args, &options, &[], SCORES_USAGE, SCORES_HELP)?;
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let p = &ltcg.project;
    let jobs = jobs_of(&parsed, 6);
    let limit = parsed.options.get("--limit").and_then(|v| int10(v));
    let index = p.load_json(&p.bfb_work().join("targets.json"))?;
    let interfaces = ltcg.interfaces()?;
    let mut records: HashMap<i64, Value> = HashMap::new();
    for r in p.records() {
        let rva = r.get("rva").and_then(|v| v.as_str()).ok_or_else(|| PyErr::key("rva"))?.to_string();
        records.insert(py::int16(&rva)?, r);
    }
    let library = p.library()?;
    let (functions, table) = quality_measure(&ltcg)?;
    let entry = |v: &Value, k: &str| v.get(k).cloned();
    let mut targets: Vec<i64> = table
        .iter()
        .filter(|(r, (status, _))| {
            status == "mismatch"
                && super::truthy(index.get(hex(**r)).and_then(|e| e.get("source")))
                && super::truthy(interfaces.get(hex(**r)).and_then(|e| e.get("kept")))
        })
        .map(|(r, _)| *r)
        .collect();
    targets.sort();
    if let Some(l) = limit {
        let n = targets.len() as i64;
        let end = if l < 0 { (n + l).max(0) } else { l.min(n) };
        targets.truncate(end as usize);
    }
    let scores_path = p.root.join("local/bfb/quality/ltcg.json");
    let mut known: Map<String, Value> = if scores_path.exists() {
        match p.load_json(&scores_path)? {
            Value::Object(m) => m,
            _ => Map::new(),
        }
    } else {
        Map::new()
    };
    let source_of = |rva: i64| -> R<String> {
        index
            .get(hex(rva))
            .and_then(|e| e.get("source"))
            .and_then(|s| s.as_str())
            .map(String::from)
            .ok_or_else(|| PyErr::key("source"))
    };
    let one = |rva: i64| -> R<(i64, Value)> {
        let source = source_of(rva)?;
        let mut callees: Vec<String> = Vec::new();
        let calls = interfaces.get(hex(rva)).and_then(|e| e.get("calls")).and_then(|c| c.as_array()).cloned().unwrap_or_default();
        for callee in calls {
            let c = py::int16(callee.as_str().unwrap_or(""))?;
            if c == rva || library.contains(&c) {
                continue;
            }
            if let Some(r) = records.get(&c) {
                let s = r.get("source").and_then(|v| v.as_str()).ok_or_else(|| PyErr::key("source"))?;
                callees.push(p.root.join(s).to_string_lossy().into_owned());
            } else if index.get(hex(c)).and_then(|e| entry(e, "status")) == Some(json!("mismatch"))
                && super::truthy(index.get(hex(c)).and_then(|e| e.get("source")))
            {
                let s = index[hex(c)]["source"].as_str().unwrap_or("").to_string();
                callees.push(p.root.join(s).to_string_lossy().into_owned());
            }
        }
        let mut sources = vec![p.root.join(&source).to_string_lossy().into_owned()];
        for c in callees {
            if !sources[1..].contains(&c) {
                sources.push(c);
            }
        }
        let result: BuildResult = match ltcg.build(rva, &sources, None, true, None) {
            Ok(r) => r,
            Err(e) => return Ok((rva, json!({"source": source, "status": format!("error: {}", py::head_chars(&e.msg, 120))}))),
        };
        let candidate: Vec<u8> = match result.get("candidate") {
            Some(Value::String(h)) => (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect(),
            _ => Vec::new(),
        };
        let status = result.get("status").cloned().unwrap_or(Value::Null);
        if candidate.is_empty() {
            return Ok((rva, json!({"source": source, "status": status})));
        }
        let size = *functions.get(&rva).ok_or_else(|| PyErr::key_int(rva))?;
        let reference = py::slice(&p.reference, rva, rva + size);
        let similarity = py::round(2.0 * lcs_length(&candidate, reference) as f64 / (candidate.len() + reference.len()) as f64, 6);
        Ok((rva, json!({"source": source, "status": status, "callees": sources.len() - 1, "similarity": similarity})))
    };
    let mut pending = Vec::new();
    for &r in &targets {
        let have = known.get(&hex(r)).and_then(|k| k.get("source")).cloned();
        if have != Some(json!(source_of(r)?)) {
            pending.push(r);
        }
    }
    let total = pending.len();
    super::ordered_map(jobs, pending.clone(), one, |n, row| {
        let (rva, row) = row?;
        let n = n + 1;
        known.insert(hex(rva), row);
        if n % 200 == 0 || n == total {
            py::write_bytes(&scores_path, py::dumps(&Value::Object(known.clone()), Some(1), true).as_bytes())?;
            out(&format!("{}/{} components built", n, total));
        }
        Ok(())
    })?;
    let better = targets
        .iter()
        .filter(|r| {
            let s = known.get(&hex(**r)).and_then(|k| k.get("similarity")).and_then(|v| v.as_f64()).unwrap_or(0.0);
            s > table[r].1
        })
        .count();
    out(&format!(
        "{} mismatches keep registers across calls; {} built; the component beats the single-file build for {}",
        targets.len(),
        total,
        better
    ));
    Ok(0)
}

const FUNCLETS_USAGE: &str = "usage: ltcg funclets [-h] [--check] [--record] [--jobs JOBS] [--status STATUS]\n";
const FUNCLETS_HELP: &str = "\nThe SEH funclets among the targets (handlers and targets of retail's scope tables), each with its parent.\nWithout options: one line per funclet (rva, parent, funclet recorded, parent's record kind).\n\noptions:\n  -h, --help       show this help message and exit\n  --check          build every unrecorded funclet whose parent is recorded, as the parent's recorded component\n  --record         record the exact ones (comparison ltcg_component, funclet_of <parent>)\n  --jobs JOBS\n  --status STATUS  write the exact ones as STATUS.tsv rows (EXACT, note `ltcg funclet of <parent>`), the\n                   parent's source copied beside it\n";

/// The sources a record builds from: its component's, else its own source.
fn record_sources(ltcg: &Ltcg, record: &Value) -> Vec<PathBuf> {
    let root = &ltcg.project.root;
    match record.get("component").and_then(|c| c.as_array()) {
        Some(entries) if !entries.is_empty() => {
            entries.iter().filter_map(|e| e.get("source").and_then(|s| s.as_str())).map(|s| root.join(s)).collect()
        }
        _ => record.get("source").and_then(|s| s.as_str()).map(|s| vec![root.join(s)]).unwrap_or_default(),
    }
}

/// ``ltcg funclets``: list the funclets; ``--check`` / ``--record`` / ``--status`` build those whose parent is
/// recorded from the parent's recorded sources.
fn funclets_main(args: &[String]) -> Result<i32, Exit> {
    let options = [
        Opt { name: "--check", kind: Kind::Flag, required: false },
        Opt { name: "--record", kind: Kind::Flag, required: false },
        Opt { name: "--jobs", kind: Kind::Int, required: false },
        Opt { name: "--status", kind: Kind::Str, required: false },
    ];
    let parsed = parse(args, &options, &[], FUNCLETS_USAGE, FUNCLETS_HELP)?;
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let parents = ltcg.funclet_parents()?;
    let records = ltcg.records_by_rva()?;
    let kind = |r: i64| -> String {
        records
            .get(&r)
            .map(|v| v.get("comparison").and_then(|c| c.as_str()).unwrap_or("record").to_string())
            .unwrap_or_else(|| "-".into())
    };
    let check = ["--check", "--record", "--status"].iter().any(|o| parsed.options.contains_key(o));
    let recorded = parents.keys().filter(|f| records.contains_key(f)).count();
    let ready: Vec<(i64, i64)> =
        parents.iter().filter(|(f, p)| !records.contains_key(f) && records.contains_key(p)).map(|(f, p)| (*f, *p)).collect();
    out(&format!(
        "{} funclets of {} parents; {} recorded; {} unrecorded with a recorded parent",
        parents.len(),
        parents.values().collect::<std::collections::BTreeSet<_>>().len(),
        recorded,
        ready.len()
    ));
    if !check {
        for (f, p) in &parents {
            out(&format!("{}\t{}\t{}\t{}", hex(*f), hex(*p), kind(*f), kind(*p)));
        }
        return Ok(0);
    }
    let jobs = jobs_of(&parsed, 4);
    let mut exact: Vec<(i64, i64, Vec<PathBuf>)> = Vec::new();
    let mut failure: Option<PyErr> = None;
    super::ordered_map(
        jobs,
        ready.clone(),
        |(f, p)| -> R<(i64, i64, Vec<PathBuf>, BuildResult)> {
            let sources = record_sources(&ltcg, &records[&p]);
            let shown: Vec<String> = sources.iter().map(|s| s.to_string_lossy().into_owned()).collect();
            let result = ltcg.build(f, &shown, None, false, None)?;
            Ok((f, p, sources, result))
        },
        |_, r| {
            match r {
                Ok((f, p, sources, result)) => {
                    let status = result.get("status").and_then(|s| s.as_str()).unwrap_or("?").to_string();
                    let notes = result.get("notes").map(|n| n.to_string()).unwrap_or_default();
                    out(&format!(
                        "{}\tfunclet of {}\t{}\t{}\t{}",
                        hex(f),
                        hex(p),
                        status,
                        result.get("differing_bytes").map(|v| v.to_string()).unwrap_or_default(),
                        notes
                    ));
                    if status == "exact" {
                        if parsed.options.contains_key("--record") {
                            ltcg.record(f, &sources, &result, "authored (funclet of a recorded parent)", None)?;
                        }
                        exact.push((f, p, sources));
                    }
                }
                Err(e) => {
                    if failure.is_none() {
                        failure = Some(e);
                    }
                }
            }
            Ok(())
        },
    )?;
    if let Some(e) = failure {
        return Err(e.into());
    }
    if let Some(status) = parsed.options.get("--status") {
        let path = PathBuf::from(status);
        let folder = path.parent().map(Path::to_path_buf).unwrap_or_default();
        let mut text = if path.exists() { py::read_text(&path)? } else { "rva\tscore\tstate\tfile\tnote\n".to_string() };
        for (f, p, sources) in &exact {
            let first = &sources[0];
            let name = first.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
            let copy = folder.join(&name);
            if !copy.exists() {
                py::copyfile(first, &copy)?;
            }
            let callees: Vec<String> =
                sources[1..].iter().map(|s| py::relative_to(s, &ltcg.project.root)).collect::<R<Vec<_>>>()?;
            text.push_str(&format!(
                "{}\t1.000\tEXACT\t{}\tltcg funclet of {}: exact inside the parent's recorded component{}\n",
                hex(*f),
                name,
                hex(*p),
                if callees.is_empty() { String::new() } else { format!(" (callees {})", callees.join(" ")) }
            ));
        }
        py::write_bytes(&path, text.as_bytes())?;
    }
    out(&format!(
        "{} of {} exact{}",
        exact.len(),
        ready.len(),
        if parsed.options.contains_key("--record") { " (recorded)" } else { "" }
    ));
    Ok(0)
}

const MANY_USAGE: &str = "usage: ltcg many [-h] --list LIST [--jobs JOBS] [--out OUT]\n";
const MANY_HELP: &str = "\nJudge many components, one per line of LIST (nothing recorded):\n  <rva>                          the record's own component (its sources, in order)\n  <rva> <source> default         the source with its default callee tree\n  <rva> <source> none            the source alone\n  <rva> <source> <callee> ...    the source with these callees\nA `#` starts a comment. One TSV row per line (rva, status, differing bytes, regblind, alias names, sources),\nprinted in LIST's order and written to OUT.\n\noptions:\n  -h, --help     show this help message and exit\n  --list LIST\n  --jobs JOBS\n  --out OUT\n";

/// ``ltcg many``: judge a list of components (records' or given sources) and print one row each.
fn many_main(args: &[String]) -> Result<i32, Exit> {
    let options = [
        Opt { name: "--list", kind: Kind::Str, required: true },
        Opt { name: "--jobs", kind: Kind::Int, required: false },
        Opt { name: "--out", kind: Kind::Str, required: false },
    ];
    let parsed = parse(args, &options, &[], MANY_USAGE, MANY_HELP)?;
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let jobs = jobs_of(&parsed, 4);
    let text = py::read_text(Path::new(&parsed.options["--list"]))?;
    let records = ltcg.records_by_rva()?;
    let root = ltcg.project.root.clone();
    let mut items: Vec<(i64, Vec<String>)> = Vec::new();
    for line in text.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split_whitespace().collect();
        let rva = py::int16(fields[0])?;
        let built = ltcg.funclet_parent(rva)?.unwrap_or(rva);
        let sources: Vec<PathBuf> = if fields.len() == 1 {
            match records.get(&rva) {
                Some(r) => record_sources(&ltcg, r),
                None => Vec::new(),
            }
        } else {
            let source = root.join(fields[1]);
            match &fields[2..] {
                [] | ["default"] => ltcg.component_sources(built, &source)?.0,
                ["none"] => vec![source],
                callees => std::iter::once(source).chain(callees.iter().map(|c| root.join(c))).collect(),
            }
        };
        items.push((rva, sources.iter().map(|s| s.to_string_lossy().into_owned()).collect()));
    }
    let mut rows: Vec<String> = Vec::new();
    super::ordered_map(
        jobs,
        items,
        |(rva, sources)| -> (i64, usize, R<BuildResult>) {
            if sources.is_empty() {
                return (rva, 0, Err(PyErr::new("KeyError", "no record")));
            }
            let n = sources.len();
            (rva, n, ltcg.build(rva, &sources, None, false, None))
        },
        |_, (rva, n, result)| {
            let row = match result {
                Ok(r) => {
                    let get = |k: &str| r.get(k).map(|v| match v {
                        Value::String(s) => s.clone(),
                        other => other.to_string(),
                    });
                    let alias = r
                        .get("alias")
                        .and_then(|a| a.as_array())
                        .map(|a| a.iter().filter_map(|x| x.as_str()).collect::<Vec<_>>().join(","))
                        .unwrap_or_default();
                    let alias = if r.contains_key("alias_tried") { "(fell back without alias)".to_string() } else { alias };
                    format!(
                        "{}\t{}\t{}\t{}\t{}\t{}",
                        hex(rva),
                        get("status").unwrap_or_default(),
                        get("differing_bytes").unwrap_or_else(|| "-".into()),
                        get("regblind_differing").unwrap_or_else(|| "-".into()),
                        if alias.is_empty() { "-".to_string() } else { alias },
                        n
                    )
                }
                Err(e) => format!("{}\terror\t-\t-\t-\t{}\t{}", hex(rva), n, py::head_chars(&e.msg.replace(['\n', '\t'], " "), 200)),
            };
            out(&row);
            rows.push(row);
            Ok(())
        },
    )?;
    if let Some(o) = parsed.options.get("--out") {
        py::write_bytes(Path::new(o), (rows.join("\n") + "\n").as_bytes())?;
    }
    Ok(0)
}

/// ``ltcg escapes [NAME|0xADDRESS ...]``: where retail's code lets the address of these data escape (alias.rs), or
/// every escaped datum with its number of sites. A TLS datum is named by its address in the image's .tls.
fn escapes_main(args: &[String]) -> Result<i32, Exit> {
    let ltcg = Ltcg::open(&super::project::Project::default_root())?;
    let pe = &ltcg.project.reference;
    let escapes = super::alias::escaped(pe, &ltcg.project.extents()?);
    let sections = crate::pe::pe_sections(pe);
    let tls = sections.iter().find(|s| s.name == ".tls").map(|s| s.va).unwrap_or(0);
    let names = ltcg.project.named_rvas()?;
    if args.is_empty() {
        let mut keys: Vec<&(bool, i64)> = escapes.sites.keys().collect();
        keys.sort();
        for k in keys {
            let address = if k.0 { super::project::RETAIL_BASE + tls + k.1 } else { k.1 };
            out(&format!("{:#x}\t{}\t{}", address, if k.0 { "tls" } else { "data" }, escapes.sites[k].len()));
        }
        return Ok(0);
    }
    for a in args {
        let address = if let Some(h) = a.strip_prefix("DAT_") {
            i64::from_str_radix(h, 16).map_err(|_| PyErr::new("ValueError", a.clone()))?
        } else if a.starts_with("0x") {
            py::int16(a)?
        } else {
            names.get(a).map(|r| r + super::project::RETAIL_BASE).ok_or_else(|| PyErr::key(a))?
        };
        let rva = address - super::project::RETAIL_BASE;
        let key = if rva >= tls && rva < tls + 0x1000 { (true, rva - tls) } else { (false, address) };
        let sites = escapes.sites.get(&key).cloned().unwrap_or_default();
        out(&format!("{} {:#x} ({}): {} sites", a, address, if key.0 { "tls" } else { "data" }, sites.len()));
        for (site, kind) in sites.iter().take(20) {
            out(&format!("  {:#x}\t{}", site + super::project::RETAIL_BASE, kind));
        }
    }
    Ok(0)
}
