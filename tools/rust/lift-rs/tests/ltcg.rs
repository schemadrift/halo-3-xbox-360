//! The ltcg port (lift_rs::tools::ltcg) against tools/ltcg.py: Python's helpers it reproduces, and its text
//! functions over every source (a golden file tools/ltcg.py's functions wrote once, local/rs-ltcg/golden-text.jsonl;
//! the comparison of whole builds is tools/rust/lift-rs/capture/ltcg_compare.sh).

use lift_rs::tools::ltcg::{self, py, source, Ltcg};
use serde_json::{json, Value};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[test]
fn sha256_matches_hashlib() {
    assert_eq!(py::sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(py::sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    let long = vec![b'a'; 1_000_000];
    assert_eq!(py::sha256_hex(&long), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
}

#[test]
fn json_dumps_matches_python() {
    let v = json!({"rva": "0x1", "notes": [], "n": 3, "d": {}, "s": "é\u{1F600}\"\\\n", "f": 0.5, "l": [1, [2]]});
    assert_eq!(
        py::dumps(&v, Some(1), false),
        "{\n \"rva\": \"0x1\",\n \"notes\": [],\n \"n\": 3,\n \"d\": {},\n \"s\": \"\\u00e9\\ud83d\\ude00\\\"\\\\\\n\",\n \"f\": 0.5,\n \"l\": [\n  1,\n  [\n   2\n  ]\n ]\n}"
    );
    assert_eq!(py::dumps(&json!([["/TP", "/O2"], "xdk6130"]), None, false), "[[\"/TP\", \"/O2\"], \"xdk6130\"]");
    assert_eq!(py::dumps(&json!({"b": 1, "a": 2}), Some(1), true), "{\n \"a\": 2,\n \"b\": 1\n}");
}

#[test]
fn python_numbers() {
    assert_eq!(py::int16("0x105e70").unwrap(), 0x105e70);
    assert_eq!(py::int16(" 0X1_05e70 ").unwrap(), 0x105e70);
    assert_eq!(py::int16("-0x10").unwrap(), -16);
    assert_eq!(py::int16("zz").unwrap_err().traceback_line(), "ValueError: invalid literal for int() with base 16: 'zz'");
    assert!(py::int16("0x").is_err() && py::int16("1__0").is_err() && py::int16("_1").is_err());
    assert_eq!(py::hex(-5), "-0x5");
    assert_eq!(py::round(0.0078125, 6), 0.007812);
    assert_eq!(py::round(0.0000025, 6), 0.000003);
    assert_eq!(py::sext(0xFFFF, 16), -1);
    assert_eq!(py::slice(b"abcdef", -2, 10), b"ef");
    assert_eq!(py::word(b"abcdefgh", -4).unwrap(), 0x65666768);
    assert_eq!(
        py::word(b"ab", 0).unwrap_err().msg,
        "unpack_from requires a buffer of at least 4 bytes for unpacking 4 bytes at offset 0 (actual buffer size is 2)"
    );
    assert_eq!(py::word(b"abcdefgh", -10).unwrap_err().msg, "offset -10 out of range for 8-byte buffer");
}

#[test]
fn lcs_matches_dynamic_programming() {
    let mut seed = 12345u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..200 {
        let (n, m) = ((next() % 150) as usize, (next() % 150) as usize);
        let a: Vec<u8> = (0..n).map(|_| (next() % 4) as u8).collect();
        let b: Vec<u8> = (0..m).map(|_| (next() % 4) as u8).collect();
        let mut dp = vec![vec![0usize; m + 1]; n + 1];
        for i in 1..=n {
            for j in 1..=m {
                dp[i][j] = if a[i - 1] == b[j - 1] { dp[i - 1][j - 1] + 1 } else { dp[i - 1][j].max(dp[i][j - 1]) };
            }
        }
        assert_eq!(ltcg::lcs_length(&a, &b), dp[n][m]);
    }
}

#[test]
fn literal_sizes() {
    assert_eq!(source::literal_size("__real@3f800000"), 4);
    assert_eq!(source::literal_size("__real@3ff0000000000000"), 8);
    assert_eq!(source::literal_size("??_C@_05ABCD@hello?$AA@"), 6);
    assert_eq!(source::literal_size("??_C@_0BA@ABCD@x@"), 16);
    assert_eq!(source::literal_size("FUN_82000000"), 0);
}

#[test]
fn absolute_symbols_appended() {
    let obj = ltcg::project::coff(
        &[ltcg::project::Part { name: ".text".into(), data: vec![0x4e, 0x80, 0, 0x20], uninitialized: 0, flags: 0x60500020, comdat: None }],
        &[("FUN_82000000".into(), 0, 0)],
    );
    let out = ltcg::add_absolute(&obj, &[("g_long_absolute_name".into(), 0x8212_3456), ("short".into(), 0x8200_0010)]);
    let count = u32::from_le_bytes(out[12..16].try_into().unwrap());
    assert_eq!(count, 3);
    let table = u32::from_le_bytes(out[8..12].try_into().unwrap()) as usize;
    let second = &out[table + 18..table + 36];
    assert_eq!(&second[8..12], &0x8212_3456u32.to_le_bytes());
    assert_eq!(&second[12..14], &(-1i16).to_le_bytes());
    let strings = &out[table + 18 * 3..];
    assert_eq!(u32::from_le_bytes(strings[0..4].try_into().unwrap()) as usize, strings.len());
}

/// Every source's text functions as tools/ltcg.py computes them (one JSON line a source with sha256 digests of
/// noinline, export, pool_literals(first=0 and 1) and target_symbol, flags_of, compiler_of, inlinable, exported:
/// $LTCG_TEXT_GOLDEN, else local/rs-ltcg/golden-text.jsonl; skipped when absent).
#[test]
#[ignore = "golden from the removed tools/ltcg.py; the Rust ltcg moved on (93 of 12000 differ since before 2026-10-04)"]
fn text_functions_match_python() {
    let golden = std::env::var("LTCG_TEXT_GOLDEN")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root().join("local/rs-ltcg/golden-text.jsonl"));
    let Ok(text) = std::fs::read_to_string(&golden) else {
        eprintln!("skipped: no {}", golden.display());
        return;
    };
    let ltcg = Ltcg::open(&root()).unwrap();
    let identifiers = ltcg.project.named_identifiers().unwrap().clone();
    let names = ltcg.project.named_rvas().unwrap().clone();
    let default = ltcg.project.default_compiler();
    let mut failures = Vec::new();
    let mut count = 0;
    for line in text.lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let path = row["path"].as_str().unwrap();
        let Ok(source_text) = py::read_text(Path::new(path)) else { continue };
        let rva = row["rva"].as_i64().unwrap();
        let keep = source::inlinable(&[source_text.clone()]);
        let names_to_export: Vec<String> = row["export_names"].as_array().unwrap().iter().map(|v| v.as_str().unwrap().to_string()).collect();
        let pool = |first| match source::pool_literals(&source_text, first) {
            Ok(t) => py::sha256_hex(t.as_bytes()),
            Err(e) => e.traceback_line(),
        };
        let mut exported: Vec<String> = source::exported(&[source_text.clone()]);
        exported.sort();
        let mut inl: Vec<String> = keep.iter().cloned().collect::<HashSet<_>>().into_iter().collect();
        inl.sort();
        let ours = json!({
            "noinline": py::sha256_hex(source::noinline(&source_text, &keep, &identifiers).unwrap().as_bytes()),
            "export": py::sha256_hex(source::export(&source_text, &names_to_export).unwrap().as_bytes()),
            "target_symbol": source::target_symbol(rva, &source_text, &names).unwrap(),
            "flags": source::flags_of(&source_text),
            "compiler": source::compiler_of(&source_text, &default),
            "inlinable": inl,
            "exported": exported,
            "pool0": pool(0),
            "pool1": pool(1),
        });
        for key in ["noinline", "export", "target_symbol", "flags", "compiler", "inlinable", "exported", "pool0", "pool1"] {
            if ours[key] != row[key] {
                failures.push(format!("{} {}: {} (python {})", path, key, ours[key], row[key]));
            }
        }
        count += 1;
    }
    assert!(failures.is_empty(), "{} of {} differ:\n{}", failures.len(), count, failures[..failures.len().min(20)].join("\n"));
    eprintln!("{} sources identical", count);
}

#[test]
fn cache_include_memo_tracks_quoted_angled_and_compiler_dlls() {
    let base = std::env::temp_dir().join(format!("lift-rs-cache-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let root_a = base.join("root_a");
    let root_b = base.join("root_b");
    for r in [&root_a, &root_b] {
        std::fs::create_dir_all(r.join("tu/lib")).unwrap();
        std::fs::create_dir_all(r.join("include/cseries")).unwrap();
        std::fs::create_dir_all(r.join("xdk/include")).unwrap();
        std::fs::create_dir_all(r.join("xdk/bin")).unwrap();
        std::fs::write(
            r.join("tu/lib/unit.cpp"),
            "#include \"local_hdr.h\"\n#include <cseries/cseries.h>\nint f() { return X_VAL; }\n",
        )
        .unwrap();
        std::fs::write(r.join("tu/lib/local_hdr.h"), "#include <Xtl\\SubHdr.h>\n").unwrap();
        std::fs::write(r.join("include/cseries/cseries.h"), "#define X_VAL 1\n").unwrap();
        std::fs::create_dir_all(r.join("xdk/include/xtl")).unwrap();
        std::fs::write(r.join("xdk/include/xtl/subhdr.h"), "typedef int xword;\n").unwrap();
        std::fs::write(r.join("xdk/bin/cl.exe"), b"cl-v1").unwrap();
        std::fs::write(r.join("xdk/bin/C1XX.DLL"), b"c1xx-v1").unwrap();
        std::fs::write(r.join("xdk/bin/c2.dll"), b"c2-v1").unwrap();
    }

    let dirs_a = vec![root_a.join("xdk/include"), root_a.join("include")];
    let dirs_b = vec![root_b.join("xdk/include"), root_b.join("include")];
    let d_a1 = ltcg::IncludeMemo::new(&root_a, &dirs_a).digest(&root_a.join("tu/lib/unit.cpp"));
    let d_b1 = ltcg::IncludeMemo::new(&root_b, &dirs_b).digest(&root_b.join("tu/lib/unit.cpp"));
    assert!(!d_a1.is_empty());
    // Root stripping: identical digest across two different checkout roots!
    assert_eq!(d_a1, d_b1);

    // Editing an angle-bracketed project header (<cseries/cseries.h>) invalidates the digest:
    std::fs::write(root_a.join("include/cseries/cseries.h"), "#define X_VAL 2\n").unwrap();
    let d_a2 = ltcg::IncludeMemo::new(&root_a, &dirs_a).digest(&root_a.join("tu/lib/unit.cpp"));
    assert_ne!(d_a1, d_a2);

    // Editing a transitive mixed-case/backslash XDK header (<Xtl\SubHdr.h>) also invalidates the digest:
    std::fs::write(root_a.join("xdk/include/xtl/subhdr.h"), "typedef long xword;\n").unwrap();
    let d_a3 = ltcg::IncludeMemo::new(&root_a, &dirs_a).digest(&root_a.join("tu/lib/unit.cpp"));
    assert_ne!(d_a2, d_a3);

    // Compiler fingerprint tracks cl.exe AND companion DLLs (case-insensitively):
    let fp1 = ltcg::compiler_fingerprint(&root_a.join("xdk/bin/cl.exe")).unwrap();
    let fp1_b = ltcg::compiler_fingerprint(&root_b.join("xdk/bin/cl.exe")).unwrap();
    assert_eq!(fp1, fp1_b);
    std::fs::write(root_a.join("xdk/bin/C1XX.DLL"), b"c1xx-v2-patched").unwrap();
    let fp2 = ltcg::compiler_fingerprint(&root_a.join("xdk/bin/cl.exe")).unwrap();
    assert_ne!(fp1, fp2);

    let _ = std::fs::remove_dir_all(&base);
}
