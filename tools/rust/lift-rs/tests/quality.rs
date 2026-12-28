//! lift_rs::tools::quality: the float arithmetic and formats the old quality.py relied on (cases it recorded once
//! in local/rs-quality).

use lift_rs::tools::quality::{commas, fmean, fsum, hex, median, py_int16, py_round, py_sum};
use lift_rs::val::float_repr;

const SCRATCH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../local/rs-quality");

fn f(v: &serde_json::Value) -> f64 {
    f64::from_bits(v.as_u64().unwrap())
}

#[test]
fn helpers() {
    assert_eq!(commas(0), "0");
    assert_eq!(commas(999), "999");
    assert_eq!(commas(1000), "1,000");
    assert_eq!(commas(16684), "16,684");
    assert_eq!(commas(-1234567), "-1,234,567");
    assert_eq!(hex(0x5957a4), "0x5957a4");
    assert_eq!(py_int16("0x609d88").unwrap(), 0x609d88);
    assert_eq!(py_int16(" 0X_1f ").unwrap(), 0x1f);
    assert_eq!(py_int16("ff").unwrap(), 255);
    assert!(py_int16("").is_err() && py_int16("0x").is_err() && py_int16("_1").is_err() && py_int16("1__2").is_err());
    assert_eq!(fsum([0.1; 10]), 1.0);
    assert_eq!(fsum([1e100, 1.0, -1e100, 1e-100, 1e50, -1.0, -1e50]), 1e-100);
    assert!(fmean(&[]).is_err());
    assert_eq!(median(&[3.0, 1.0, 2.0, 4.0]).unwrap(), 2.5);
    assert_eq!(float_repr(py_round(0.123455, 5)), "0.12345");
}

#[test]
fn floats_match_python() {
    let Ok(text) = std::fs::read_to_string(format!("{SCRATCH}/floats.json")) else {
        eprintln!("no floats.json (run capture/quality_floats.py): skipped");
        return;
    };
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    for case in v["sums"].as_array().unwrap() {
        let xs: Vec<f64> = case["xs"].as_array().unwrap().iter().map(f).collect();
        assert_eq!(fsum(xs.iter().copied()).to_bits(), f(&case["fsum"]).to_bits(), "fsum {xs:?}");
        assert_eq!(fmean(&xs).unwrap().to_bits(), f(&case["fmean"]).to_bits(), "fmean {xs:?}");
        assert_eq!(median(&xs).unwrap().to_bits(), f(&case["median"]).to_bits(), "median {xs:?}");
        assert_eq!(py_sum(xs.iter().copied()).to_bits(), f(&case["sum"]).to_bits(), "sum {xs:?}");
    }
    for row in v["formats"].as_array().unwrap() {
        let x = f(&row[0]);
        let got = [format!("{x:.4}"), format!("{x:.2}"), format!("{x:>8.1}"), format!("{x:+.1}"), float_repr(py_round(x, 5))];
        for (i, g) in got.iter().enumerate() {
            assert_eq!(g, row[i + 1].as_str().unwrap(), "format {i} of {x:?}");
        }
    }
}
