//! tools/ltcg.py in Rust: `ltcg <rva> <source> [callee ...] [--diff] [--record] [--keep]`, `ltcg batch ...`,
//! `ltcg propagated ...`, `ltcg scores ...` (see lift_rs::tools::ltcg).

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(lift_rs::tools::ltcg::cli::main(&args));
}
