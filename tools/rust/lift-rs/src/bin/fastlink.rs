//! fastlink: tools/fastlink.py's command line. Builds ROOT/local/xdk-fastlink (the patched XDK linker) and prints
//! the linker's path. (FASTLINK_OUT=<folder> writes there instead.)

use lift_rs::tools::shell::{fastlink, Shell};
use std::path::PathBuf;

fn main() {
    const USAGE: &str = "usage: fastlink  (FASTLINK_OUT=<folder> overrides ROOT/local/xdk-fastlink)";
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!("{USAGE}");
        return;
    }
    if let Some(bad) = args.first() {
        eprintln!("fastlink: unexpected argument: {bad}\n{USAGE}");
        std::process::exit(2);
    }
    let sh = Shell::discover();
    let out = std::env::var("FASTLINK_OUT").map(PathBuf::from).unwrap_or_else(|_| sh.fastlink_out.clone());
    match fastlink::build(&sh.xdk, &out) {
        Ok(p) => println!("{}", p.display()),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
