//! Project root resolution: `$BFB_ROOT`, or the nearest ancestor of cwd/exe containing `bfb.json`.

use std::path::PathBuf;
use std::sync::LazyLock;

static ROOT: LazyLock<String> = LazyLock::new(|| {
    let r = super::quality::find_root();
    std::fs::canonicalize(&r).unwrap_or(r).to_string_lossy().into_owned()
});

/// This checkout's root.
pub fn root() -> &'static str {
    &ROOT
}

/// The checkout's root (where `local/` lives).
pub fn main_root() -> &'static str {
    &ROOT
}

/// `main_root()/<relative>`.
pub fn main_path(relative: &str) -> PathBuf {
    PathBuf::from(main_root()).join(relative)
}
