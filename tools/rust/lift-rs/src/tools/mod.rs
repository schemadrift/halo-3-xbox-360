//! The tools' library code: `shell` (the project, toolchain, COFF and patched linker), `ltcg` (compiling
//! units and the object cache), `quality` (project root and tables) and `paths`. Each program is
//! src/bin/<tool>.rs.

pub mod ltcg;
pub mod paths;
pub mod quality;
pub mod shell;
