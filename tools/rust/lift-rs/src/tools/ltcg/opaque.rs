//! `// @ltcg-opaque-regs NAME ...`: a callee as retail's code generator saw normalize2d (0x820ae678) from 0x51a9d8:
//! it knew the callee's side effects (what memory it reads and writes, that it keeps no pointer it is passed) but
//! called it with the standard register convention, assuming every volatile register killed.
//!
//! `// @ltcg-opaque` (the callee compiled as native code, no /GL) hides both: LTCG must then assume it reads and
//! writes everything a pointer it was passed reaches, and keeps the caller's locals whose address it takes in memory
//! around the call. 0x51a9d8 calling normalize2d, native: the target's copy of a vector into a local is stored word
//! by word and the code after it shifts (167 bytes, "constants off a shared base not found at retail's addresses",
//! though the pool is right); /GL with its register use known, the target keeps 0.0f in f10 instead of f31 (21
//! bytes); /GL with a call out that kills the volatile registers (the stand-in 0x51a9d8 was matched with), exact.
//! The four recorded `@ltcg-opaque` components (0x4a10f0, 0x4cb6d8, 0x4cc770, 0x4d07b0) need the native form.
//!
//! `clobbered` gives the callee source that last shape: each named definition's body starts with a call to
//! `bfb_opaque_clobber`, a native function declared `__declspec(noalias)` (it touches no memory the caller can
//! see), so LTCG keeps knowing the body's effects but no longer its registers.

use std::collections::HashSet;

pub const CLOBBER_FILE: &str = "bfb_opaque.c";

/// The native function every opaque callee calls first (its body: a return).
pub const CLOBBER_SOURCE: &str = "// @flags /TC /O2\n/* called by the @ltcg-opaque callees (ltcg opaque.rs) */\nvoid bfb_opaque_clobber(void)\n{\n}\n";

const DECLARATION: &str =
    "#ifdef __cplusplus\nextern \"C\"\n#endif\n__declspec(noalias) void bfb_opaque_clobber(void); /* ltcg opaque.rs */\n";

/// Index just past the brace closing the block that opens at ``open`` (a `{`), skipping comments, strings and
/// character literals; None when it is not closed.
fn block_end(text: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0i64;
    let mut i = open;
    while i < text.len() {
        match text[i] {
            b'/' if text.get(i + 1) == Some(&b'/') => {
                while i < text.len() && text[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if text.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < text.len() && !(text[i] == b'*' && text[i + 1] == b'/') {
                    i += 1;
                }
                i += 2;
                continue;
            }
            q @ (b'"' | b'\'') => {
                i += 1;
                while i < text.len() && text[i] != q {
                    if text[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// ``text`` with each definition of a name in ``wanted`` wrapped as `{ bfb_opaque_clobber(); { body } }` and the
/// clobber declared after the leading comment lines; None when it defines none of them.
pub fn clobbered(text: &str, wanted: &HashSet<String>) -> Option<String> {
    let mut bodies: Vec<(usize, usize)> = Vec::new();
    for name in wanted {
        let re = regex::Regex::new(&format!(r"\b{}\s*\([^;{{}}]*\)\s*(?:const\s*)?\{{", regex::escape(name))).ok()?;
        for m in re.find_iter(text) {
            let open = m.end() - 1;
            if let Some(end) = block_end(text.as_bytes(), open) {
                if !bodies.iter().any(|(a, b)| *a <= open && open < *b) {
                    bodies.push((open, end));
                }
            }
        }
    }
    if bodies.is_empty() {
        return None;
    }
    bodies.sort();
    let mut out = String::with_capacity(text.len() + 256);
    let mut at = 0;
    for (open, end) in &bodies {
        out.push_str(&text[at..open + 1]);
        out.push_str(" bfb_opaque_clobber(); {");
        out.push_str(&text[open + 1..*end]);
        out.push_str(" }");
        at = *end;
    }
    out.push_str(&text[at..]);
    // after the leading `//` lines (`// @compiler` must stay on line 1, `// @flags` among them)
    let mut head = 0;
    for line in out.split_inclusive('\n') {
        if !line.trim_start().starts_with("//") {
            break;
        }
        head += line.len();
    }
    out.insert_str(head, DECLARATION);
    Some(out)
}


/// `// @ltcg-burn-regs NAME ...`: like `@ltcg-opaque-regs`, but the call out is a /GL function (LTCG knows it
/// writes no memory) that uses every volatile register. The caller keeps what it knows of memory across the callee
/// (global loads hoisted over it, values cached) but none of its volatile registers: retail's 0x40a970 calling
/// c_simulation_world::is_authority (0x39f260, built by another compiler) hoists the world pointer out of the loop
/// yet keeps the output pointer in r31. With `@ltcg-opaque-regs` (a native call) the world pointer is reloaded.
pub const BURN_FILE: &str = "bfb_burn.c";

/// The function every burn-regs callee calls first: a volatile read and arithmetic over r0, r3-r12 and f0-f13.
pub const BURN_SOURCE: &str = "// @flags /TC /O2\n\
/* called first by the @ltcg-burn-regs callees (ltcg opaque.rs): /GL, no memory written, every volatile register used */\n\
volatile long bfb_burn_seed;\n\
long bfb_burn_regs(void)\n\
{\n\
    long a = bfb_burn_seed;\n\
    long b = a * 3, c = a * 5, d = a * 7, e = a * 11, f = a * 13, g = a * 17, h = a * 19, i = a * 23, j = a * 29, k = a * 31, l = a * 37;\n\
    double x0 = (double)a, x1 = x0 * 3.0, x2 = x0 * 5.0, x3 = x0 * 7.0, x4 = x0 * 11.0, x5 = x0 * 13.0, x6 = x0 * 17.0,\n\
        x7 = x0 * 19.0, x8 = x0 * 23.0, x9 = x0 * 29.0, x10 = x0 * 31.0, x11 = x0 * 37.0, x12 = x0 * 41.0, x13 = x0 * 43.0;\n\
    double y = ((x1 - x2) * (x3 - x4) + (x5 - x6) * (x7 - x8)) * ((x9 - x10) * (x11 - x12) + x13 * x0);\n\
    return ((b ^ c) + (d ^ e)) * ((f ^ g) + (h ^ i)) + (j ^ k) * (b + l) + (long)y;\n\
}\n";

const BURN_DECLARATION: &str =
    "#ifdef __cplusplus\nextern \"C\"\n#endif\nlong bfb_burn_regs(void); /* ltcg opaque.rs */\n";

/// The source with each definition of a `wanted` name starting with a call to `bfb_burn_regs` (None: no definition).
pub fn burned(text: &str, wanted: &HashSet<String>) -> Option<String> {
    let out = clobbered(text, wanted)?;
    Some(out.replacen(DECLARATION, BURN_DECLARATION, 1).replace(" bfb_opaque_clobber(); {", " bfb_burn_regs(); {"))
}

/// `// @ltcg-clobber-mem NAME ...`: the callee's body starts with a store through a pointer LTCG cannot know (an
/// exported global), so its callers lose what they know of memory across the call but keep its register use (the
/// body stays /GL and calls nothing). Retail's 0x318f30 reloads the placement flags it just stored after calling
/// object_try_and_get_and_verify_type (0xac748, a leaf that writes nothing) yet keeps r5/r6 across the call.
pub const CLOBBER_MEM_FILE: &str = "bfb_clobber_mem.c";

pub const CLOBBER_MEM_SOURCE: &str = "// @flags /TC /O2\n\
/* the pointer the @ltcg-clobber-mem callees store through (ltcg opaque.rs): exported, so LTCG knows nothing of it */\n\
__declspec(dllexport) long *bfb_clobber_target = 0;\n";

const CLOBBER_MEM_DECLARATION: &str =
    "#ifdef __cplusplus\nextern \"C\"\n#else\nextern\n#endif\nlong *bfb_clobber_target; /* ltcg opaque.rs */\n";

/// The source with each definition of a `wanted` name starting with a store through `bfb_clobber_target`.
pub fn memory_clobbered(text: &str, wanted: &HashSet<String>) -> Option<String> {
    let out = clobbered(text, wanted)?;
    Some(out.replacen(DECLARATION, CLOBBER_MEM_DECLARATION, 1).replace(" bfb_opaque_clobber(); {", " *bfb_clobber_target = 0; {"))
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wraps_named_bodies() {
        let text = "// @flags /TC /O2\n#include <x.h>\nint FUN_1(int *p)\n{\n    int a = 0; /* } */\n    if (p) { a = '}'; }\n    return a;\n}\nint other(void) { return 1; }\n";
        let wanted: HashSet<String> = ["FUN_1".to_string()].into_iter().collect();
        let out = clobbered(text, &wanted).unwrap();
        assert!(out.starts_with("// @flags /TC /O2\n#ifdef __cplusplus\n"));
        assert!(out.contains("int FUN_1(int *p)\n{ bfb_opaque_clobber(); {\n"));
        assert!(out.contains("    return a;\n} }\nint other(void) { return 1; }\n"));
        assert!(clobbered("int g(void) { return 0; }", &wanted).is_none());
    }
}
