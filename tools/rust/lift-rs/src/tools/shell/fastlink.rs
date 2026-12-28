//! Port of the removed tools/fastlink.py: the XDK linker with three patches that make it about 29 times faster under Wine, its
//! output unchanged. The patched link.exe and mspdb80.dll live in `out` (default ROOT/local/xdk-fastlink) beside
//! symlinks to every other file of the XDK's bin/win32 (the linker loads its DLLs from its own folder).
//!
//! Why (from fastlink.py, 2026-10-01): under Wine, a shell link (11,000 objects) spent nearly all of its 232 s comparing
//! names case-insensitively, one Windows API call a character, not linking:
//! 1. link.exe calls setlocale(LC_CTYPE, ".ACP"): msvcr80's _wcsicmp then lowercases each character with LCMapStringW
//!    (Wine's is slow). The patch makes it setlocale(LC_CTYPE, "C") (the string at file offset 0xFC58).
//! 2. link.exe's name search at 0x420299 (a linked list, equality only) compares with lstrcmpiW, a full Unicode collation
//!    under Wine (most of pass 1). The call at 0x4202B8 goes to a stdcall wrapper of FAST in a code cave at 0x47A2F0.
//! 3. mspdb80.dll's module lookup at 0x10310d62 scans every module per lookup (11,000^2 / 2 compares a link) with
//!    msvcr80's _wcsicmp (equality only; most of pass 2). Its two calls (0x10310D80, 0x10310D9B) go to FAST at
//!    0x1033C670, and their base relocations are neutralised.
//! FAST answers as _wcsicmp does in the "C" locale (ASCII A-Z folded); the names a link compares are ASCII. A shell link:
//! 232 s -> 8 s, the image and map byte-identical. Each patch first checks the bytes it replaces, so another XDK build is
//! never patched: linker() then returns None and callers use the stock linker. The judge hashes the patched files
//! (fastlink-link.exe, fastlink-mspdb80.dll in judge.json) and the stock link.exe; rebuild with the `fastlink` binary.
//!
//! FAST, cdecl int FAST(const wchar_t *a, const wchar_t *b), position independent:
//!     push esi; push edi; mov esi,[esp+12]; mov edi,[esp+16]
//! 1:  movzx eax,word [esi]; movzx ecx,word [edi]; add esi,2; add edi,2; cmp eax,ecx; jne 2f
//!     test eax,eax; jne 1b; pop edi; pop esi; ret
//! 2:  lea edx,[eax-0x41]; cmp edx,0x19; ja 3f; add eax,0x20
//! 3:  lea edx,[ecx-0x41]; cmp edx,0x19; ja 4f; add ecx,0x20
//! 4:  sub eax,ecx; je 1b; pop edi; pop esi; ret
//!
//!     build(xdk, out) -> Result<PathBuf, String>   write `out`; its link.exe's path (Err: a patch that does not fit,
//!                                                   or an I/O error: the Python's AssertionError/OSError)
//!     linker(xdk, out) -> Option<PathBuf>          the fast linker (built on first use), or None for the stock one
//!                                                   (SHELL_STOCK_LINK=1, or patches that do not fit; printed)

use std::fs;
use std::path::{Path, PathBuf};

pub const FAST: &str = "56578b74240c8b7c24100fb7060fb70f83c60283c70239c8750785c075ec5f5ec38d50bf83fa19770383c020\
                        8d51bf83fa19770383c12029c874cf5f5ec3";

fn fast() -> Vec<u8> {
    (0..FAST.len() / 2).map(|i| u8::from_str_radix(&FAST[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn u16le(d: &[u8], o: usize) -> u32 {
    u16::from_le_bytes([d[o], d[o + 1]]) as u32
}
fn u32le(d: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]])
}
fn put32(d: &mut [u8], o: usize, v: u32) {
    d[o..o + 4].copy_from_slice(&v.to_le_bytes());
}

macro_rules! check {
    ($cond:expr) => {
        if !$cond {
            return Err(format!("AssertionError: {}", stringify!($cond)));
        }
    };
}

fn text_header(d: &[u8]) -> Result<(usize, usize), String> {
    let e = u32le(d, 0x3C) as usize;
    let header = e + 24 + u16le(d, e + 20) as usize;
    check!(d.get(header..header + 5) == Some(&b".text"[..]));
    Ok((e + 24, header))
}

fn call_to(target: i64, site: i64) -> Vec<u8> {
    let mut v = vec![0xE8];
    v.extend_from_slice(&((target - (site + 5)) as i32).to_le_bytes());
    v
}

pub fn patch_link(d: &mut [u8]) -> Result<(), String> {
    let base = 0x400000i64;
    let (_, text) = text_header(d)?;
    check!((u32le(d, text + 12), u32le(d, text + 16), u32le(d, text + 20)) == (0x1000, 0x7A000, 0x1000));
    check!(&d[0xFC58..0xFC5D] == b".ACP\0");
    d[0xFC58..0xFC5D].copy_from_slice(b"C\0\0\0\0");
    let (site, cave) = (0x4202B8i64, 0x47A2F0i64);
    let fast_at = cave + 0x20;
    let code = fast();
    let s = (site - base) as usize;
    check!(d[s..s + 6] == unhex("ff151c114000")[..]);
    let (c, f) = ((cave - base) as usize, (fast_at - base) as usize);
    check!(d.get(c..f + code.len()).is_some_and(|r| r.iter().all(|&b| b == 0)));
    let mut wrapper = unhex("ff742408ff742408");
    wrapper.extend(call_to(fast_at, cave + 8));
    wrapper.extend(unhex("83c408c20800"));
    d[c..c + wrapper.len()].copy_from_slice(&wrapper);
    d[f..f + code.len()].copy_from_slice(&code);
    let mut call = call_to(cave, site);
    call.push(0x90);
    d[s..s + 6].copy_from_slice(&call);
    put32(d, text + 8, (fast_at + code.len() as i64 - base - 0x1000) as u32);
    Ok(())
}

pub fn patch_mspdb(d: &mut [u8]) -> Result<(), String> {
    let base = 0x10300000i64;
    let (opt, text) = text_header(d)?;
    check!((u32le(d, text + 8), u32le(d, text + 12), u32le(d, text + 16), u32le(d, text + 20))
        == (0x3B66D, 0x1000, 0x3C000, 0x1000));
    let fast_at = base + 0x3C670;
    let code = fast();
    let f = (fast_at - base) as usize;
    check!(d.get(f..f + code.len()).is_some_and(|r| r.iter().all(|&b| b == 0)));
    d[f..f + code.len()].copy_from_slice(&code);
    put32(d, text + 8, (fast_at + code.len() as i64 - base - 0x1000) as u32);
    let sites = [0x10310D80i64, 0x10310D9B];
    for site in sites {
        let s = (site - base) as usize;
        check!(d[s..s + 6] == unhex("ff15e0123010")[..]);
        let mut call = call_to(fast_at, site);
        call.push(0x90);
        d[s..s + 6].copy_from_slice(&call);
    }
    let reloc_rva = u32le(d, opt + 96 + 5 * 8) as i64;
    let reloc_size = u32le(d, opt + 96 + 5 * 8 + 4) as usize;
    let e = u32le(d, 0x3C) as usize;
    let count = u16le(d, e + 6) as usize;
    let raw = (0..count)
        .map(|i| {
            let o = text + 40 * i;
            (u32le(d, o + 12) as i64, u32le(d, o + 16) as i64, u32le(d, o + 20) as i64)
        })
        .find(|&(va, rs, _)| va <= reloc_rva && reloc_rva < va + rs)
        .map(|(va, _, ro)| (ro + reloc_rva - va) as usize)
        .ok_or("StopIteration")?;
    let wanted: Vec<i64> = sites.iter().map(|s| s + 2 - base).collect();
    let (mut at, end, mut hits) = (raw, raw + reloc_size, 0);
    while at < end {
        let page = u32le(d, at) as i64;
        let size = u32le(d, at + 4) as usize;
        if size == 0 {
            break;
        }
        let mut k = at + 8;
        while k < at + size {
            let entry = u16le(d, k);
            if entry >> 12 != 0 && wanted.contains(&(page + (entry & 0xFFF) as i64)) {
                d[k..k + 2].copy_from_slice(&((entry & 0xFFF) as u16).to_le_bytes());
                hits += 1;
            }
            k += 2;
        }
        at += size;
    }
    if hits != sites.len() {
        return Err(format!("AssertionError: {hits}"));
    }
    Ok(())
}

fn io<T>(r: std::io::Result<T>) -> Result<T, String> {
    r.map_err(|e| format!("OSError: {e}"))
}

/// fastlink.build(): write `out` (patched link.exe and mspdb80.dll, the rest symlinked); its link.exe's path.
pub fn build(xdk: &Path, out: &Path) -> Result<PathBuf, String> {
    let mut patched: Vec<(&str, Vec<u8>)> = Vec::new();
    for (name, patch) in [("link.exe", patch_link as fn(&mut [u8]) -> Result<(), String>), ("mspdb80.dll", patch_mspdb)] {
        let mut data = io(fs::read(xdk.join(name)))?;
        patch(&mut data)?;
        patched.push((name, data));
    }
    io(fs::create_dir_all(out))?;
    let pid = std::process::id();
    for entry in io(fs::read_dir(xdk))? {
        let source = io(entry)?.path();
        let file_name = source.file_name().unwrap().to_owned();
        let target = out.join(&file_name);
        let partial = out.join(format!("{}.{pid}.tmp", file_name.to_string_lossy()));
        if let Some((_, data)) = patched.iter().find(|(n, _)| *n == file_name) {
            io(fs::write(&partial, data))?;
            io(fs::rename(&partial, &target))?;
        } else {
            let real = io(fs::canonicalize(&source))?;
            let current = fs::symlink_metadata(&target).ok().filter(|m| m.file_type().is_symlink()).and_then(|_| fs::read_link(&target).ok());
            if current.as_deref() != Some(real.as_path()) {
                io(std::os::unix::fs::symlink(&real, &partial))?;
                io(fs::rename(&partial, &target))?;
            }
        }
    }
    io(fs::write(out.join(".built-from"), fingerprint(xdk)?))?;
    Ok(out.join("link.exe"))
}

fn fingerprint(xdk: &Path) -> Result<String, String> {
    use std::os::unix::fs::MetadataExt;
    let mut s = String::new();
    for (i, n) in ["link.exe", "mspdb80.dll"].iter().enumerate() {
        let m = io(fs::metadata(xdk.join(n)))?;
        let ns = m.mtime() as i128 * 1_000_000_000 + m.mtime_nsec() as i128;
        if i > 0 {
            s.push('\n');
        }
        s.push_str(&format!("{n} {} {ns}", m.len()));
    }
    s.push('\n');
    Ok(s)
}

/// fastlink.linker(): the fast linker's path (built on first use), or None for the stock XDK linker.
pub fn linker(xdk: &Path, out: &Path) -> Option<PathBuf> {
    if std::env::var("SHELL_STOCK_LINK").as_deref() == Ok("1") {
        return None;
    }
    let attempt = || -> Result<PathBuf, String> {
        let stamp = out.join(".built-from");
        if stamp.exists() && fs::read_to_string(&stamp).ok() == Some(fingerprint(xdk)?) && out.join("link.exe").exists() {
            return Ok(out.join("link.exe"));
        }
        build(xdk, out)
    };
    match attempt() {
        Ok(p) => Some(p),
        Err(e) => {
            let (kind, message) = e.split_once(": ").unwrap_or((&e, ""));
            eprintln!("fastlink: using the stock linker ({kind}: {message})");
            None
        }
    }
}
