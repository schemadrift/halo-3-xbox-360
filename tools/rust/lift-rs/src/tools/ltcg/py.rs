//! What tools/ltcg.py gets from Python itself, reproduced: exceptions (their type and `str()`), json.dumps with
//! its default formatting, hashlib.sha256, slices and struct.unpack_from with Python's index rules, int(x, 16),
//! Path.read_text's universal newlines, Path.resolve, str.splitlines and round(x, n).

use serde_json::Value;
use std::fmt;
use std::fmt::Write as _;
use std::path::{Component, Path, PathBuf};

/// A Python exception: its type name and its `str()`.
#[derive(Clone, Debug, PartialEq)]
pub struct PyErr {
    pub kind: String,
    pub msg: String,
}

impl PyErr {
    pub fn new(kind: &str, msg: impl Into<String>) -> PyErr {
        PyErr { kind: kind.to_string(), msg: msg.into() }
    }

    /// KeyError(key): its str() is the key's repr.
    pub fn key(key: &str) -> PyErr {
        PyErr::new("KeyError", repr(key))
    }

    pub fn key_int(key: i64) -> PyErr {
        PyErr::new("KeyError", key.to_string())
    }

    /// The last line of the traceback Python prints for it.
    pub fn traceback_line(&self) -> String {
        if self.msg.is_empty() {
            self.kind.clone()
        } else {
            format!("{}: {}", self.kind, self.msg)
        }
    }
}

impl fmt::Display for PyErr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.msg)
    }
}

impl std::error::Error for PyErr {}

pub type R<T> = Result<T, PyErr>;

/// repr(str).
pub fn repr(s: &str) -> String {
    let mut out = String::new();
    crate::val::str_repr(s, &mut out);
    out
}

/// The OSError Python raises for a failed file operation on ``path``.
pub fn os_error(e: &std::io::Error, path: &Path) -> PyErr {
    let (kind, errno, text) = match e.raw_os_error() {
        Some(2) => ("FileNotFoundError", 2, "No such file or directory"),
        Some(13) => ("PermissionError", 13, "Permission denied"),
        Some(21) => ("IsADirectoryError", 21, "Is a directory"),
        Some(20) => ("NotADirectoryError", 20, "Not a directory"),
        Some(17) => ("FileExistsError", 17, "File exists"),
        Some(n) => {
            return PyErr::new("OSError", format!("[Errno {}] {}: {}", n, strip_os(&e.to_string()), repr(&path.to_string_lossy())))
        }
        None => return PyErr::new("OSError", e.to_string()),
    };
    PyErr::new(kind, format!("[Errno {}] {}: {}", errno, text, repr(&path.to_string_lossy())))
}

fn strip_os(s: &str) -> String {
    match s.find(" (os error") {
        Some(i) => s[..i].to_string(),
        None => s.to_string(),
    }
}

pub fn read_bytes(path: &Path) -> R<Vec<u8>> {
    std::fs::read(path).map_err(|e| os_error(&e, path))
}

/// Path.read_text(): UTF-8, universal newlines (\r\n and \r read as \n).
pub fn read_text(path: &Path) -> R<String> {
    let data = read_bytes(path)?;
    let text = match String::from_utf8(data) {
        Ok(t) => t,
        Err(e) => {
            let bytes = e.as_bytes();
            let at = e.utf8_error().valid_up_to();
            return Err(PyErr::new(
                "UnicodeDecodeError",
                format!("'utf-8' codec can't decode byte 0x{:02x} in position {}: invalid start byte", bytes[at], at),
            ));
        }
    };
    Ok(newlines(text))
}

/// Path.read_text(errors="replace").
pub fn read_text_replace(path: &Path) -> R<String> {
    let data = read_bytes(path)?;
    Ok(newlines(String::from_utf8_lossy(&data).into_owned()))
}

fn newlines(text: String) -> String {
    if !text.contains('\r') {
        return text;
    }
    text.replace("\r\n", "\n").replace('\r', "\n")
}

pub fn write_bytes(path: &Path, data: &[u8]) -> R<()> {
    std::fs::write(path, data).map_err(|e| os_error(&e, path))
}

pub fn mkdir_p(path: &Path) -> R<()> {
    std::fs::create_dir_all(path).map_err(|e| os_error(&e, path))
}

/// shutil.copyfile.
pub fn copyfile(from: &Path, to: &Path) -> R<()> {
    let data = read_bytes(from)?;
    write_bytes(to, &data)
}

/// Path.resolve() (strict=False): symlinks followed as far as the path exists, the rest appended.
pub fn resolve(path: &Path) -> PathBuf {
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().unwrap_or_default().join(path)
    };
    // Lexically drop "." first; ".." is resolved against what exists (as os.path.realpath does).
    let mut done = PathBuf::from("/");
    let parts: Vec<Component> = absolute.components().collect();
    let mut i = 0;
    while i < parts.len() {
        match parts[i] {
            Component::RootDir | Component::Prefix(_) | Component::CurDir => {}
            Component::ParentDir => {
                done.pop();
            }
            Component::Normal(name) => {
                let next = done.join(name);
                match std::fs::symlink_metadata(&next) {
                    Ok(m) if m.file_type().is_symlink() => match std::fs::canonicalize(&next) {
                        Ok(real) => done = real,
                        Err(_) => {
                            // A dangling link: realpath keeps resolving its text.
                            match std::fs::read_link(&next) {
                                Ok(target) => {
                                    let joined = if target.is_absolute() { target } else { done.join(target) };
                                    let rest: PathBuf = parts[i + 1..].iter().collect();
                                    return resolve(&joined.join(rest));
                                }
                                Err(_) => done = next,
                            }
                        }
                    },
                    Ok(_) => done = next,
                    Err(_) => {
                        // Missing: the rest is appended lexically (with ".." still folded).
                        let mut out = next;
                        for p in &parts[i + 1..] {
                            match p {
                                Component::ParentDir => {
                                    out.pop();
                                }
                                Component::Normal(n) => out.push(n),
                                _ => {}
                            }
                        }
                        return out;
                    }
                }
            }
        }
        i += 1;
    }
    done
}

/// Path.relative_to (ValueError as Python 3.14 words it).
pub fn relative_to(path: &Path, root: &Path) -> R<String> {
    match path.strip_prefix(root) {
        Ok(rest) => Ok(rest.to_string_lossy().into_owned()),
        Err(_) => Err(PyErr::new(
            "ValueError",
            format!("{} is not in the subpath of {}", repr(&path.to_string_lossy()), repr(&root.to_string_lossy())),
        )),
    }
}

/// data[start:stop] with Python's rules for negative and out-of-range indexes.
pub fn slice(data: &[u8], start: i64, stop: i64) -> &[u8] {
    let n = data.len() as i64;
    let fix = |i: i64| -> i64 {
        if i < 0 {
            (i + n).max(0)
        } else {
            i.min(n)
        }
    };
    let (a, b) = (fix(start), fix(stop));
    if a >= b {
        &data[0..0]
    } else {
        &data[a as usize..b as usize]
    }
}

/// struct.unpack_from(">I", data, offset)[0].
pub fn word(data: &[u8], offset: i64) -> R<u32> {
    let n = data.len() as i64;
    let mut o = offset;
    if o < 0 {
        if o + n < 0 {
            return Err(PyErr::new("struct.error", format!("offset {} out of range for {}-byte buffer", o, n)));
        }
        if o + n < 4 {
            return Err(PyErr::new("struct.error", format!("not enough data to unpack 4 bytes at offset {}", o)));
        }
        o += n;
    }
    if n - o < 4 {
        return Err(PyErr::new(
            "struct.error",
            format!(
                "unpack_from requires a buffer of at least {} bytes for unpacking 4 bytes at offset {} (actual buffer size is {})",
                4 + o,
                o,
                n
            ),
        ));
    }
    let o = o as usize;
    Ok(u32::from_be_bytes([data[o], data[o + 1], data[o + 2], data[o + 3]]))
}

/// Aligned big-endian word at a known-good offset.
pub fn w(data: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes([data[offset], data[offset + 1], data[offset + 2], data[offset + 3]])
}

pub fn put(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_be_bytes());
}

/// int(text, 16).
pub fn int16(text: &str) -> R<i64> {
    let bad = || PyErr::new("ValueError", format!("invalid literal for int() with base 16: {}", repr(text)));
    let t = text.trim_matches(|c: char| c.is_whitespace());
    let (neg, t) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    let mut t = t;
    let mut prefixed = false;
    if t.len() >= 2 && (t.starts_with("0x") || t.starts_with("0X")) {
        t = &t[2..];
        prefixed = true;
    }
    if t.is_empty() {
        return Err(bad());
    }
    let mut value: i128 = 0;
    let mut last_underscore = !prefixed; // a leading underscore only after a prefix
    let mut any = false;
    for c in t.chars() {
        if c == '_' {
            if last_underscore {
                return Err(bad());
            }
            last_underscore = true;
            continue;
        }
        let d = c.to_digit(16).ok_or_else(bad)?;
        value = value.saturating_mul(16).saturating_add(d as i128);
        last_underscore = false;
        any = true;
    }
    if last_underscore || !any {
        return Err(bad());
    }
    let v = if neg { -value } else { value };
    Ok(v.clamp(i64::MIN as i128, i64::MAX as i128) as i64)
}

/// hex(n).
pub fn hex(n: i64) -> String {
    if n < 0 {
        format!("-{:#x}", -(n as i128))
    } else {
        format!("{:#x}", n)
    }
}

/// str.splitlines().
pub fn splitlines(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut it = s.char_indices().peekable();
    while let Some((i, c)) = it.next() {
        let brk = matches!(c, '\n' | '\r' | '\x0b' | '\x0c' | '\x1c' | '\x1d' | '\x1e' | '\u{85}' | '\u{2028}' | '\u{2029}');
        if brk {
            out.push(&s[start..i]);
            let mut end = i + c.len_utf8();
            if c == '\r' {
                if let Some(&(j, '\n')) = it.peek() {
                    it.next();
                    end = j + 1;
                }
            }
            start = end;
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

/// s[-n:] by characters.
pub fn tail_chars(s: &str, n: usize) -> &str {
    let count = s.chars().count();
    if count <= n {
        return s;
    }
    let skip = count - n;
    let at = s.char_indices().nth(skip).map(|(i, _)| i).unwrap_or(s.len());
    &s[at..]
}

/// s[:n] by characters.
pub fn head_chars(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[..i],
        None => s,
    }
}

/// round(x, digits) for a finite float: the correctly rounded decimal (ties to even), read back.
pub fn round(x: f64, digits: usize) -> f64 {
    // Rust's fixed-precision formatting is exact and rounds ties to even, as CPython's dtoa does.
    format!("{:.*}", digits, x).parse().unwrap()
}

/// json.dumps(value, indent=..., sort_keys=...) with Python's defaults (ensure_ascii, ", " and ": ").
pub fn dumps(value: &Value, indent: Option<usize>, sort_keys: bool) -> String {
    let mut out = String::new();
    dump(value, indent, sort_keys, 0, &mut out);
    out
}

fn dump(value: &Value, indent: Option<usize>, sort_keys: bool, level: usize, out: &mut String) {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                let _ = write!(out, "{}", i);
            } else if let Some(u) = n.as_u64() {
                let _ = write!(out, "{}", u);
            } else {
                let f = n.as_f64().unwrap();
                if f.is_nan() {
                    out.push_str("NaN");
                } else if f.is_infinite() {
                    out.push_str(if f > 0.0 { "Infinity" } else { "-Infinity" });
                } else {
                    out.push_str(&crate::val::float_repr(f));
                }
            }
        }
        Value::String(s) => string(s, out),
        Value::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (k, item) in items.iter().enumerate() {
                if k > 0 {
                    out.push(',');
                    if indent.is_none() {
                        out.push(' ');
                    }
                }
                newline(indent, level + 1, out);
                dump(item, indent, sort_keys, level + 1, out);
            }
            newline(indent, level, out);
            out.push(']');
        }
        Value::Object(map) => {
            if map.is_empty() {
                out.push_str("{}");
                return;
            }
            let mut entries: Vec<(&String, &Value)> = map.iter().collect();
            if sort_keys {
                entries.sort_by(|a, b| a.0.cmp(b.0));
            }
            out.push('{');
            for (k, (key, item)) in entries.into_iter().enumerate() {
                if k > 0 {
                    out.push(',');
                    if indent.is_none() {
                        out.push(' ');
                    }
                }
                newline(indent, level + 1, out);
                string(key, out);
                out.push_str(": ");
                dump(item, indent, sort_keys, level + 1, out);
            }
            newline(indent, level, out);
            out.push('}');
        }
    }
}

fn newline(indent: Option<usize>, level: usize, out: &mut String) {
    if let Some(n) = indent {
        out.push('\n');
        for _ in 0..n * level {
            out.push(' ');
        }
    }
}

fn string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{:04x}", unit);
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// repr() of a value as Python prints it (dicts, lists, strings, ints, floats, None, bools).
pub fn py_repr(value: &Value) -> String {
    match value {
        Value::Null => "None".into(),
        Value::Bool(b) => (if *b { "True" } else { "False" }).into(),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                i.to_string()
            } else {
                crate::val::float_repr(n.as_f64().unwrap_or(0.0))
            }
        }
        Value::String(s) => repr(s),
        Value::Array(items) => format!("[{}]", items.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        Value::Object(map) => format!(
            "{{{}}}",
            map.iter().map(|(k, v)| format!("{}: {}", repr(k), py_repr(v))).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// hashlib.sha256(data).hexdigest().
pub fn sha256_hex(data: &[u8]) -> String {
    let digest = sha256(data);
    let mut s = String::with_capacity(64);
    for b in digest {
        let _ = write!(s, "{:02x}", b);
    }
    s
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
        0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
        0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
        0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] =
        [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut message = data.to_vec();
    let bits = (data.len() as u64).wrapping_mul(8);
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&bits.to_be_bytes());
    let mut schedule = [0u32; 64];
    for chunk in message.chunks(64) {
        for i in 0..16 {
            schedule[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = schedule[i - 15].rotate_right(7) ^ schedule[i - 15].rotate_right(18) ^ (schedule[i - 15] >> 3);
            let s1 = schedule[i - 2].rotate_right(17) ^ schedule[i - 2].rotate_right(19) ^ (schedule[i - 2] >> 10);
            schedule[i] = schedule[i - 16].wrapping_add(s0).wrapping_add(schedule[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(schedule[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v[7] = v[6];
            v[6] = v[5];
            v[5] = v[4];
            v[4] = v[3].wrapping_add(t1);
            v[3] = v[2];
            v[2] = v[1];
            v[1] = v[0];
            v[0] = t1.wrapping_add(t2);
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

/// Python's sext: the low ``bits`` of ``value`` as a signed number.
pub fn sext(value: i64, bits: u32) -> i64 {
    let v = value & ((1i64 << bits) - 1);
    if v >> (bits - 1) != 0 {
        v - (1i64 << bits)
    } else {
        v
    }
}

/// tempfile.mkdtemp(prefix=..., dir=...): a new folder named prefix + 8 random characters.
pub fn mkdtemp(prefix: &str, dir: &Path) -> R<PathBuf> {
    use std::collections::hash_map::RandomState;
    use std::hash::{BuildHasher, Hasher};
    const CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    for attempt in 0..100u64 {
        let mut hasher = RandomState::new().build_hasher();
        hasher.write_u64(attempt);
        hasher.write_u32(std::process::id());
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        hasher.write_u128(nanos);
        let mut x = hasher.finish();
        let mut name = String::from(prefix);
        for _ in 0..8 {
            name.push(CHARS[(x % CHARS.len() as u64) as usize] as char);
            x /= CHARS.len() as u64;
        }
        let path = dir.join(name);
        match std::fs::create_dir(&path) {
            Ok(()) => {
                use std::os::unix::fs::PermissionsExt;
                let _ = std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o700));
                return Ok(path);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(os_error(&e, &path)),
        }
    }
    Err(PyErr::new("FileExistsError", "No usable temporary directory name found"))
}
