//! The Python lifter's values: expressions (`E`: kind, arguments, type) whose arguments mix ints, strings, other
//! expressions, tuples and lists. `Val` mirrors them; `E` is reference counted so Python's `is` is pointer identity.
//! `repr` prints exactly what Python's repr() prints (the stage traces compare the two lifters by it).

use crate::sym::Sym;
use std::fmt::Write as _;
use std::rc::Rc;

pub type Int = i128;
pub const MASK: Int = 0xFFFF_FFFF;

#[derive(Clone)]
pub enum Val {
    None,
    Bool(bool),
    Int(Int),
    Float(f64),
    Str(Sym),
    E(Rc<E>),
    Tuple(Rc<[Val]>),
    List(Rc<[Val]>),
}

pub struct E {
    pub k: Sym,
    pub a: Box<[Val]>,
    pub t: Option<Sym>,
}

pub type Ex = Rc<E>;

/// Why a function cannot be lifted (Python's Unsupported), or that it must be lifted again knowing more (Retry).
#[derive(Clone, Debug)]
pub enum Fail {
    Unsupported(String),
    /// lift again knowing more: these calls return a float
    Retry(Vec<usize>),
}

pub type R<T> = Result<T, Fail>;

pub fn unsupported<T>(msg: impl Into<String>) -> R<T> {
    Err(Fail::Unsupported(msg.into()))
}

impl Fail {
    /// As the golden outputs hold it: f"{type(e).__name__}: {e}"
    pub fn answer(&self) -> String {
        match self {
            Fail::Unsupported(m) => format!("Unsupported: {m}"),
            Fail::Retry(_) => "Retry: ".to_owned(),
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// constructors and accessors

pub fn e(k: Sym, a: Vec<Val>, t: Option<Sym>) -> Ex {
    Rc::new(E { k, a: a.into_boxed_slice(), t })
}

impl E {
    pub fn is(&self, k: Sym) -> bool {
        self.k == k
    }
    pub fn arg(&self, n: usize) -> &Val {
        &self.a[n]
    }
    /// a[n] as an expression (panics otherwise: a lifter invariant)
    pub fn ex(&self, n: usize) -> &Ex {
        match &self.a[n] {
            Val::E(x) => x,
            other => panic!("E({}).a[{n}] is not an expression: {}", self.k, other.repr()),
        }
    }
    pub fn int(&self, n: usize) -> Int {
        self.a[n].as_int()
    }
    pub fn sym(&self, n: usize) -> Sym {
        self.a[n].as_sym()
    }
    pub fn ty(&self) -> Sym {
        self.t.expect("expression type")
    }
}

impl Val {
    pub fn int(v: Int) -> Val {
        Val::Int(v)
    }
    pub fn s(s: &str) -> Val {
        Val::Str(Sym::new(s))
    }
    pub fn tuple(v: Vec<Val>) -> Val {
        Val::Tuple(v.into())
    }
    pub fn list(v: Vec<Val>) -> Val {
        Val::List(v.into())
    }
    pub fn as_int(&self) -> Int {
        match self {
            Val::Int(v) => *v,
            Val::Bool(b) => *b as Int,
            other => panic!("not an int: {}", other.repr()),
        }
    }
    pub fn as_sym(&self) -> Sym {
        match self {
            Val::Str(s) => *s,
            other => panic!("not a str: {}", other.repr()),
        }
    }
    pub fn as_e(&self) -> Option<&Ex> {
        match self {
            Val::E(x) => Some(x),
            _ => None,
        }
    }
    pub fn items(&self) -> &[Val] {
        match self {
            Val::Tuple(v) | Val::List(v) => v,
            other => panic!("not a sequence: {}", other.repr()),
        }
    }
    pub fn is_none(&self) -> bool {
        matches!(self, Val::None)
    }
}

impl From<Ex> for Val {
    fn from(x: Ex) -> Val {
        Val::E(x)
    }
}
impl From<&Ex> for Val {
    fn from(x: &Ex) -> Val {
        Val::E(x.clone())
    }
}
impl From<Int> for Val {
    fn from(v: Int) -> Val {
        Val::Int(v)
    }
}
impl From<Sym> for Val {
    fn from(s: Sym) -> Val {
        Val::Str(s)
    }
}
impl From<&str> for Val {
    fn from(s: &str) -> Val {
        Val::Str(Sym::new(s))
    }
}
impl From<bool> for Val {
    fn from(b: bool) -> Val {
        Val::Bool(b)
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Python equality (== on values; expressions compare by identity, as E defines no __eq__)

pub fn py_eq(a: &Val, b: &Val) -> bool {
    use Val::*;
    match (a, b) {
        (None, None) => true,
        (E(x), E(y)) => Rc::ptr_eq(x, y),
        (Str(x), Str(y)) => x == y,
        (Tuple(x), Tuple(y)) | (List(x), List(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| py_eq(p, q)),
        (Int(_) | Bool(_) | Float(_), Int(_) | Bool(_) | Float(_)) => num(a) == num(b),
        _ => false,
    }
}

fn num(v: &Val) -> f64 {
    // exact for the lifter's ints (|v| < 2^53 where floats meet them); ints compared with ints below
    match v {
        Val::Int(i) => *i as f64,
        Val::Bool(b) => *b as i32 as f64,
        Val::Float(f) => *f,
        _ => unreachable!(),
    }
}

impl PartialEq for Val {
    fn eq(&self, other: &Val) -> bool {
        match (self, other) {
            (Val::Int(x), Val::Int(y)) => x == y,
            _ => py_eq(self, other),
        }
    }
}
impl Eq for Val {}

impl std::hash::Hash for Val {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        match self {
            Val::None => 0u8.hash(h),
            Val::Bool(b) => (*b as Int).hash(h),
            Val::Int(i) => i.hash(h),
            Val::Float(f) => {
                if f.fract() == 0.0 && f.is_finite() {
                    (*f as Int).hash(h)
                } else {
                    f.to_bits().hash(h)
                }
            }
            Val::Str(s) => s.hash(h),
            Val::E(x) => (Rc::as_ptr(x) as usize).hash(h),
            Val::Tuple(v) | Val::List(v) => {
                v.len().hash(h);
                for x in v.iter() {
                    x.hash(h);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// repr, exactly as Python prints it

pub fn str_repr(s: &str, out: &mut String) {
    let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push(quote);
}

/// repr(float): the shortest digits that read back the same value; fixed notation for exponents -4..16.
pub fn float_repr(v: f64) -> String {
    if v.is_nan() {
        return "nan".into();
    }
    if v.is_infinite() {
        return if v > 0.0 { "inf".into() } else { "-inf".into() };
    }
    if v == 0.0 {
        return if v.is_sign_negative() { "-0.0".into() } else { "0.0".into() };
    }
    let (neg, digits, exp) = shortest_digits(v);
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if (-4..16).contains(&exp) {
        if exp < 0 {
            out.push_str("0.");
            for _ in 0..(-exp - 1) {
                out.push('0');
            }
            out.push_str(&digits);
        } else {
            let point = (exp + 1) as usize;
            if digits.len() <= point {
                out.push_str(&digits);
                for _ in digits.len()..point {
                    out.push('0');
                }
                out.push_str(".0");
            } else {
                out.push_str(&digits[..point]);
                out.push('.');
                out.push_str(&digits[point..]);
            }
        }
    } else {
        out.push_str(&digits[..1]);
        if digits.len() > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        let _ = write!(out, "e{}{:02}", if exp < 0 { '-' } else { '+' }, exp.abs());
    }
    out
}

/// The shortest decimal digits that read back as v, and the exponent of the first: Python's repr (David Gay's
/// shortest mode) where two candidates of that length read back, the closer to v's exact value, a tie to the even
/// digit (Rust's shortest formatting can take the other: 587.12945556640625 -> ...062 in Python, ...063 in Rust).
fn shortest_digits(v: f64) -> (bool, String, i32) {
    let sci = format!("{v:e}");
    let (mant, exp) = sci.split_once('e').unwrap();
    let mut exp: i32 = exp.parse().unwrap();
    let neg = mant.starts_with('-');
    let mut digits: String = mant.chars().filter(|c| c.is_ascii_digit()).collect();
    let n = digits.len();
    let build = |d: &str, e: i32| -> f64 { format!("{}{}.{}e{}", if neg { "-" } else { "" }, &d[..1], &d[1..], e).parse().unwrap() };
    // the neighbours of the same length (last digit one lower and one higher, carrying)
    let step = |d: &str, up: bool| -> Option<(String, i32)> {
        let mut b: Vec<u8> = d.bytes().collect();
        let mut k = b.len();
        loop {
            if k == 0 {
                return None;
            }
            k -= 1;
            if up {
                if b[k] == b'9' {
                    b[k] = b'0';
                    continue;
                }
                b[k] += 1;
            } else {
                if b[k] == b'0' {
                    b[k] = b'9';
                    continue;
                }
                b[k] -= 1;
            }
            break;
        }
        if b[0] == b'0' {
            return None;
        }
        Some((String::from_utf8(b).unwrap(), exp))
    };
    let mut alts = Vec::new();
    for up in [false, true] {
        if let Some((d, e)) = step(&digits, up) {
            if build(&d, e) == v {
                alts.push((d, e));
            }
        }
    }
    if alts.is_empty() || n < 2 {
        return (neg, digits, exp);
    }
    // the exact value's digits decide
    let exact = format!("{:.800e}", v.abs());
    let (em, ee) = exact.split_once('e').unwrap();
    let ee: i32 = ee.parse().unwrap();
    let edigits: String = em.chars().filter(|c| c.is_ascii_digit()).collect();
    // |candidate - exact| in units of the exact digits' last place, compared as decimal strings aligned on ee
    let distance = |d: &str, e: i32| -> (bool, String) {
        // candidate digits aligned to the exact expansion's exponent
        let shift = (ee - e) as usize; // e <= ee + 1 in practice; candidates share the exponent
        let mut cand = String::new();
        for _ in 0..shift {
            cand.push('0');
        }
        cand.push_str(d);
        while cand.len() < edigits.len() {
            cand.push('0');
        }
        let (a, b) = (cand.as_bytes(), edigits.as_bytes());
        let bigger = a > b;
        let (hi, lo) = if bigger { (a, b) } else { (b, a) };
        let mut out = vec![0u8; hi.len()];
        let mut borrow = 0i32;
        for k in (0..hi.len()).rev() {
            let mut x = hi[k] as i32 - b'0' as i32 - borrow - (lo[k] as i32 - b'0' as i32);
            borrow = if x < 0 { 1 } else { 0 };
            if x < 0 {
                x += 10;
            }
            out[k] = x as u8 + b'0';
        }
        (bigger, String::from_utf8(out).unwrap())
    };
    let mut best = (digits.clone(), exp);
    let mut best_d = distance(&digits, exp).1;
    for (d, e) in alts {
        if e != exp {
            continue;
        }
        let dd = distance(&d, e).1;
        let last = |s: &str| (s.as_bytes()[s.len() - 1] - b'0') % 2 == 0;
        if dd < best_d || dd == best_d && last(&d) && !last(&best.0) {
            best = (d, e);
            best_d = dd;
        }
    }
    digits = best.0;
    exp = best.1;
    (neg, digits, exp)
}

/// "%.*g" % (precision, v), as Python (and C) format it.
pub fn format_g(v: f64, precision: usize) -> String {
    let p = precision.max(1);
    if v.is_nan() {
        return "nan".into();
    }
    if v.is_infinite() {
        return if v > 0.0 { "inf".into() } else { "-inf".into() };
    }
    let sci = format!("{:.*e}", p - 1, v);
    let (mant, exp) = sci.split_once('e').unwrap();
    let x: i32 = exp.parse().unwrap();
    let strip = |s: String| -> String {
        if s.contains('.') {
            let t = s.trim_end_matches('0');
            t.trim_end_matches('.').to_owned()
        } else {
            s
        }
    };
    if (p as i32) > x && x >= -4 {
        let decimals = (p as i32 - 1 - x) as usize;
        strip(format!("{:.*}", decimals, v))
    } else {
        let m = strip(mant.to_owned());
        format!("{m}e{}{:02}", if x < 0 { '-' } else { '+' }, x.abs())
    }
}

impl Val {
    pub fn repr(&self) -> String {
        let mut s = String::new();
        self.repr_into(&mut s);
        s
    }

    pub fn repr_into(&self, out: &mut String) {
        match self {
            Val::None => out.push_str("None"),
            Val::Bool(b) => out.push_str(if *b { "True" } else { "False" }),
            Val::Int(i) => {
                let _ = write!(out, "{i}");
            }
            Val::Float(f) => out.push_str(&float_repr(*f)),
            Val::Str(s) => str_repr(s.as_str(), out),
            Val::E(x) => x.repr_into(out),
            Val::Tuple(v) => {
                out.push('(');
                for (n, x) in v.iter().enumerate() {
                    if n > 0 {
                        out.push_str(", ");
                    }
                    x.repr_into(out);
                }
                if v.len() == 1 {
                    out.push(',');
                }
                out.push(')');
            }
            Val::List(v) => {
                out.push('[');
                for (n, x) in v.iter().enumerate() {
                    if n > 0 {
                        out.push_str(", ");
                    }
                    x.repr_into(out);
                }
                out.push(']');
            }
        }
    }
}

impl E {
    /// f"E({self.k},{self.a!r},{self.t})"
    pub fn repr_into(&self, out: &mut String) {
        out.push_str("E(");
        out.push_str(self.k.as_str());
        out.push(',');
        Val::Tuple(self.a.to_vec().into()).repr_into(out);
        out.push(',');
        match self.t {
            Some(t) => out.push_str(t.as_str()),
            None => out.push_str("None"),
        }
        out.push(')');
    }
    pub fn repr(&self) -> String {
        let mut s = String::new();
        self.repr_into(&mut s);
        s
    }
}

impl std::fmt::Debug for Val {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.repr())
    }
}
impl std::fmt::Debug for E {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.repr())
    }
}

// ---------------------------------------------------------------------------------------------------------------
// walking

/// The expressions directly inside e (through lists and tuples), in order.
pub fn children(x: &E) -> Vec<Ex> {
    let mut out = Vec::new();
    fn walk(v: &Val, out: &mut Vec<Ex>) {
        match v {
            Val::E(x) => out.push(x.clone()),
            Val::Tuple(items) | Val::List(items) => {
                for y in items.iter() {
                    walk(y, out);
                }
            }
            _ => {}
        }
    }
    for v in x.a.iter() {
        walk(v, &mut out);
    }
    out
}

/// for_each over children without allocating
pub fn each_child(x: &E, f: &mut dyn FnMut(&Ex)) {
    fn walk(v: &Val, f: &mut dyn FnMut(&Ex)) {
        match v {
            Val::E(x) => f(x),
            Val::Tuple(items) | Val::List(items) => {
                for y in items.iter() {
                    walk(y, f);
                }
            }
            _ => {}
        }
    }
    for v in x.a.iter() {
        walk(v, f);
    }
}

/// E(e.k, a with every expression x replaced by f(x), e.t)
pub fn rebuild(x: &E, f: &mut dyn FnMut(&Ex) -> Ex) -> Ex {
    fn m(v: &Val, f: &mut dyn FnMut(&Ex) -> Ex) -> Val {
        match v {
            Val::E(x) => Val::E(f(x)),
            Val::List(items) => Val::List(items.iter().map(|y| m(y, f)).collect::<Vec<_>>().into()),
            Val::Tuple(items) => Val::Tuple(items.iter().map(|y| m(y, f)).collect::<Vec<_>>().into()),
            other => other.clone(),
        }
    }
    let a: Vec<Val> = x.a.iter().map(|v| m(v, f)).collect();
    e(x.k, a, x.t)
}

/// E(e.k, a with f applied to every expression, fallible
pub fn try_rebuild(x: &E, f: &mut dyn FnMut(&Ex) -> R<Ex>) -> R<Ex> {
    fn m(v: &Val, f: &mut dyn FnMut(&Ex) -> R<Ex>) -> R<Val> {
        Ok(match v {
            Val::E(x) => Val::E(f(x)?),
            Val::List(items) => Val::List(items.iter().map(|y| m(y, f)).collect::<R<Vec<_>>>()?.into()),
            Val::Tuple(items) => Val::Tuple(items.iter().map(|y| m(y, f)).collect::<R<Vec<_>>>()?.into()),
            other => other.clone(),
        })
    }
    let a: Vec<Val> = x.a.iter().map(|v| m(v, f)).collect::<R<Vec<_>>>()?;
    Ok(e(x.k, a, x.t))
}

// ---------------------------------------------------------------------------------------------------------------
// constants and the arithmetic helpers

pub fn s16(v: Int) -> Int {
    if v & 0x8000 != 0 { v - 0x10000 } else { v }
}

pub fn s32(v: Int) -> Int {
    let v = v & MASK;
    if v & 0x8000_0000 != 0 { v - (1 << 32) } else { v }
}

pub fn wide(t: Sym) -> bool {
    t == crate::sym!("i64") || t == crate::sym!("u64")
}

/// C(v, t="i32", parts=None)
pub fn c_parts(v: Int, t: Sym, parts: Option<Vec<Val>>) -> Ex {
    let v = if !wide(t) { s32(v) } else { v };
    let p = parts.unwrap_or_else(|| vec![Val::Int(v)]);
    e(crate::sym!("const"), vec![Val::Int(v), Val::tuple(p)], Some(t))
}

pub fn c(v: Int) -> Ex {
    c_parts(v, crate::sym!("i32"), None)
}

pub fn ct(v: Int, t: Sym) -> Ex {
    c_parts(v, t, None)
}

/// parts(e): e.a[1] if len(e.a) > 1 else (e.a[0],)
pub fn parts(x: &E) -> Vec<Val> {
    if x.a.len() > 1 { x.a[1].items().to_vec() } else { vec![x.a[0].clone()] }
}

pub fn is_const(x: &E) -> bool {
    x.k == crate::sym!("const")
}

pub fn is_const_v(x: &E, v: Int) -> bool {
    x.k == crate::sym!("const") && matches!(&x.a[0], Val::Int(i) if *i == v)
        || x.k == crate::sym!("const") && matches!(&x.a[0], Val::Bool(b) if *b as Int == v)
}

pub fn mask32(mb: Int, me: Int) -> Int {
    if mb <= me {
        ((MASK >> mb) & (MASK << (31 - me))) & MASK
    } else {
        ((MASK >> mb) | (MASK << (31 - me))) & MASK
    }
}

pub fn bin(o: &str, l: Ex, r: Ex) -> Ex {
    e(crate::sym!("bin"), vec![Val::s(o), Val::E(l), Val::E(r)], Some(crate::sym!("i32")))
}

pub fn rotl(x: Ex, sh: Int) -> Ex {
    if sh == 0 {
        return x;
    }
    e(crate::sym!("intr"), vec![Val::s("_rotl"), Val::list(vec![Val::E(x), Val::E(c(sh))])], Some(crate::sym!("u32")))
}

pub fn cast(x: Ex, t: &str) -> Ex {
    e(crate::sym!("cast"), vec![Val::E(x)], Some(Sym::new(t)))
}

pub fn rlwinm(src: Ex, sh: Int, mb: Int, me: Int) -> Ex {
    let m = mask32(mb, me);
    if sh == 0 {
        if mb == 24 && me == 31 {
            return cast(src, "u8");
        }
        if mb == 16 && me == 31 {
            return cast(src, "u16");
        }
        return bin("&", src, c(m));
    }
    if mb == 0 && me == 31 - sh {
        return bin("<<", src, c(sh));
    }
    if mb == me && me == 31 && sh != 1 {
        return cast(bin("&", bin(">>u", src, c(32 - sh)), c(1)), "u8");
    }
    if me == 31 && mb == 32 - sh {
        return bin(">>u", src, c(32 - sh));
    }
    if me == 31 && mb > 32 - sh - 1 && mb >= 32 - sh {
        return bin("&", bin(">>u", src, c(32 - sh)), c(m));
    }
    if mb <= me && me <= 31 - sh {
        return bin("&", bin("<<", src, c(sh)), c(m));
    }
    if mb <= me && mb >= 32 - sh {
        return bin("&", bin(">>u", src, c(32 - sh)), c(m));
    }
    if mb == 0 && me == 31 {
        return rotl(src, sh);
    }
    bin("&", rotl(src, sh), c(m))
}

pub fn add(a: Ex, b: Ex) -> Ex {
    simplify(bin("+", a, b))
}

fn cat(a: Vec<Val>, b: Vec<Val>) -> Vec<Val> {
    let mut v = a;
    v.extend(b);
    v
}

pub fn simplify(x: Ex) -> Ex {
    if x.k != crate::sym!("bin") {
        return x;
    }
    let o = x.sym(0);
    let l = x.ex(1).clone();
    let r = x.ex(2).clone();
    if o == crate::sym!("+") {
        if l.k == crate::sym!("sp") && is_const(&r) {
            return e(crate::sym!("sp"), vec![Val::Int(l.int(0) + r.int(0))], Some(crate::sym!("i32")));
        }
        if is_const(&l) && is_const(&r) {
            return c_parts(l.int(0) + r.int(0), crate::sym!("i32"), Some(cat(parts(&l), parts(&r))));
        }
        if is_const_v(&r, 0) {
            return l;
        }
        if is_const_v(&l, 0) {
            return r;
        }
        if l.k == crate::sym!("bin") && l.sym(0) == crate::sym!("+") && is_const(l.ex(2)) && is_const(&r) {
            let k = l.ex(2);
            return simplify(bin(
                "+",
                l.ex(1).clone(),
                c_parts(k.int(0) + r.int(0), crate::sym!("i32"), Some(cat(parts(k), parts(&r)))),
            ));
        }
        if l.k == crate::sym!("laddr") && is_const(&r) {
            return bin("+", l, r);
        }
    }
    if (o == crate::sym!("|") || o == crate::sym!("^")) && is_const(&l) && is_const(&r) {
        let v = if o == crate::sym!("|") { l.int(0) | r.int(0) } else { l.int(0) ^ r.int(0) };
        return c(v);
    }
    if o == crate::sym!("|") && is_const_v(&r, 0) {
        return l;
    }
    x
}

/// Hacker's Delight magic for signed division by d >= 2: (M as signed, shift, whether x is added).
pub fn sdiv_magic(d: Int) -> (Int, Int, bool) {
    let two31: Int = 1 << 31;
    let ad = d.abs();
    let t = two31 + ((d & MASK) >> 31);
    let anc = t - 1 - t.rem_euclid(ad);
    let mut p = 31;
    let (mut q1, mut r1) = (two31.div_euclid(anc), two31 - two31.div_euclid(anc) * anc);
    let (mut q2, mut r2) = (two31.div_euclid(ad), two31 - two31.div_euclid(ad) * ad);
    loop {
        p += 1;
        q1 *= 2;
        r1 *= 2;
        if r1 >= anc {
            q1 += 1;
            r1 -= anc;
        }
        q2 *= 2;
        r2 *= 2;
        if r2 >= ad {
            q2 += 1;
            r2 -= ad;
        }
        let delta = ad - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let m = (q2 + 1) & MASK;
    let ms = if m & 0x8000_0000 != 0 { m - (1 << 32) } else { m };
    (ms, p - 32, ms < 0)
}

fn sdiv_table() -> &'static Vec<(Int, Int, bool)> {
    static T: std::sync::OnceLock<Vec<(Int, Int, bool)>> = std::sync::OnceLock::new();
    T.get_or_init(|| (0..(1 << 16)).map(|d| if d >= 2 { sdiv_magic(d) } else { (0, 0, false) }).collect())
}

pub fn signed_divisor(m: Int, s: Int, added: bool) -> Option<Int> {
    let m = m & MASK;
    let ms = if m & 0x8000_0000 != 0 { m - (1 << 32) } else { m };
    let table = sdiv_table();
    for d in 2..(1 << 16) {
        if d & (d - 1) == 0 {
            continue;
        }
        let g = table[d as usize];
        // sdiv_magic(d) == (ms if added or ms > 0 else ms, s, added) or sdiv_magic(d)[:2] == (ms, s) and [2] == added
        if g == (ms, s, added) || ((g.0, g.1) == (ms, s) && g.2 == added) {
            return Some(d);
        }
    }
    None
}

pub fn unsigned_divisor(m: Int, s: Int) -> Option<Int> {
    for d in 2..(1 << 16) {
        if d & (d - 1) == 0 {
            continue;
        }
        for extra in 0..32 {
            if ((1i128 << (32 + extra)) + d - 1) / d == m && extra == s {
                return Some(d);
            }
        }
    }
    None
}

/// float -> f32 as struct.pack(">f") does: None where Python raises OverflowError ("float too large to pack").
pub fn pack_f32(v: f64) -> Option<f32> {
    let f = v as f32;
    if f.is_infinite() && v.is_finite() {
        // Python's pack rounds, then raises if the rounded value overflows
        return None;
    }
    Some(f)
}

pub fn float_literal(v: f64, t: Sym) -> R<String> {
    if v.is_nan() || v.is_infinite() {
        return unsupported("non-finite float constant");
    }
    if t == crate::sym!("f32") {
        let mut s = float_repr(v);
        for digits in 1..10 {
            let cand = format_g(v, digits);
            let fv: f64 = cand.parse().unwrap();
            let Some(packed) = pack_f32(fv) else { continue };
            if packed as f64 == v && fv.abs() <= 3.4028234663852886e38 {
                s = cand;
                break;
            }
        }
        if !s.contains('.') && !s.contains('e') && !s.contains("inf") {
            s.push_str(".0");
        }
        s.push('f');
        return Ok(s);
    }
    let mut s = float_repr(v);
    if !s.contains('.') && !s.contains('e') {
        s.push_str(".0");
    }
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reprs() {
        assert_eq!(float_repr(1.0), "1.0");
        assert_eq!(float_repr(1e16), "1e+16");
        assert_eq!(float_repr(1e-5), "1e-05");
        assert_eq!(float_repr(0.0001), "0.0001");
        assert_eq!(float_repr(123456789012345680.0), "1.2345678901234568e+17");
        assert_eq!(float_repr(1.5e15), "1500000000000000.0");
        assert_eq!(float_repr(-2.5), "-2.5");
        assert_eq!(float_repr(0.1), "0.1");
        assert_eq!(float_repr(587.12945556640625), "587.1294555664062");
        assert_eq!(float_repr(1.0 / 3.0), "0.3333333333333333");
        assert_eq!(float_repr(2.0 / 3.0), "0.6666666666666666");
        assert_eq!(format_g(0.1, 1), "0.1");
        assert_eq!(format_g(1234567.0, 3), "1.23e+06");
        assert_eq!(format_g(100.0, 1), "1e+02");
        assert_eq!(format_g(0.0001, 2), "0.0001");
        assert_eq!(format_g(0.00001, 2), "1e-05");
        assert_eq!(format_g(2.5, 1), "2");
        let mut s = String::new();
        str_repr("a'b", &mut s);
        assert_eq!(s, "\"a'b\"");
    }
}

// ---------------------------------------------------------------------------------------------------------------
// shorthand constructors (Python's E(k, a) defaults the type to "i32"; E(k, a, None) has none)

pub fn mk(k: Sym, a: Vec<Val>) -> Ex {
    e(k, a, Some(crate::sym!("i32")))
}
pub fn mkt(k: Sym, a: Vec<Val>, t: Sym) -> Ex {
    e(k, a, Some(t))
}
pub fn mkn(k: Sym, a: Vec<Val>) -> Ex {
    e(k, a, None)
}
pub fn mko(k: Sym, a: Vec<Val>, t: Option<Sym>) -> Ex {
    e(k, a, t)
}

/// A definition: (instruction index or -1 for the entry value, register)
pub type Def = (i64, Sym);

pub fn dval(d: Def) -> Val {
    Val::tuple(vec![Val::Int(d.0 as Int), Val::Str(d.1)])
}

pub fn as_def(v: &Val) -> Def {
    let it = v.items();
    (it[0].as_int() as i64, it[1].as_sym())
}
