//! An MSVC C++ name demangler, good enough for function types: the calling convention, member/static/virtual,
//! const `this`, the return type and the parameters (builtins, pointers, references, const, classes, structs,
//! unions and enums with their namespaces, name and type back-references, templates kept as opaque names).
//! C names (no leading '?') carry no types: `parse` gives None for them.
//!
//! `parse(mangled) -> Option<Symbol>`; `Symbol::Func` carries a `Func` whose `classes()` gives the lifter's type
//! classes (i8 u8 i16 u16 i32 u32 i64 u64 f32 f64 ptr enum, "agg" for a class by value) and `c_prototype` a C
//! declaration with the struct/class tags it needs.

use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum Tag {
    Struct,
    Class,
    Union,
    Enum,
}

impl Tag {
    pub fn word(&self) -> &'static str {
        match self {
            Tag::Struct => "struct",
            Tag::Class => "class",
            Tag::Union => "union",
            Tag::Enum => "enum",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Void,
    /// (lifter class, C spelling)
    Prim(&'static str, &'static str),
    /// pointer (`*`) or reference (`&`) to a type, the pointee const or not
    Ptr { reference: bool, konst: bool, to: Box<Ty>, cv: bool },
    /// a pointer to a function
    FnPtr(Box<Sig>),
    /// a pointer to member (data or function)
    MemberPtr,
    Named(Tag, String),
    Array(Vec<i64>, Box<Ty>),
    /// a cv-qualified type by value (`?B`, `$$C`)
    Cv(bool, Box<Ty>),
    Nullptr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Sig {
    pub cc: &'static str,
    /// None for constructors and destructors
    pub ret: Option<Ty>,
    pub params: Vec<Ty>,
    pub varargs: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Func {
    /// the qualified name, scopes joined by `::`, innermost last
    pub name: String,
    /// the enclosing class or namespace (`a::b` of `a::b::f`), empty for a global
    pub scope: String,
    /// a non-static member function: `this` is the first argument
    pub member: bool,
    pub is_static: bool,
    pub is_virtual: bool,
    pub const_this: bool,
    /// a thunk (this-adjusting or vtordisp)
    pub thunk: bool,
    pub sig: Sig,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Symbol {
    Func(Func),
    /// a vftable, RTTI record, string literal, guard: parsed, no type
    Data(String),
    /// a variable: its qualified name, type (const or not) and storage (0 private, 1 protected, 2 public static
    /// member, 3 global, 4 function-local static)
    Var { name: String, ty: Ty, konst: bool, storage: u8 },
}

struct P<'a> {
    s: &'a [u8],
    i: usize,
    names: Vec<String>,
    types: Vec<Ty>,
}

type R<T> = Result<T, String>;

fn prim(c: u8) -> Option<Ty> {
    Some(match c {
        b'C' => Ty::Prim("i8", "signed char"),
        b'D' => Ty::Prim("i8", "char"),
        b'E' => Ty::Prim("u8", "unsigned char"),
        b'F' => Ty::Prim("i16", "short"),
        b'G' => Ty::Prim("u16", "unsigned short"),
        b'H' => Ty::Prim("i32", "int"),
        b'I' => Ty::Prim("u32", "unsigned int"),
        b'J' => Ty::Prim("i32", "long"),
        b'K' => Ty::Prim("u32", "unsigned long"),
        b'M' => Ty::Prim("f32", "float"),
        b'N' => Ty::Prim("f64", "double"),
        b'O' => Ty::Prim("f64", "long double"),
        _ => return None,
    })
}

fn prim_ext(c: u8) -> Option<Ty> {
    Some(match c {
        b'D' => Ty::Prim("i8", "__int8"),
        b'E' => Ty::Prim("u8", "unsigned __int8"),
        b'F' => Ty::Prim("i16", "__int16"),
        b'G' => Ty::Prim("u16", "unsigned __int16"),
        b'H' => Ty::Prim("i32", "__int32"),
        b'I' => Ty::Prim("u32", "unsigned __int32"),
        b'J' => Ty::Prim("i64", "__int64"),
        b'K' => Ty::Prim("u64", "unsigned __int64"),
        b'N' => Ty::Prim("u8", "bool"),
        b'W' => Ty::Prim("u16", "wchar_t"),
        b'S' => Ty::Prim("u16", "char16_t"),
        b'U' => Ty::Prim("u32", "char32_t"),
        _ => return None,
    })
}

fn operator(code: &str) -> Option<&'static str> {
    Some(match code {
        "0" => "`ctor'",
        "1" => "`dtor'",
        "2" => "operator new",
        "3" => "operator delete",
        "4" => "operator=",
        "5" => "operator>>",
        "6" => "operator<<",
        "7" => "operator!",
        "8" => "operator==",
        "9" => "operator!=",
        "A" => "operator[]",
        "B" => "operator `cast'",
        "C" => "operator->",
        "D" => "operator*",
        "E" => "operator++",
        "F" => "operator--",
        "G" => "operator-",
        "H" => "operator+",
        "I" => "operator&",
        "J" => "operator->*",
        "K" => "operator/",
        "L" => "operator%",
        "M" => "operator<",
        "N" => "operator<=",
        "O" => "operator>",
        "P" => "operator>=",
        "Q" => "operator,",
        "R" => "operator()",
        "S" => "operator~",
        "T" => "operator^",
        "U" => "operator|",
        "V" => "operator&&",
        "W" => "operator||",
        "X" => "operator*=",
        "Y" => "operator+=",
        "Z" => "operator-=",
        "_0" => "operator/=",
        "_1" => "operator%=",
        "_2" => "operator>>=",
        "_3" => "operator<<=",
        "_4" => "operator&=",
        "_5" => "operator|=",
        "_6" => "operator^=",
        "_7" => "`vftable'",
        "_8" => "`vbtable'",
        "_9" => "`vcall'",
        "_A" => "`typeof'",
        "_B" => "`local static guard'",
        "_D" => "`vbase destructor'",
        "_E" => "`vector deleting destructor'",
        "_F" => "`default constructor closure'",
        "_G" => "`scalar deleting destructor'",
        "_H" => "`vector constructor iterator'",
        "_I" => "`vector destructor iterator'",
        "_J" => "`vector vbase constructor iterator'",
        "_K" => "`virtual displacement map'",
        "_L" => "`eh vector constructor iterator'",
        "_M" => "`eh vector destructor iterator'",
        "_N" => "`eh vector vbase constructor iterator'",
        "_O" => "`copy constructor closure'",
        "_S" => "`local vftable'",
        "_T" => "`local vftable constructor closure'",
        "_U" => "operator new[]",
        "_V" => "operator delete[]",
        "_X" => "`placement delete closure'",
        "_Y" => "`placement delete[] closure'",
        _ => return None,
    })
}

impl<'a> P<'a> {
    fn peek(&self) -> Option<u8> {
        self.s.get(self.i).copied()
    }
    fn at(&self, k: usize) -> Option<u8> {
        self.s.get(self.i + k).copied()
    }
    fn next(&mut self) -> R<u8> {
        let c = self.peek().ok_or_else(|| "unexpected end".to_string())?;
        self.i += 1;
        Ok(c)
    }
    fn eat(&mut self, c: u8) -> bool {
        if self.peek() == Some(c) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn eat_str(&mut self, t: &str) -> bool {
        if self.s[self.i..].starts_with(t.as_bytes()) {
            self.i += t.len();
            true
        } else {
            false
        }
    }
    fn expect(&mut self, c: u8) -> R<()> {
        if self.eat(c) {
            Ok(())
        } else {
            Err(format!("expected '{}' at {}", c as char, self.i))
        }
    }
    fn err<T>(&self, what: &str) -> R<T> {
        Err(format!("{what} at {} ('{}')", self.i, String::from_utf8_lossy(&self.s[self.i.min(self.s.len())..])))
    }

    /// an encoded number: [?] (digit = value - 1 | hex A..P '@')
    fn number(&mut self) -> R<i64> {
        let neg = self.eat(b'?');
        let c = self.next()?;
        let v = if c.is_ascii_digit() {
            (c - b'0') as i64 + 1
        } else {
            let mut v: i64 = 0;
            let mut c = c;
            let mut n = 0;
            while c != b'@' {
                if !(b'A'..=b'P').contains(&c) || n > 16 {
                    return self.err("bad number");
                }
                v = v.wrapping_mul(16).wrapping_add((c - b'A') as i64);
                n += 1;
                c = self.next()?;
            }
            v
        };
        Ok(if neg { -v } else { v })
    }

    fn simple_name(&mut self) -> R<String> {
        let start = self.i;
        while self.peek().map_or(false, |c| c != b'@') {
            self.i += 1;
        }
        if self.i == start {
            return self.err("empty name");
        }
        let n = String::from_utf8_lossy(&self.s[start..self.i]).into_owned();
        self.expect(b'@')?;
        Ok(n)
    }

    fn memo(&mut self, n: &str) {
        if self.names.len() < 10 && !self.names.iter().any(|x| x == n) {
            self.names.push(n.to_owned());
        }
    }

    /// `?$name@args@`: a template's name, its arguments in their own back-reference context
    fn template_name(&mut self) -> R<String> {
        let outer_names = std::mem::take(&mut self.names);
        let outer_types = std::mem::take(&mut self.types);
        let r = (|| {
            let base = if self.peek() == Some(b'?') {
                // a template operator: ?$?4...
                self.i += 1;
                self.special_name()?
            } else {
                let n = self.simple_name()?;
                self.memo(&n);
                n
            };
            let mut args = Vec::new();
            while !self.eat(b'@') {
                args.push(self.template_arg()?);
            }
            Ok(format!("{base}<{}>", args.join(",")))
        })();
        self.names = outer_names;
        self.types = outer_types;
        r
    }

    fn template_arg(&mut self) -> R<String> {
        if self.eat_str("$$V") || self.eat_str("$$Z") || self.eat_str("$$$V") {
            return Ok(String::new());
        }
        if self.peek() == Some(b'$') && self.at(1) != Some(b'$') {
            self.i += 1;
            let c = self.next()?;
            return match c {
                b'0' | b'D' | b'Q' => Ok(self.number()?.to_string()),
                b'1' | b'H' | b'I' | b'J' | b'E' => {
                    if c != b'1' && c != b'E' {
                        // $H/$I/$J: a symbol (or '@') and 1-3 numbers
                        let s = if self.peek() == Some(b'?') { self.symbol_text()? } else { String::new() };
                        let k = match c { b'H' => 1, b'I' => 2, _ => 3 };
                        for _ in 0..k {
                            self.number()?;
                        }
                        Ok(s)
                    } else if self.eat(b'@') {
                        Ok("nullptr".into())
                    } else {
                        Ok(format!("&{}", self.symbol_text()?))
                    }
                }
                b'2' => {
                    let m = self.number()?;
                    let e = self.number()?;
                    Ok(format!("{m}e{e}"))
                }
                b'F' | b'G' => {
                    let k = if c == b'F' { 2 } else { 3 };
                    for _ in 0..k {
                        self.number()?;
                    }
                    Ok("{}".into())
                }
                _ => self.err("template argument"),
            };
        }
        let start = self.i;
        let t = self.ty(true)?;
        if self.i - start > 1 && self.types.len() < 10 {
            self.types.push(t.clone());
        }
        Ok(render(&t, ""))
    }

    /// a nested mangled symbol (a template argument, a dynamic initializer's variable): its text
    fn symbol_text(&mut self) -> R<String> {
        let r = self.symbol().map(|s| match s {
            Symbol::Func(f) => f.name,
            Symbol::Data(d) => d,
            Symbol::Var { name, .. } => name,
        });
        r
    }

    /// the first fragment's special name after '?' (an operator, ctor/dtor, ...)
    fn special_name(&mut self) -> R<String> {
        if self.eat(b'$') {
            return self.template_name();
        }
        let c = self.next()?;
        let code = if c == b'_' {
            let d = self.next()?;
            if d == b'_' {
                // ?__E / ?__F: dynamic initializer / atexit destructor of a variable
                let e = self.next()?;
                if e == b'E' || e == b'F' {
                    let v = if self.peek() == Some(b'?') {
                        let t = self.symbol_text()?;
                        self.expect(b'@')?;
                        t
                    } else {
                        let n = self.simple_name()?;
                        n
                    };
                    return Ok(format!("`dynamic {}' for {v}", if e == b'E' { "initializer" } else { "atexit destructor" }));
                }
                if e == b'K' {
                    let n = self.simple_name()?;
                    return Ok(format!("operator \"\"{n}"));
                }
                return self.err("special __ name");
            }
            if d == b'R' {
                return self.err("rtti");
            }
            format!("_{}", d as char)
        } else {
            (c as char).to_string()
        };
        operator(&code).map(String::from).ok_or_else(|| format!("operator code {code}"))
    }

    /// one scope fragment
    fn fragment(&mut self) -> R<String> {
        let c = self.peek().ok_or("end in name")?;
        if c.is_ascii_digit() {
            self.i += 1;
            let k = (c - b'0') as usize;
            return self.names.get(k).cloned().ok_or_else(|| format!("name backref {k}"));
        }
        if c == b'?' {
            self.i += 1;
            if self.eat(b'$') {
                let t = self.template_name()?;
                self.memo(&t);
                return Ok(t);
            }
            if self.s[self.i..].starts_with(b"A0x") {
                // anonymous namespace ?A0x...@
                self.i += 1;
                let _ = self.simple_name()?;
                let n = "`anonymous namespace'".to_string();
                self.memo(&n);
                return Ok(n);
            }
            if self.peek() == Some(b'?') {
                // a nested symbol as a scope
                let t = self.symbol_text()?;
                return Ok(format!("`{t}'"));
            }
            // a locally scoped name: ?number?symbol
            let k = self.number()?;
            if self.eat(b'?') {
                let t = self.symbol_text()?;
                return Ok(format!("`{t}'::`{k}'"));
            }
            return Ok(format!("`{k}'"));
        }
        let n = self.simple_name()?;
        self.memo(&n);
        Ok(n)
    }

    /// a qualified name: fragments innermost first, up to '@'; Vec innermost first
    fn qualified(&mut self, first_special: bool) -> R<(Vec<String>, Option<String>)> {
        let mut parts = Vec::new();
        let mut special = None;
        if first_special {
            if self.peek() == Some(b'?') && self.at(1) != Some(b'$') {
                self.i += 1;
                let s = self.special_name()?;
                if s.starts_with("`dynamic") {
                    parts.push(s);
                } else {
                    special = Some(s);
                }
            } else {
                parts.push(self.fragment()?);
            }
        }
        while !self.eat(b'@') {
            if self.peek().is_none() {
                return self.err("unterminated name");
            }
            parts.push(self.fragment()?);
        }
        Ok((parts, special))
    }

    fn cv(&mut self) -> R<(bool, bool)> {
        // modifiers E (__ptr64), I (__restrict), F (__unaligned)
        while matches!(self.peek(), Some(b'E') | Some(b'I') | Some(b'F')) {
            self.i += 1;
        }
        let c = self.next()?;
        Ok(match c {
            b'A' | b'Q' | b'M' => (false, false),
            b'B' | b'R' | b'N' => (true, false),
            b'C' | b'S' | b'O' => (false, true),
            b'D' | b'T' | b'P' => (true, true),
            _ => return self.err("cv"),
        })
    }

    fn tagged(&mut self, tag: Tag) -> R<Ty> {
        let (parts, special) = self.qualified(false)?;
        if special.is_some() {
            return self.err("special in type name");
        }
        let mut p = parts;
        p.reverse();
        Ok(Ty::Named(tag, p.join("::")))
    }

    fn fn_sig(&mut self, ctor: bool) -> R<Sig> {
        let cc = match self.next()? {
            b'A' | b'B' => "__cdecl",
            b'C' | b'D' => "__pascal",
            b'E' | b'F' => "__thiscall",
            b'G' | b'H' => "__stdcall",
            b'I' | b'J' => "__fastcall",
            b'Q' => "__vectorcall",
            b'S' => "__swift_1",
            _ => return self.err("calling convention"),
        };
        let ret = if ctor && self.eat(b'@') {
            None
        } else if self.eat(b'@') {
            None
        } else {
            Some(self.ty(false)?)
        };
        let (params, varargs) = self.params()?;
        // throw specification
        if !self.eat(b'Z') {
            if self.eat(b'_') && self.eat(b'E') {
                // noexcept
            } else {
                return self.err("throw spec");
            }
        }
        Ok(Sig { cc, ret, params, varargs })
    }

    fn params(&mut self) -> R<(Vec<Ty>, bool)> {
        if self.eat(b'X') {
            return Ok((Vec::new(), false));
        }
        let mut ps = Vec::new();
        loop {
            match self.peek() {
                Some(b'@') => {
                    self.i += 1;
                    return Ok((ps, false));
                }
                Some(b'Z') => {
                    self.i += 1;
                    return Ok((ps, true));
                }
                None => return self.err("end in parameters"),
                Some(c) if c.is_ascii_digit() => {
                    self.i += 1;
                    let k = (c - b'0') as usize;
                    ps.push(self.types.get(k).cloned().ok_or_else(|| format!("type backref {k}"))?);
                }
                _ => {
                    let start = self.i;
                    let t = self.ty(false)?;
                    if self.i - start > 1 && self.types.len() < 10 {
                        self.types.push(t.clone());
                    }
                    ps.push(t);
                }
            }
        }
    }

    fn pointer(&mut self, reference: bool, cv: bool) -> R<Ty> {
        if self.eat(b'6') {
            let s = self.fn_sig(false)?;
            return Ok(Ty::FnPtr(Box::new(s)));
        }
        if self.eat(b'8') {
            // pointer to member function: class name, this cv, signature
            self.qualified(false)?;
            self.cv()?;
            self.fn_sig(false)?;
            return Ok(Ty::MemberPtr);
        }
        if matches!(self.peek(), Some(b'Q'..=b'T')) {
            // pointer to data member: class, member type
            self.i += 1;
            self.qualified(false)?;
            self.ty(true)?;
            return Ok(Ty::MemberPtr);
        }
        let (konst, _) = self.cv()?;
        let to = self.ty(true)?;
        if let Ty::MemberPtr = to {
            return Ok(Ty::MemberPtr);
        }
        Ok(Ty::Ptr { reference, konst, to: Box::new(to), cv })
    }

    /// a type; `pointee`: after a pointer's cv (arrays and member pointers allowed)
    fn ty(&mut self, pointee: bool) -> R<Ty> {
        let c = self.next()?;
        if let Some(t) = prim(c) {
            return Ok(t);
        }
        match c {
            b'X' => Ok(Ty::Void),
            b'_' => {
                let d = self.next()?;
                if d == b'X' {
                    // a coclass
                    return self.tagged(Tag::Class);
                }
                prim_ext(d).ok_or_else(|| format!("type _{}", d as char))
            }
            b'P' | b'Q' | b'R' | b'S' => self.pointer(false, c == b'Q' || c == b'S'),
            b'A' | b'B' => self.pointer(true, false),
            b'T' => self.tagged(Tag::Union),
            b'U' => self.tagged(Tag::Struct),
            b'V' => self.tagged(Tag::Class),
            b'W' => {
                let _ = self.next()?; // the enum's underlying width digit
                self.tagged(Tag::Enum)
            }
            b'Y' => {
                let n = self.number()?;
                let mut dims = Vec::new();
                for _ in 0..n {
                    dims.push(self.number()?);
                }
                let t = self.ty(true)?;
                Ok(Ty::Array(dims, Box::new(t)))
            }
            b'?' => {
                let (konst, _) = self.cv()?;
                let t = self.ty(true)?;
                Ok(if konst { Ty::Cv(true, Box::new(t)) } else { t })
            }
            b'$' => {
                if self.eat(b'$') {
                    let d = self.next()?;
                    match d {
                        b'C' => {
                            let (konst, _) = self.cv()?;
                            let t = self.ty(true)?;
                            Ok(if konst { Ty::Cv(true, Box::new(t)) } else { t })
                        }
                        b'Q' | b'R' => self.pointer(true, false),
                        b'A' => {
                            if self.eat(b'6') || self.eat(b'8') {
                                let s = self.fn_sig(false)?;
                                Ok(Ty::FnPtr(Box::new(s)))
                            } else {
                                self.err("$$A")
                            }
                        }
                        b'B' => self.ty(true),
                        b'T' => Ok(Ty::Nullptr),
                        _ => self.err("$$ type"),
                    }
                } else {
                    self.err("$ type")
                }
            }
            _ => {
                let _ = pointee;
                self.i -= 1;
                self.err("type")
            }
        }
    }

    /// a whole symbol after its leading '?'
    fn symbol(&mut self) -> R<Symbol> {
        self.expect(b'?')?;
        // string literals and RTTI records: data with their own grammars
        if self.s[self.i..].starts_with(b"?_C@") || self.s[self.i..].starts_with(b"?_R") {
            self.i = self.s.len();
            return Ok(Symbol::Data(String::from_utf8_lossy(self.s).into_owned()));
        }
        let (mut parts, special) = self.qualified(true)?;
        parts.reverse();
        let scope = parts.join("::");
        let base = match &special {
            Some(s) if s == "`ctor'" => parts.last().map(|c| c.split('<').next().unwrap_or(c).to_owned()).unwrap_or_default(),
            Some(s) if s == "`dtor'" => format!("~{}", parts.last().map(|c| c.split('<').next().unwrap_or(c)).unwrap_or("")),
            Some(s) => s.clone(),
            None => parts.pop().unwrap_or_default(),
        };
        let scope = if special.is_some() { scope } else { parts.join("::") };
        let name = if scope.is_empty() { base.clone() } else { format!("{scope}::{base}") };
        let ctor = matches!(special.as_deref(), Some("`ctor'") | Some("`dtor'"));
        let c = self.next()?;
        match c {
            b'0'..=b'4' => {
                let ty = self.ty(true)?;
                let (konst, _) = self.cv()?;
                Ok(Symbol::Var { name, ty, konst, storage: c - b'0' })
            }
            b'5' => {
                // a local static guard: its index
                if self.peek().is_some() {
                    self.number()?;
                }
                Ok(Symbol::Data(name))
            }
            b'6' | b'7' => {
                let _ = self.cv()?;
                while !self.eat(b'@') {
                    if self.peek().is_none() {
                        break;
                    }
                    self.qualified(false)?;
                }
                Ok(Symbol::Data(name))
            }
            b'8' | b'9' => Ok(Symbol::Data(name)),
            b'$' => {
                // vtordisp / adjustor thunks: $0..$5 with 2 numbers, $R with 4 numbers, then a member function
                let d = self.next()?;
                let n = match d {
                    b'0'..=b'5' => 2,
                    b'R' => 4,
                    b'B' => {
                        // vcall thunk: number, then 'A' (flat)
                        self.number()?;
                        self.expect(b'A')?;
                        self.eat(b'A');
                        return Ok(Symbol::Data(name));
                    }
                    _ => return self.err("$ thunk"),
                };
                for _ in 0..n {
                    self.number()?;
                }
                let (konst, _) = self.cv()?;
                let sig = self.fn_sig(ctor)?;
                Ok(Symbol::Func(Func {
                    name,
                    scope,
                    member: true,
                    is_static: false,
                    is_virtual: true,
                    const_this: konst,
                    thunk: true,
                    sig,
                }))
            }
            b'A'..=b'Z' => {
                let k = c - b'A';
                let (member, is_static, is_virtual, thunk) = match c {
                    b'Y' | b'Z' => (false, false, false, false),
                    _ => match (k / 2) % 4 {
                        0 => (true, false, false, false),
                        1 => (false, true, false, false),
                        2 => (true, false, true, false),
                        _ => (true, false, true, true),
                    },
                };
                if thunk {
                    self.number()?;
                }
                let mut const_this = false;
                if member {
                    const_this = self.cv()?.0;
                }
                let sig = self.fn_sig(ctor)?;
                Ok(Symbol::Func(Func { name, scope, member, is_static, is_virtual, const_this, thunk, sig }))
            }
            _ => self.err("symbol kind"),
        }
    }
}

/// Demangle `mangled`: None for a C name; Err for a name the grammar here does not cover.
pub fn parse(mangled: &str) -> Option<Result<Symbol, String>> {
    if !mangled.starts_with('?') {
        return None;
    }
    let mut p = P { s: mangled.as_bytes(), i: 0, names: Vec::new(), types: Vec::new() };
    Some(p.symbol().and_then(|s| {
        if p.i != p.s.len() {
            Err(format!("trailing '{}'", String::from_utf8_lossy(&p.s[p.i..])))
        } else {
            Ok(s)
        }
    }))
}

/// C spelling of `t` around declarator `d`
pub fn render(t: &Ty, d: &str) -> String {
    let sp = |d: &str| if d.is_empty() { String::new() } else { format!(" {d}") };
    match t {
        Ty::Void => format!("void{}", sp(d)),
        Ty::Prim(_, c) => format!("{c}{}", sp(d)),
        Ty::Named(tag, n) => format!("{} {n}{}", tag.word(), sp(d)),
        Ty::Ptr { reference, konst, to, cv } => {
            let star = if *reference { "&" } else { "*" };
            let inner = if *cv { format!("{star} const{}", sp(d)) } else { format!("{star}{d}") };
            let inner = if matches!(**to, Ty::Array(..)) { format!("({inner})") } else { inner };
            let base = render(to, &inner);
            if *konst {
                format!("const {base}")
            } else {
                base
            }
        }
        Ty::FnPtr(s) => {
            let ps: Vec<String> = s.params.iter().map(|p| render(p, "")).collect();
            let mut list = ps.join(", ");
            if s.varargs {
                list.push_str(if list.is_empty() { "..." } else { ", ..." });
            }
            if list.is_empty() {
                list = "void".into();
            }
            let ret = s.ret.as_ref().map_or("void".to_string(), |r| render(r, ""));
            format!("{ret} (*{d})({list})")
        }
        Ty::MemberPtr => format!("int /* member pointer */{}", sp(d)),
        Ty::Array(dims, to) => {
            let mut s = d.to_string();
            for n in dims {
                let _ = write!(s, "[{n}]");
            }
            render(to, &s)
        }
        Ty::Cv(k, to) => {
            let b = render(to, d);
            if *k {
                format!("const {b}")
            } else {
                b
            }
        }
        Ty::Nullptr => format!("decltype(nullptr){}", sp(d)),
    }
}

/// the lifter's class of a type: i8 u8 i16 u16 i32 u32 i64 u64 f32 f64 ptr enum void, or "agg" (a class, struct,
/// union or array by value: its ABI is not a single register)
pub fn class(t: &Ty) -> &'static str {
    match t {
        Ty::Void => "void",
        Ty::Prim(c, _) => c,
        Ty::Ptr { .. } | Ty::FnPtr(_) | Ty::Nullptr => "ptr",
        Ty::MemberPtr => "agg",
        Ty::Named(Tag::Enum, _) => "enum",
        Ty::Named(..) | Ty::Array(..) => "agg",
        Ty::Cv(_, to) => class(to),
    }
}

/// the struct/class/union/enum tags a type names (to forward-declare)
pub fn tags(t: &Ty, out: &mut Vec<(Tag, String)>) {
    match t {
        Ty::Named(tag, n) => {
            if !out.iter().any(|(a, b)| a == tag && b == n) {
                out.push((tag.clone(), n.clone()));
            }
        }
        Ty::Ptr { to, .. } | Ty::Array(_, to) | Ty::Cv(_, to) => tags(to, out),
        Ty::FnPtr(s) => {
            if let Some(r) = &s.ret {
                tags(r, out);
            }
            for p in &s.params {
                tags(p, out);
            }
        }
        _ => {}
    }
}

impl Func {
    /// (return class, parameter classes with `this` first): None where the ABI is not plain registers (a class
    /// by value either way, varargs) or more than 8 argument slots
    pub fn classes(&self) -> Option<(String, Vec<String>)> {
        if self.sig.varargs || self.thunk {
            return None;
        }
        let ret = match &self.sig.ret {
            None => "void".to_string(),
            Some(t) => class(t).to_string(),
        };
        if ret == "agg" {
            return None;
        }
        let mut ps = Vec::new();
        if self.member {
            ps.push("ptr".to_string());
        }
        for p in &self.sig.params {
            let c = class(p);
            if c == "agg" || c == "void" {
                return None;
            }
            ps.push(c.to_string());
        }
        if ps.len() > 8 {
            return None;
        }
        Some((ret, ps))
    }

    /// a C declaration of `fname` with this signature (`this` explicit), and the tags it names
    pub fn c_prototype(&self, fname: &str) -> (String, Vec<(Tag, String)>) {
        let mut tg = Vec::new();
        let mut ps: Vec<String> = Vec::new();
        if self.member {
            let cls = self.scope.clone();
            // the class's own tag where the signature names it (class X), else struct
            let mut seen = Vec::new();
            for p in self.sig.params.iter().chain(self.sig.ret.iter()) {
                tags(p, &mut seen);
            }
            let tag = seen.iter().find(|(_, n)| *n == cls).map_or(Tag::Struct, |(t, _)| t.clone());
            let t = Ty::Ptr {
                reference: false,
                konst: self.const_this,
                to: Box::new(Ty::Named(tag, cls.clone())),
                cv: false,
            };
            if !cls.is_empty() {
                tags(&t, &mut tg);
            }
            ps.push(render(&t, "this_"));
        }
        for p in &self.sig.params {
            tags(p, &mut tg);
            ps.push(render(p, ""));
        }
        if self.sig.varargs {
            ps.push("...".into());
        }
        let list = if ps.is_empty() { "void".to_string() } else { ps.join(", ") };
        let ret = match &self.sig.ret {
            None => "void".to_string(),
            Some(r) => {
                tags(r, &mut tg);
                render(r, "")
            }
        };
        (format!("{ret} {fname}({list})"), tg)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(m: &str) -> Func {
        match parse(m).unwrap().unwrap() {
            Symbol::Func(f) => f,
            s => panic!("{s:?}"),
        }
    }

    #[test]
    fn basics() {
        let a = f("?prop_should_refresh_status@@YA_NPAUprop_ref_datum@@@Z");
        assert_eq!(a.classes().unwrap(), ("u8".into(), vec!["ptr".into()]));
        let b = f("?isOk@hkQsTransform@@QBA?AVhkBool@@XZ");
        assert!(b.member && b.const_this && b.classes().is_none());
        let c = f("?png_set_read_fn@D3DX@@YAXPAUpng_struct_def@1@PAXP6AX0PAEI@Z@Z");
        assert_eq!(c.classes().unwrap().1.len(), 3);
        let d = f("?AlignTextureDimensions@D3D@@YAKPAK00KKKH@Z");
        assert_eq!(d.classes().unwrap().1, vec!["ptr", "ptr", "ptr", "u32", "u32", "u32", "i32"]);
        let e = f("?actor_visibility_at_point@@YAFJPAUactor_position_data@@PBTreal_point3d@@1F_N2PA_N@Z");
        assert_eq!(e.classes().unwrap(), ("i16".into(), vec!["i32", "ptr", "ptr", "ptr", "i16", "u8", "u8", "ptr"].into_iter().map(String::from).collect()));
        let g = f("?user_interface_global_string_get@@YA_NJPAV?$c_static_wchar_string@$0EAA@@@@Z");
        assert_eq!(g.classes().unwrap().1, vec!["i32", "ptr"]);
        let h = f("??1hkWorldObject@@MAA@XZ");
        assert!(h.member && h.is_virtual && h.classes().unwrap().0 == "void");
        let k = f("?game_difficulty_get_value_by_difficulty@@YAMFF@Z");
        assert_eq!(k.classes().unwrap(), ("f32".into(), vec!["i16".into(), "i16".into()]));
    }
}
