//! Interned strings: the Python lifter's registers ("r3", "f1", "cr0", "s84", ...), expression kinds and types are
//! short strings compared and hashed constantly; here each is a `Sym` (a u32) with its text kept once. The table is
//! shared by every thread (a batch lifts on all of them); each thread keeps its own cache of lookups in front.

use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;
use std::sync::{OnceLock, RwLock};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Sym(u32);

struct Table {
    ids: HashMap<&'static str, Sym>,
    names: Vec<&'static str>,
}

fn table() -> &'static RwLock<Table> {
    static T: OnceLock<RwLock<Table>> = OnceLock::new();
    T.get_or_init(|| RwLock::new(Table { ids: HashMap::new(), names: Vec::new() }))
}

thread_local! {
    static CACHE: RefCell<HashMap<String, Sym>> = RefCell::new(HashMap::new());
    static NAMES: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
}

impl Sym {
    pub fn new(s: &str) -> Sym {
        if let Some(id) = CACHE.with(|c| c.borrow().get(s).copied()) {
            return id;
        }
        let id = {
            let t = table().read().unwrap();
            t.ids.get(s).copied()
        };
        let id = id.unwrap_or_else(|| {
            let mut t = table().write().unwrap();
            if let Some(&id) = t.ids.get(s) {
                return id;
            }
            let leaked: &'static str = Box::leak(s.to_owned().into_boxed_str());
            let id = Sym(t.names.len() as u32);
            t.names.push(leaked);
            t.ids.insert(leaked, id);
            id
        });
        CACHE.with(|c| c.borrow_mut().insert(s.to_owned(), id));
        id
    }

    pub fn as_str(self) -> &'static str {
        let i = self.0 as usize;
        if let Some(s) = NAMES.with(|n| n.borrow().get(i).copied()) {
            return s;
        }
        let t = table().read().unwrap();
        NAMES.with(|n| {
            let mut n = n.borrow_mut();
            let have = n.len();
            n.extend_from_slice(&t.names[have..]);
        });
        t.names[i]
    }
}

impl fmt::Debug for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Display for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// `sym!("r3")`: the interned symbol of a literal (looked up once per call site and thread).
#[macro_export]
macro_rules! sym {
    ($s:expr) => {{
        thread_local! { static S: $crate::sym::Sym = $crate::sym::Sym::new($s); }
        S.with(|s| *s)
    }};
}
