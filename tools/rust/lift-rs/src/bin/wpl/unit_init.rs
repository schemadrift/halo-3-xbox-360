//! Native C++ dynamic initializer (`.text$yc` / `.text$yd`) extraction and retail `.CRT` address derivation.

use lift_rs::tools::shell::coff::{
    read_coff, remove_numbered, rename_section, section_comdat_info, u32be, u32le, CODE, REMOVE,
};
use lift_rs::tools::shell::BASE;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CrtEntry {
    pub e_rva: i64,
    pub e_size: i64,
    pub f_rva: Option<i64>,
    pub f_size: Option<i64>,
    pub e_data_rvas: BTreeSet<i64>,
    pub f_data_rvas: BTreeSet<i64>,
    pub all_data_rvas: BTreeSet<i64>,
}

pub(super) struct ExtractedUnitInit {
    pub object_bytes: Vec<u8>,
    /// `(rva, "__wpl_init_<rva:x>", byte_size)`
    pub placed: Vec<(i64, String, i64)>,
    pub strings: Vec<(String, i64, i64)>,
    pub rel_absolutes: Vec<(String, i64)>,
}

/// Locate retail's `.CRT$XCC` + `.CRT$XCU` pointer table inside `.data` (or `.rdata`) between zero sentinels `__xc_a` and `__xc_z`.
pub(super) fn find_retail_crt_table(pe: &[u8], sec_va: i64, code_lo: i64, code_hi: i64) -> Option<i64> {
    let check_at = |zero_rva: i64| -> Option<i64> {
        let z = usize::try_from(zero_rva).ok()?;
        if z + 8 > pe.len() || u32be(pe, z) != 0 {
            return None;
        }
        let start = z + 4;
        let mut cur = start;
        let mut count = 0usize;
        while cur + 4 <= pe.len() {
            let va = u32be(pe, cur) as i64;
            if va == 0 {
                return (count >= 4).then_some(start as i64);
            }
            let rva = va - BASE;
            if rva < code_lo || rva >= code_hi || rva % 4 != 0 {
                return None;
            }
            count += 1;
            cur += 4;
        }
        None
    };
    if let Some(found) = check_at(sec_va + 0x10) {
        return Some(found);
    }
    let scan_end = (sec_va + 0x400).min(pe.len() as i64 - 8);
    let mut off = sec_va.max(0);
    while off <= scan_end {
        if let Some(found) = check_at(off) {
            return Some(found);
        }
        off += 4;
    }
    None
}

fn fn_size_in_pe(pe: &[u8], rva: i64, extents: &HashMap<i64, i64>) -> i64 {
    if let Some(&sz) = extents.get(&rva).filter(|&&s| s > 0) {
        return sz;
    }
    let Ok(start) = usize::try_from(rva) else { return 0 };
    let max_bytes = 4096usize.min(pe.len().saturating_sub(start));
    let mut max_local = rva;
    let mut off = 0usize;
    while off + 4 <= max_bytes {
        let cur_rva = rva + off as i64;
        let w = u32be(pe, start + off);
        let op = w >> 26;
        if op == 16 && (w & 2) == 0 {
            let bd = ((((w & 0xfffc) as i16) as i32) as i64) + cur_rva;
            if bd > max_local && bd < rva + max_bytes as i64 {
                max_local = bd;
            }
        } else if op == 18 && (w & 3) == 0 {
            let li = (((w & 0x03ff_fffc) as i32) << 6) >> 6;
            let target = cur_rva + li as i64;
            if target > cur_rva && target < rva + 256 {
                max_local = max_local.max(target);
            } else if cur_rva >= max_local {
                return (off + 4) as i64;
            }
        } else if w == 0x4e80_0020 && cur_rva >= max_local {
            return (off + 4) as i64;
        }
        off += 4;
    }
    0
}

/// Decode a PowerPC function's formed 32-bit addresses (`lis` + `addi`/`ori`/load/store D-form) and direct branches `(target_rva, r3_va)`.
fn decode_fn_refs(pe: &[u8], rva: i64, size: i64, data_lo: i64, bss_hi: i64) -> (BTreeSet<i64>, Vec<(i64, Option<i64>)>) {
    let mut data_rvas = BTreeSet::new();
    let mut branches = Vec::new();
    let Ok(start) = usize::try_from(rva) else { return (data_rvas, branches) };
    let Ok(len) = usize::try_from(size) else { return (data_rvas, branches) };
    if start + len > pe.len() {
        return (data_rvas, branches);
    }
    let mut hi_reg: [Option<i64>; 32] = [None; 32];
    let mut val_reg: [Option<i64>; 32] = [None; 32];
    let mut record_va = |va: i64| {
        let drva = va - BASE;
        if data_lo <= drva && drva < bss_hi {
            data_rvas.insert(drva);
        }
    };
    for k in 0..(len / 4) {
        let inst_rva = rva + 4 * k as i64;
        let w = u32be(pe, start + 4 * k);
        let op = w >> 26;
        let rt = ((w >> 21) & 31) as usize;
        let ra = ((w >> 16) & 31) as usize;
        if op == 15 && ra == 0 {
            let simm = (w & 0xffff) as i16 as i64;
            hi_reg[rt] = Some(simm << 16);
            val_reg[rt] = None;
        } else if op == 14 {
            if ra != 0 {
                if let Some(ha) = hi_reg[ra] {
                    let simm = (w & 0xffff) as i16 as i64;
                    let va = ((ha + simm) as u32) as i64;
                    record_va(va);
                    val_reg[rt] = Some(va);
                    hi_reg[rt] = None;
                } else {
                    hi_reg[rt] = None;
                    val_reg[rt] = None;
                }
            } else {
                hi_reg[rt] = None;
                val_reg[rt] = None;
            }
        } else if op == 24 {
            let uimm = (w & 0xffff) as i64;
            if !(uimm == 0 && ra == rt) {
                if let Some(hs) = hi_reg[rt] {
                    let va = ((hs | uimm) as u32) as i64;
                    record_va(va);
                    val_reg[ra] = Some(va);
                    hi_reg[ra] = None;
                } else {
                    hi_reg[ra] = None;
                    val_reg[ra] = None;
                }
            }
        } else if (32..=55).contains(&op) {
            if ra != 0 {
                if let Some(ha) = hi_reg[ra] {
                    let simm = (w & 0xffff) as i16 as i64;
                    let va = ((ha + simm) as u32) as i64;
                    record_va(va);
                }
            }
            let is_gpr_load = matches!(op, 32..=35 | 40..=43);
            let is_lmw = op == 46;
            let is_update = matches!(op, 33 | 35 | 37 | 39 | 41 | 43 | 45 | 47 | 49 | 51 | 53 | 55);
            if is_gpr_load {
                hi_reg[rt] = None;
                val_reg[rt] = None;
            } else if is_lmw {
                for r in rt..32 {
                    hi_reg[r] = None;
                    val_reg[r] = None;
                }
            }
            if is_update && ra != 0 {
                hi_reg[ra] = None;
                val_reg[ra] = None;
            }
        } else if op == 18 && (w & 2) == 0 {
            let disp = (((w & 0x03ff_fffc) as i32) << 6) >> 6;
            let target = inst_rva + disp as i64;
            branches.push((target, val_reg[3]));
            if (w & 1) != 0 {
                for v in [0usize, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] {
                    hi_reg[v] = None;
                    val_reg[v] = None;
                }
            }
        } else if op == 19 {
            if (w & 1) != 0 {
                for v in [0usize, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] {
                    hi_reg[v] = None;
                    val_reg[v] = None;
                }
            }
        } else if matches!(op, 4 | 5 | 6 | 10 | 11 | 16 | 59 | 63) {
            // VMX / VMX128 / FP arithmetic / compare / conditional branch: GPRs preserved.
        } else if matches!(op, 20 | 21 | 23 | 25..=29) {
            hi_reg[ra] = None;
            val_reg[ra] = None;
        } else if op == 31 {
            let xo = (w >> 1) & 0x3ff;
            let rb = ((w >> 11) & 31) as usize;
            let is_ux = matches!(xo, 55 | 87 | 119 | 183 | 247 | 311 | 375 | 439 | 567 | 631 | 695 | 759);
            if xo == 444 && rt == rb {
                hi_reg[ra] = hi_reg[rt];
                val_reg[ra] = val_reg[rt];
            } else if matches!(xo, 24 | 28 | 60 | 124 | 284 | 316 | 412 | 444 | 476 | 536 | 792 | 824 | 922 | 954) {
                hi_reg[ra] = None;
                val_reg[ra] = None;
            } else if matches!(
                xo,
                0 | 32 | 71 | 103 | 151 | 199 | 215 | 231 | 246 | 278 | 359 | 407 | 487 | 535 | 567 | 599 | 631 | 663 | 695 | 727 | 759 | 1014
            ) {
                // X-form compare / store / FP load-store / VMX / cache hint: rt is not a GPR destination.
            } else {
                hi_reg[rt] = None;
                val_reg[rt] = None;
            }
            if is_ux && ra != 0 {
                hi_reg[ra] = None;
                val_reg[ra] = None;
            }
        } else {
            hi_reg[rt] = None;
            val_reg[rt] = None;
        }
    }
    (data_rvas, branches)
}

pub(super) fn scan_crt_entries(
    pe: &[u8],
    crt_table_rva: i64,
    code_lo: i64,
    code_hi: i64,
    data_lo: i64,
    bss_hi: i64,
    atexit_rva: Option<i64>,
    extents: &HashMap<i64, i64>,
) -> Vec<CrtEntry> {
    let Ok(mut cur) = usize::try_from(crt_table_rva) else { return Vec::new() };
    let mut e_rvas = Vec::new();
    while cur + 4 <= pe.len() {
        let va = u32be(pe, cur) as i64;
        if va == 0 {
            break;
        }
        let rva = va - BASE;
        if rva < code_lo || rva >= code_hi {
            break;
        }
        e_rvas.push(rva);
        cur += 4;
    }
    let decoded_e: Vec<(i64, i64, BTreeSet<i64>, Vec<(i64, Option<i64>)>)> = e_rvas
        .iter()
        .map(|&e_rva| {
            let sz = fn_size_in_pe(pe, e_rva, extents);
            let (d, b) = decode_fn_refs(pe, e_rva, sz, data_lo, bss_hi);
            (e_rva, sz, d, b)
        })
        .collect();

    let resolved_atexit = atexit_rva.or_else(|| {
        let mut counts: HashMap<i64, usize> = HashMap::new();
        for (_, _, _, branches) in &decoded_e {
            for &(target, r3_opt) in branches {
                if let Some(r3_va) = r3_opt {
                    let r3_rva = r3_va - BASE;
                    if code_lo <= r3_rva && r3_rva < code_hi && target != r3_rva {
                        *counts.entry(target).or_default() += 1;
                    }
                }
            }
        }
        counts.into_iter().max_by_key(|&(_, c)| c).map(|(t, _)| t)
    });

    decoded_e
        .into_iter()
        .map(|(e_rva, e_size, e_data_rvas, branches)| {
            let f_rva = resolved_atexit.and_then(|ax| {
                branches.iter().rev().find_map(|&(target, r3_opt)| {
                    if target != ax {
                        return None;
                    }
                    let fr = r3_opt? - BASE;
                    (code_lo <= fr && fr < code_hi).then_some(fr)
                })
            });
            let f_size = f_rva.map(|fr| fn_size_in_pe(pe, fr, extents));
            let f_data_rvas = f_rva
                .zip(f_size)
                .map(|(fr, fsz)| decode_fn_refs(pe, fr, fsz, data_lo, bss_hi).0)
                .unwrap_or_default();
            let all_data_rvas: BTreeSet<i64> = e_data_rvas.union(&f_data_rvas).copied().collect();
            CrtEntry {
                e_rva,
                e_size,
                f_rva,
                f_size,
                e_data_rvas,
                f_data_rvas,
                all_data_rvas,
            }
        })
        .collect()
}

/// Parse `??__E<core>@@...` or `??__F<core>@@...`, returning `(core, is_f)`.
pub(super) fn parse_init_symbol(sym_name: &str) -> Option<(&str, bool)> {
    let (rest, is_f) = if let Some(r) = sym_name.strip_prefix("??__E") {
        (r, false)
    } else if let Some(r) = sym_name.strip_prefix("??__F") {
        (r, true)
    } else {
        return None;
    };
    let core = rest
        .strip_suffix("@@YAXXZ")
        .or_else(|| rest.rsplit_once("@@").map(|(c, _)| c))?;
    (!core.is_empty()).then_some((core, is_f))
}

/// True if `raw_op` defines a `??__E` dynamic initializer for `sym_name` (or its `plain_ident`).
pub(super) fn symbol_has_dynamic_init(init_cores: &HashSet<String>, sym_name: &str, plain_ident: Option<&str>) -> bool {
    if init_cores.contains(sym_name) {
        return true;
    }
    plain_ident.is_some_and(|id| init_cores.contains(id))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn extract_unit_inits<FStr, FReal, FCode>(
    source: &str,
    ostem: &str,
    stem: &str,
    raw_bytes: &[u8],
    crt_entries: &[CrtEntry],
    code_lo: i64,
    code_hi: i64,
    data_lo: i64,
    dirs: &[(String, i64)],
    extents: &HashMap<i64, i64>,
    placed_data_syms: &HashMap<String, i64>,
    owner_data_rva: &HashMap<(String, String), i64>,
    data_names: &HashMap<String, i64>,
    owners_of_sym: &HashMap<String, HashSet<String>>,
    multi_unit_rdata: Option<&Vec<(i64, i64)>>,
    resolve_string: FStr,
    resolve_real: FReal,
    is_resolvable_sym: FCode,
) -> Result<Option<ExtractedUnitInit>, String>
where
    FStr: Fn(&str, &[u8]) -> Option<(i64, i64)>,
    FReal: Fn(&str, Option<&BTreeSet<i64>>) -> Option<i64>,
    FCode: Fn(&str) -> bool,
{
    let parsed = read_coff(raw_bytes);
    let init_secs: BTreeSet<usize> = parsed
        .sections
        .iter()
        .filter(|(_, sec)| {
            sec.flags & REMOVE == 0
                && sec.flags & CODE != 0
                && (sec.name == ".text$yc" || sec.name == ".text$yd")
        })
        .map(|(&n, _)| n)
        .collect();
    if init_secs.is_empty() {
        return Ok(None);
    }

    fn plain_data_id(sym: &str) -> Option<&str> {
        if !sym.starts_with('?') {
            return (!sym.is_empty() && !sym.starts_with('.') && !sym.starts_with('$')).then_some(sym);
        }
        sym.strip_prefix('?')
            .and_then(|r| r.split_once("@@3").or_else(|| r.split_once("@@4")))
            .map(|(n, _)| n)
            .filter(|n| !n.is_empty() && !n.contains('@') && !n.starts_with('?'))
    }

    let is_non_code = |rva: i64| !(rva >= code_lo && rva < code_hi);
    let lookup_sym_rva = |gname: &str| -> Option<i64> {
        if let Some(&rva) = placed_data_syms.get(gname).filter(|&&r| is_non_code(r)) {
            return Some(rva);
        }
        if gname.starts_with("??_7") {
            if let Some(&rva) = data_names.get(gname).filter(|&&r| is_non_code(r)) {
                return Some(rva);
            }
        }
        let pid = plain_data_id(gname);
        if let Some(&(_, da)) = dirs
            .iter()
            .find(|(dn, da)| is_non_code(*da) && (dn == gname || pid.is_some_and(|id| dn == id)))
        {
            return Some(da);
        }
        if let Some(&rva) = owner_data_rva.get(&(stem.to_string(), gname.to_string())).filter(|&&r| is_non_code(r)) {
            return Some(rva);
        }
        if owners_of_sym
            .get(gname)
            .is_some_and(|st| st.contains(stem) || st.contains("headers"))
        {
            if let Some(&rva) = data_names.get(gname).filter(|&&r| is_non_code(r)) {
                return Some(rva);
            }
        }
        if let Some(hex) = gname.strip_prefix("DAT_8").or_else(|| gname.strip_prefix("PTR_DAT_8")) {
            if hex.len() == 7 {
                if let Ok(va) = i64::from_str_radix(&format!("8{hex}"), 16) {
                    let rva = va - BASE;
                    if is_non_code(rva) {
                        return Some(rva);
                    }
                }
            }
        }
        None
    };

    let resolve_core_rva = |core: &str| -> Option<i64> {
        if let Some(rva) = lookup_sym_rva(core) {
            return Some(rva);
        }
        if !core.starts_with('?') {
            let prefix = format!("?{core}@@");
            for sym in parsed.symbols.values() {
                if sym.kind == 0 && (sym.name == core || sym.name.starts_with(&prefix)) {
                    if let Some(rva) = lookup_sym_rva(&sym.name) {
                        return Some(rva);
                    }
                }
            }
        }
        None
    };

    // Collect ??__E and ??__F symbols in init_secs
    // External (storage == 2) function-local static destructors (`??__F<var>@?<scope>??<fn>...`)
    // are COMDAT functions referenced directly via `atexit` from their enclosing inline function,
    // not `.CRT$XCU` static initializers; let `/GL` + `/ORDER` place them directly under their real symbol.
    let mut e_syms: Vec<(usize, String, String)> = Vec::new(); // (sec_n, sym_name, core)
    let mut f_syms: Vec<(usize, String, String)> = Vec::new();
    for sym in parsed.symbols.values() {
        if sym.section <= 0 || sym.kind & 0x20 == 0 || !init_secs.contains(&(sym.section as usize)) {
            continue;
        }
        let Some((core, is_f)) = parse_init_symbol(&sym.name) else { continue };
        if is_f && sym.storage == 2 && core.contains("??") {
            continue;
        }
        if is_f {
            f_syms.push((sym.section as usize, sym.name.clone(), core.to_string()));
        } else {
            e_syms.push((sym.section as usize, sym.name.clone(), core.to_string()));
        }
    }
    if e_syms.is_empty() && f_syms.is_empty() {
        return Ok(None);
    }

    let f_cores: HashSet<&str> = f_syms.iter().map(|(_, _, c)| c.as_str()).collect();
    let mut matched_e_entry: HashMap<String, CrtEntry> = HashMap::new();
    let mut symbol_rvas: BTreeMap<String, (usize, i64, String, bool)> = BTreeMap::new(); // sym -> (sec_n, rva, core, pinned)
    let mut sec_rdata_rvas: HashMap<usize, BTreeSet<i64>> = HashMap::new();

    for (sec_n, sym_name, core) in &e_syms {
        if let Some(&(_, dir_rva)) = dirs.iter().find(|(dn, _)| dn == sym_name) {
            symbol_rvas.insert(sym_name.clone(), (*sec_n, dir_rva, core.clone(), true));
            if let Some(entry) = crt_entries.iter().find(|e| e.e_rva == dir_rva) {
                sec_rdata_rvas.insert(*sec_n, entry.e_data_rvas.iter().copied().filter(|&r| r < data_lo).collect());
                matched_e_entry.insert(core.clone(), entry.clone());
            }
            continue;
        }
        let Some(global_rva) = resolve_core_rva(core) else {
            return Err(format!(
                "{source}: dynamic initializer {sym_name} target '{core}' has no retail data address (add row to metadata/matching/data-owners.tsv)"
            ));
        };
        let has_f = f_cores.contains(core.as_str());
        let mut cands: Vec<&CrtEntry> = crt_entries
            .iter()
            .filter(|e| e.all_data_rvas.contains(&global_rva))
            .collect();
        if cands.len() > 1 {
            let f_filtered: Vec<&CrtEntry> = cands.iter().copied().filter(|e| e.f_rva.is_some() == has_f).collect();
            if !f_filtered.is_empty() {
                cands = f_filtered;
            }
        }
        if cands.len() > 1 {
            let sec = &parsed.sections[sec_n];
            let sec_sz = sec.data.len() as i64;
            let sz_filtered: Vec<&CrtEntry> = cands.iter().copied().filter(|e| e.e_size == sec_sz).collect();
            if !sz_filtered.is_empty() {
                cands = sz_filtered;
            }
        }
        if cands.len() > 1 {
            let sec = &parsed.sections[sec_n];
            let sec_data_rvas: BTreeSet<i64> = sec
                .relocations
                .iter()
                .filter_map(|&(_, sidx, rtyp)| {
                    if rtyp == 0x12 {
                        return None;
                    }
                    let rsym = parsed.symbols.get(&(sidx as usize))?;
                    lookup_sym_rva(&rsym.name)
                })
                .collect();
            let sec_data_ge_lo: BTreeSet<i64> = sec_data_rvas.iter().copied().filter(|&r| r >= data_lo).collect();
            let exact_filtered: Vec<&CrtEntry> = cands
                .iter()
                .copied()
                .filter(|e| {
                    sec_data_rvas.iter().all(|r| e.all_data_rvas.contains(r))
                        && e.all_data_rvas.iter().copied().filter(|&r| r >= data_lo).collect::<BTreeSet<_>>() == sec_data_ge_lo
                })
                .collect();
            if !exact_filtered.is_empty() {
                cands = exact_filtered;
            } else {
                let subset_filtered: Vec<&CrtEntry> = cands
                    .iter()
                    .copied()
                    .filter(|e| sec_data_rvas.iter().all(|r| e.all_data_rvas.contains(r)))
                    .collect();
                if !subset_filtered.is_empty() {
                    cands = subset_filtered;
                }
            }
            if cands.len() > 1 {
                let real_syms: Vec<&str> = sec
                    .relocations
                    .iter()
                    .filter_map(|&(_, sidx, rtyp)| {
                        if rtyp == 0x12 {
                            return None;
                        }
                        let rsym = parsed.symbols.get(&(sidx as usize))?;
                        (rsym.name.starts_with("__real@") && rsym.value == 0).then_some(rsym.name.as_str())
                    })
                    .collect();
                if !real_syms.is_empty() {
                    let real_filtered: Vec<&CrtEntry> = cands
                        .iter()
                        .copied()
                        .filter(|e| {
                            let er: BTreeSet<i64> = e.e_data_rvas.iter().copied().filter(|&r| r < data_lo).collect();
                            real_syms.iter().all(|rn| resolve_real(rn, Some(&er)).is_some())
                        })
                        .collect();
                    if !real_filtered.is_empty() {
                        cands = real_filtered;
                    }
                }
            }
        }
        if cands.len() != 1 {
            let list: Vec<String> = cands.iter().map(|e| format!("{:#x}", e.e_rva + BASE)).collect();
            return Err(format!(
                "{source}: dynamic initializer {sym_name} (global {:#x}) matched {} retail .CRT entries {:?}; disambiguate with // @address",
                global_rva + BASE,
                cands.len(),
                list
            ));
        }
        let chosen = cands[0];
        sec_rdata_rvas.insert(*sec_n, chosen.e_data_rvas.iter().copied().filter(|&r| r < data_lo).collect());
        symbol_rvas.insert(sym_name.clone(), (*sec_n, chosen.e_rva, core.clone(), false));
        matched_e_entry.insert(core.clone(), chosen.clone());
    }

    for (sec_n, sym_name, core) in &f_syms {
        if let Some(&(_, dir_rva)) = dirs.iter().find(|(dn, _)| dn == sym_name) {
            symbol_rvas.insert(sym_name.clone(), (*sec_n, dir_rva, core.clone(), true));
            if let Some(entry) = crt_entries.iter().find(|e| e.f_rva == Some(dir_rva)) {
                sec_rdata_rvas.insert(*sec_n, entry.f_data_rvas.iter().copied().filter(|&r| r < data_lo).collect());
            }
            continue;
        }
        if let Some(entry) = matched_e_entry.get(core) {
            if let Some(frva) = entry.f_rva {
                sec_rdata_rvas.insert(*sec_n, entry.f_data_rvas.iter().copied().filter(|&r| r < data_lo).collect());
                symbol_rvas.insert(sym_name.clone(), (*sec_n, frva, core.clone(), false));
                continue;
            }
        }
        let Some(global_rva) = resolve_core_rva(core) else {
            return Err(format!(
                "{source}: dynamic destructor {sym_name} target '{core}' has no retail data address"
            ));
        };
        let cands: Vec<&CrtEntry> = crt_entries
            .iter()
            .filter(|e| e.f_data_rvas.contains(&global_rva) && e.f_rva.is_some())
            .collect();
        if cands.len() != 1 {
            return Err(format!(
                "{source}: dynamic destructor {sym_name} (global {:#x}) matched {} retail atexit entries",
                global_rva + BASE,
                cands.len()
            ));
        }
        sec_rdata_rvas.insert(*sec_n, cands[0].f_data_rvas.iter().copied().filter(|&r| r < data_lo).collect());
        symbol_rvas.insert(sym_name.clone(), (*sec_n, cands[0].f_rva.unwrap(), core.clone(), false));
    }

    let mut resolved_vt_by_name: HashMap<String, i64> = HashMap::new();
    loop {
        let mut progress = false;
        for (&sec_n, base_rvas) in &sec_rdata_rvas {
            if base_rvas.is_empty() {
                continue;
            }
            let Some(sec) = parsed.sections.get(&sec_n) else { continue };
            let mut known_rdata: BTreeSet<i64> = BTreeSet::new();
            let mut real_syms: BTreeSet<&str> = BTreeSet::new();
            let mut unresolved_vt: BTreeSet<&str> = BTreeSet::new();
            let mut has_other_unknown_rdata = false;
            for &(_, sidx, rtyp) in &sec.relocations {
                if rtyp == 0x12 {
                    continue;
                }
                let Some(rsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
                if rsym.name.starts_with("__real@") && rsym.value == 0 {
                    real_syms.insert(&rsym.name);
                    continue;
                }
                if let Some(rva) = lookup_sym_rva(&rsym.name)
                    .or_else(|| resolved_vt_by_name.get(&rsym.name).copied())
                    .or_else(|| (rsym.section <= 0).then(|| data_names.get(&rsym.name).copied().filter(|&r| is_non_code(r))).flatten())
                {
                    if rva < data_lo {
                        known_rdata.insert(rva);
                    }
                    continue;
                }
                if rsym.name.starts_with("??_C@") && rsym.section > 0 && rsym.value == 0 {
                    if let Some(rsec) = parsed.sections.get(&(rsym.section as usize)) {
                        if let Some((home, _)) = resolve_string(&rsym.name, &rsec.data) {
                            known_rdata.insert(home);
                            continue;
                        }
                    }
                }
                if rsym.name.starts_with("??_7") && rsym.value == 0 {
                    unresolved_vt.insert(&rsym.name);
                    continue;
                }
                if placed_data_syms.get(&rsym.name).is_some_and(|&r| r >= data_lo) {
                    continue;
                }
                if rsym.section > 0 {
                    if let Some(rsec) = parsed.sections.get(&(rsym.section as usize)) {
                        if rsec.flags & CODE == 0 {
                            has_other_unknown_rdata = true;
                        }
                    }
                }
            }
            if has_other_unknown_rdata || unresolved_vt.len() != 1 {
                continue;
            }
            let mut rem: BTreeSet<i64> = base_rvas.difference(&known_rdata).copied().collect();
            let mut real_ok = true;
            for rn in real_syms {
                if let Some(rrva) = resolve_real(rn, Some(&rem)) {
                    rem.remove(&rrva);
                } else if resolve_real(rn, Some(base_rvas)).is_none() {
                    real_ok = false;
                    break;
                }
            }
            if real_ok && rem.len() == 1 {
                let vt_name = (*unresolved_vt.iter().next().unwrap()).to_string();
                let vt_rva = *rem.iter().next().unwrap();
                if !resolved_vt_by_name.contains_key(&vt_name) {
                    resolved_vt_by_name.insert(vt_name, vt_rva);
                    progress = true;
                }
            }
        }
        if !progress {
            break;
        }
    }

    let comdat_info = section_comdat_info(raw_bytes);
    {
        let mut by_core: BTreeMap<String, (bool, BTreeSet<usize>)> = BTreeMap::new();
        for &(sec_n, _, ref core, pinned) in symbol_rvas.values() {
            let entry = by_core.entry(core.clone()).or_insert_with(|| (false, BTreeSet::new()));
            entry.0 |= pinned;
            entry.1.insert(sec_n);
        }
        let mut drop_cores: HashSet<String> = HashSet::new();
        for (core, (pinned, mut group_secs)) in by_core {
            if pinned {
                continue;
            }
            if let Some(entry) = matched_e_entry.get(&core) {
                let has_f_sym = symbol_rvas
                    .iter()
                    .any(|(sn, (_, _, c, _))| c == &core && sn.starts_with("??__F"));
                if has_f_sym != entry.f_rva.is_some() {
                    eprintln!(
                        "unit_init: {source}: skipping unready initializer for '{core}' (atexit partner {} != retail {})",
                        has_f_sym,
                        entry.f_rva.is_some()
                    );
                    drop_cores.insert(core);
                    continue;
                }
            }
            let mut size_mismatch = false;
            for (sn, &(sec_n, rva, ref c, _)) in &symbol_rvas {
                if c != &core {
                    continue;
                }
                let exp_sz = matched_e_entry
                    .get(&core)
                    .and_then(|ent| if sn.starts_with("??__F") { ent.f_size } else { Some(ent.e_size) })
                    .unwrap_or_else(|| extents.get(&rva).copied().unwrap_or(0));
                let got_sz = parsed.sections.get(&sec_n).map(|s| s.data.len() as i64).unwrap_or(0);
                if exp_sz > 0 && got_sz != exp_sz {
                    eprintln!(
                        "unit_init: {source}: skipping unready initializer '{sn}' for '{core}' (compiled {got_sz} B != retail {exp_sz} B)"
                    );
                    size_mismatch = true;
                    break;
                }
            }
            if size_mismatch {
                drop_cores.insert(core);
                continue;
            }
            loop {
                let mut added = false;
                for (&sec_n, &(_, assoc)) in &comdat_info {
                    if assoc > 0 && group_secs.contains(&(assoc as usize)) && !group_secs.contains(&sec_n) {
                        group_secs.insert(sec_n);
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
            let mut visited_secs = group_secs.clone();
            let mut queue: Vec<usize> = group_secs.iter().copied().collect();
            let mut unresolved: Option<String> = None;
            while let Some(csec) = queue.pop() {
                let Some(sec) = parsed.sections.get(&csec) else { continue };
                for &(_, sidx, rtyp) in &sec.relocations {
                    if rtyp == 0x12 {
                        continue;
                    }
                    let Some(rsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
                    if rsym.section > 0 && (group_secs.contains(&(rsym.section as usize)) || init_secs.contains(&(rsym.section as usize))) {
                        continue;
                    }
                    if placed_data_syms.contains_key(&rsym.name) || lookup_sym_rva(&rsym.name).is_some() {
                        continue;
                    }
                    if rsym.name.starts_with("??_7") && resolved_vt_by_name.contains_key(&rsym.name) {
                        continue;
                    }
                    if rsym.section <= 0 {
                        if !is_resolvable_sym(&rsym.name) {
                            unresolved = Some(rsym.name.clone());
                            break;
                        }
                        continue;
                    }
                    let rsec_n = rsym.section as usize;
                    let Some(rsec) = parsed.sections.get(&rsec_n) else { continue };
                    if !rsym.name.starts_with('.') && !rsym.name.starts_with('$') && rsym.value == 0 {
                        if rsym.name.starts_with("__real@") {
                            continue;
                        }
                        if rsym.name.starts_with("??_C@") && resolve_string(&rsym.name, &rsec.data).is_some() {
                            continue;
                        }
                    }
                    if rsec.flags & CODE != 0 {
                        if !is_resolvable_sym(&rsym.name) {
                            unresolved = Some(rsym.name.clone());
                            break;
                        }
                    } else if visited_secs.insert(rsec_n) {
                        queue.push(rsec_n);
                    }
                }
                if unresolved.is_some() {
                    break;
                }
            }
            if let Some(bad) = unresolved {
                eprintln!("unit_init: {source}: skipping unready initializer for '{core}' (unresolved '{bad}')");
                drop_cores.insert(core);
            }
        }
        if !drop_cores.is_empty() {
            symbol_rvas.retain(|_, (_, _, core, _)| !drop_cores.contains(core));
            if symbol_rvas.is_empty() {
                return Ok(None);
            }
        }
    }

    // Collect all kept sections + associative .pdata/.xdata COMDATs
    let mut all_keep: BTreeSet<usize> = symbol_rvas.values().map(|&(sec_n, _, _, _)| sec_n).collect();
    loop {
        let mut added = false;
        for (&sec_n, &(_, assoc)) in &comdat_info {
            if assoc > 0 && all_keep.contains(&(assoc as usize)) && !all_keep.contains(&sec_n) {
                all_keep.insert(sec_n);
                added = true;
            }
        }
        if !added {
            break;
        }
    }

    // Build per-sidx candidate .rdata RVA sets for __real@* symbols referenced by kept sections.
    let mut sidx_real_cands: HashMap<usize, BTreeSet<i64>> = HashMap::new();
    {
        let mut per_sidx_sets: HashMap<usize, Vec<BTreeSet<i64>>> = HashMap::new();
        for &ksec in &all_keep {
            let Some(base_rvas) = sec_rdata_rvas.get(&ksec) else { continue };
            let sec = &parsed.sections[&ksec];
            let mut non_real_rdata: BTreeSet<i64> = BTreeSet::new();
            for &(_, sidx, rtyp) in &sec.relocations {
                if rtyp == 0x12 {
                    continue;
                }
                let Some(rsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
                if rsym.name.starts_with("__real@") {
                    continue;
                }
                if let Some(rva) = lookup_sym_rva(&rsym.name)
                    .or_else(|| resolved_vt_by_name.get(&rsym.name).copied())
                    .or_else(|| (rsym.section <= 0).then(|| data_names.get(&rsym.name).copied().filter(|&r| is_non_code(r))).flatten())
                {
                    if rva < data_lo {
                        non_real_rdata.insert(rva);
                    }
                } else if rsym.name.starts_with("??_C@") && rsym.section > 0 && rsym.value == 0 {
                    if let Some(rsec) = parsed.sections.get(&(rsym.section as usize)) {
                        if let Some((home, _)) = resolve_string(&rsym.name, &rsec.data) {
                            non_real_rdata.insert(home);
                        }
                    }
                }
            }
            let filtered: BTreeSet<i64> = base_rvas.difference(&non_real_rdata).copied().collect();
            for &(_, sidx, rtyp) in &sec.relocations {
                if rtyp == 0x12 {
                    continue;
                }
                let Some(rsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
                if rsym.name.starts_with("__real@") && rsym.value == 0 {
                    per_sidx_sets.entry(sidx as usize).or_default().push(filtered.clone());
                }
            }
        }
        for (sidx, sets) in per_sidx_sets {
            let mut inter = sets[0].clone();
            let mut union = sets[0].clone();
            for s in &sets[1..] {
                inter = inter.intersection(s).copied().collect();
                union.extend(s.iter().copied());
            }
            sidx_real_cands.insert(sidx, if !inter.is_empty() { inter } else { union });
        }
    }

    let mut ext_indices: BTreeSet<usize> = BTreeSet::new();
    let mut extra_keep: BTreeSet<usize> = BTreeSet::new();
    let mut strings: Vec<(String, i64, i64)> = Vec::new();
    let mut rel_absolutes: Vec<(String, i64)> = Vec::new();
    let mut sym_renames: HashMap<String, String> = HashMap::new();

    for (orig_name, &(_, rva, _, _)) in &symbol_rvas {
        sym_renames.insert(orig_name.clone(), format!("__wpl_init_{rva:x}"));
    }

    for &ksec in &all_keep {
        let sec = &parsed.sections[&ksec];
        for &(_, sidx, rtyp) in &sec.relocations {
            if rtyp == 0x12 {
                continue;
            }
            let Some(rsym) = parsed.symbols.get(&(sidx as usize)) else { continue };
            if rsym.section > 0 && all_keep.contains(&(rsym.section as usize)) {
                continue;
            }
            if rsym.name.starts_with("__real@") && rsym.value == 0 {
                if let Some(irva) = resolve_real(&rsym.name, sidx_real_cands.get(&(sidx as usize))) {
                    let syn = format!("__wpl_ireal_{ostem}_{sidx}");
                    sym_renames.entry(rsym.name.clone()).or_insert_with(|| {
                        rel_absolutes.push((syn.clone(), irva + BASE));
                        syn
                    });
                } else {
                    let hex = &rsym.name["__real@".len()..];
                    sym_renames
                        .entry(rsym.name.clone())
                        .or_insert_with(|| format!("__wpl_real_{hex}"));
                }
                ext_indices.insert(sidx as usize);
                continue;
            }
            if rsym.section <= 0 {
                if rsym.name.starts_with("??_7") && rsym.value == 0 {
                    if let Some(irva) = lookup_sym_rva(&rsym.name).or_else(|| resolved_vt_by_name.get(&rsym.name).copied()) {
                        let syn = format!("__wpl_irel_{ostem}_{sidx}");
                        sym_renames.entry(rsym.name.clone()).or_insert_with(|| {
                            rel_absolutes.push((syn.clone(), irva + BASE));
                            syn
                        });
                    }
                }
                continue;
            }
            if placed_data_syms.contains_key(&rsym.name) {
                ext_indices.insert(sidx as usize);
            } else if let Some(blocks) = multi_unit_rdata.filter(|_| {
                !rsym.name.starts_with('.')
                    && !rsym.name.starts_with('$')
                    && parsed.sections.get(&(rsym.section as usize)).is_some_and(|rsec| rsec.name == ".rdata$u")
            }) {
                let off = rsym.value as i64;
                let mut cur_off = 0i64;
                let mut mapped_rva = None;
                for &(blo, bhi) in blocks {
                    let bsz = bhi - blo;
                    if off >= cur_off && off < cur_off + bsz {
                        mapped_rva = Some(blo + (off - cur_off));
                        break;
                    }
                    cur_off += bsz;
                }
                if let Some(target_rva) = mapped_rva {
                    rel_absolutes.push((rsym.name.clone(), target_rva + BASE));
                    ext_indices.insert(sidx as usize);
                } else {
                    extra_keep.insert(rsym.section as usize);
                }
            } else if !rsym.name.starts_with('.') && !rsym.name.starts_with('$') && rsym.name.starts_with("??_C@") && rsym.value == 0 {
                let rsec = &parsed.sections[&(rsym.section as usize)];
                if let Some((home, len)) = resolve_string(&rsym.name, &rsec.data) {
                    let syn = format!("__wpl_istr_{ostem}_{sidx}");
                    sym_renames.entry(rsym.name.clone()).or_insert_with(|| {
                        strings.push((syn.clone(), home, len));
                        syn
                    });
                    ext_indices.insert(sidx as usize);
                } else {
                    extra_keep.insert(rsym.section as usize);
                }
            } else if parsed
                .sections
                .get(&(rsym.section as usize))
                .is_some_and(|rsec| rsec.flags & CODE != 0)
                || rtyp == 0x06
                || rtyp == 0x07
            {
                ext_indices.insert(sidx as usize);
            } else if !rsym.name.starts_with('.') && !rsym.name.starts_with('$') {
                let vt_or_sym_rva = lookup_sym_rva(&rsym.name).or_else(|| {
                    if rsym.name.starts_with("??_7") {
                        resolved_vt_by_name.get(&rsym.name).copied()
                    } else {
                        None
                    }
                });
                if let Some(irva) = vt_or_sym_rva {
                    let syn = format!("__wpl_irel_{ostem}_{sidx}");
                    sym_renames.entry(rsym.name.clone()).or_insert_with(|| {
                        rel_absolutes.push((syn.clone(), irva + BASE));
                        syn
                    });
                    ext_indices.insert(sidx as usize);
                } else if rsym.value == 0 {
                    ext_indices.insert(sidx as usize);
                } else {
                    extra_keep.insert(rsym.section as usize);
                }
            } else {
                extra_keep.insert(rsym.section as usize);
            }
        }
    }

    let mut placed_out: Vec<(i64, String, i64)> = Vec::new();
    for (orig_name, &(sec_n, rva, _, _)) in &symbol_rvas {
        let sec_sz = parsed.sections[&sec_n].size as i64;
        let sz = extents.get(&rva).copied().unwrap_or(sec_sz);
        placed_out.push((rva, sym_renames[orig_name].clone(), sz));
    }
    placed_out.sort_by_key(|&(r, _, _)| r);

    let mut out_bytes = raw_bytes.to_vec();
    let table = u32le(&out_bytes, 8) as usize;
    if let Some(&comp_k) = parsed.symbols.iter().find(|(_, sym)| sym.name == "@comp.id").map(|(k, _)| k) {
        let o = table + 18 * comp_k;
        out_bytes[o + 8..o + 12].copy_from_slice(&((110u32 << 16) | 6130).to_le_bytes());
    }
    for idx in ext_indices {
        let o = table + 18 * idx;
        out_bytes[o + 8..o + 12].copy_from_slice(&0u32.to_le_bytes());
        out_bytes[o + 12..o + 14].copy_from_slice(&0i16.to_le_bytes());
        out_bytes[o + 16] = 2;
    }
    for &ksec in &all_keep {
        let sname = parsed.sections[&ksec].name.as_str();
        if sname == ".text$yc" || sname == ".text$yd" {
            out_bytes = rename_section(&out_bytes, ksec, ".text");
        }
    }
    for &esec in &extra_keep {
        let sname = parsed.sections[&esec].name.as_str();
        let new_nm = match sname {
            ".rdata" => Some(".wpld"),
            ".data" => Some(".wplw"),
            ".bss" => Some(".wplb"),
            _ => None,
        };
        if let Some(nn) = new_nm {
            out_bytes = rename_section(&out_bytes, esec, nn);
        }
    }
    let to_remove: Vec<usize> = (1..=parsed.sections.len())
        .filter(|n| !all_keep.contains(n) && !extra_keep.contains(n))
        .collect();
    out_bytes = remove_numbered(&out_bytes, &to_remove);
    {
        let opt = u16::from_le_bytes(out_bytes[16..18].try_into().unwrap()) as usize;
        for &sec_n in &to_remove {
            let o = 20 + opt + 40 * (sec_n - 1);
            out_bytes[o + 32..o + 34].copy_from_slice(&0u16.to_le_bytes());
        }
    }
    out_bytes = rename_symbols_external(&out_bytes, &sym_renames)?;
    scrub_unreferenced_externals(&mut out_bytes);

    Ok(Some(ExtractedUnitInit {
        object_bytes: out_bytes,
        placed: placed_out,
        strings,
        rel_absolutes,
    }))
}

/// Privatize unreferenced `section == 0` external symbols left over from removed `.text` sections
/// so `link.exe` does not treat them as native-COFF references that inhibit `/LTCG` constant-folding.
fn scrub_unreferenced_externals(object: &mut [u8]) {
    let parsed = read_coff(object);
    let mut live_reloc_syms: BTreeSet<usize> = parsed
        .sections
        .values()
        .filter(|sec| sec.flags & REMOVE == 0)
        .flat_map(|sec| sec.relocations.iter())
        .filter(|&&(_, _, rtyp)| rtyp != 0x12)
        .map(|&(_, sidx, _)| sidx as usize)
        .collect();
    let table = u32le(object, 8) as usize;
    let count = u32le(object, 12) as usize;
    let mut extra_live = Vec::new();
    for &idx in &live_reloc_syms {
        if idx + 1 < count {
            let o = table + 18 * idx;
            if object[o + 16] == 105 && object[o + 17] >= 1 {
                extra_live.push(u32le(object, o + 18) as usize);
            }
        }
    }
    live_reloc_syms.extend(extra_live);

    let mut i = 0;
    while i < count {
        let o = table + 18 * i;
        let sec = i16::from_le_bytes([object[o + 12], object[o + 13]]);
        let aux = object[o + 17] as usize;
        if sec == 0 && !live_reloc_syms.contains(&i) {
            for slot in 0..=aux {
                let so = table + 18 * (i + slot);
                object[so..so + 8].copy_from_slice(b".dead\0\0\0");
                object[so + 8..so + 12].copy_from_slice(&0u32.to_le_bytes());
                object[so + 12..so + 14].copy_from_slice(&(-1i16).to_le_bytes());
                object[so + 14..so + 16].copy_from_slice(&0u16.to_le_bytes());
                object[so + 16] = 3;
                object[so + 17] = 0;
            }
        }
        i += 1 + aux;
    }
}

fn rename_symbols_external(object: &[u8], renames: &HashMap<String, String>) -> Result<Vec<u8>, String> {
    if renames.is_empty() {
        return Ok(object.to_vec());
    }
    let parsed = read_coff(object);
    let table = u32le(object, 8) as usize;
    let count = u32le(object, 12) as usize;
    let strings_at = table + 18 * count;
    if strings_at + 4 > object.len() || strings_at + u32le(object, strings_at) as usize != object.len() {
        return Err("unit_init symbol and string tables do not end the object".into());
    }
    let mut bytes = object[..strings_at].to_vec();
    let mut strings = object[strings_at..].to_vec();
    for (&idx, sym) in &parsed.symbols {
        let Some(new_name) = renames.get(&sym.name) else { continue };
        let o = table + 18 * idx;
        if new_name.len() <= 8 {
            let mut field = new_name.as_bytes().to_vec();
            field.resize(8, 0);
            bytes[o..o + 8].copy_from_slice(&field);
        } else {
            bytes[o..o + 4].copy_from_slice(&0u32.to_le_bytes());
            bytes[o + 4..o + 8].copy_from_slice(&(strings.len() as u32).to_le_bytes());
            strings.extend_from_slice(new_name.as_bytes());
            strings.push(0);
        }
        bytes[o + 16] = 2;
    }
    let string_size = strings.len() as u32;
    strings[..4].copy_from_slice(&string_size.to_le_bytes());
    bytes.extend(strings);
    Ok(bytes)
}

/// Remove `.CRT$XC*`, `.text$yc`, `.text$yd` and their associative `.pdata`/`.xdata` sections from a native (`xdk6130`) object
/// whose initializers have already been extracted into `unit_init`.
pub(super) fn strip_native_crt_inits(object: &[u8]) -> Vec<u8> {
    let parsed = read_coff(object);
    let comdat_info = section_comdat_info(object);
    let keep_inline_local_dtor_secs: BTreeSet<usize> = parsed
        .symbols
        .values()
        .filter(|sym| {
            sym.section > 0
                && sym.storage == 2
                && sym.kind & 0x20 != 0
                && parse_init_symbol(&sym.name).is_some_and(|(core, is_f)| is_f && core.contains("??"))
        })
        .map(|sym| sym.section as usize)
        .collect();
    let mut drop_secs: BTreeSet<usize> = parsed
        .sections
        .iter()
        .filter(|(&n, sec)| {
            sec.flags & REMOVE == 0
                && !keep_inline_local_dtor_secs.contains(&n)
                && (sec.name.starts_with(".CRT$XC") || sec.name == ".text$yc" || sec.name == ".text$yd")
        })
        .map(|(&n, _)| n)
        .collect();
    if drop_secs.is_empty() {
        return object.to_vec();
    }
    loop {
        let mut added = false;
        for (&sec_n, &(_, assoc)) in &comdat_info {
            if assoc > 0 && drop_secs.contains(&(assoc as usize)) && !drop_secs.contains(&sec_n) {
                drop_secs.insert(sec_n);
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    let list: Vec<usize> = drop_secs.into_iter().collect();
    let mut out = remove_numbered(object, &list);
    let opt = u16::from_le_bytes(out[16..18].try_into().unwrap()) as usize;
    for &sec_n in &list {
        let o = 20 + opt + 40 * (sec_n - 1);
        out[o + 32..o + 34].copy_from_slice(&0u16.to_le_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use lift_rs::tools::shell::coff::{coff, Part, ADDR32, ALIGN_4, COMDAT, INITIALIZED};

    fn ppc_lis(rt: u32, simm: i16) -> u32 {
        (15 << 26) | (rt << 21) | ((simm as u16) as u32)
    }
    fn ppc_addi(rt: u32, ra: u32, simm: i16) -> u32 {
        (14 << 26) | (rt << 21) | (ra << 16) | ((simm as u16) as u32)
    }
    fn ppc_stw(rs: u32, ra: u32, simm: i16) -> u32 {
        (36 << 26) | (rs << 21) | (ra << 16) | ((simm as u16) as u32)
    }
    fn ppc_b(from_rva: i64, to_rva: i64, link: bool) -> u32 {
        let disp = ((to_rva - from_rva) as i32) & 0x03ff_fffc;
        (18 << 26) | (disp as u32) | u32::from(link)
    }
    fn put_words(buf: &mut [u8], rva: i64, words: &[u32]) {
        for (i, w) in words.iter().enumerate() {
            let o = rva as usize + 4 * i;
            buf[o..o + 4].copy_from_slice(&w.to_be_bytes());
        }
    }

    #[test]
    fn decodes_crt_atexit_vtable_reset_and_shared_table_entries() {
        let mut pe = vec![0u8; 0x9000];
        let code_lo = 0x1000i64;
        let code_hi = 0x3000i64;
        let rdata_va = 0x4000i64;
        let data_lo = 0x5000i64;
        let bss_hi = 0x8000i64;
        let atexit_rva = 0x1200i64;

        // Entry 1: allocator E (0x1400) -> b atexit(0x1800); F (0x1800) -> stw r11, 0x5120 (0x82005120)
        // 0x82001800 = (-0x7e00 << 16) + 0x1800
        put_words(
            &mut pe,
            0x1400,
            &[
                ppc_lis(3, -0x7e00),
                ppc_addi(3, 3, 0x1800),
                ppc_b(0x1408, atexit_rva, false),
            ],
        );
        put_words(
            &mut pe,
            0x1800,
            &[
                ppc_lis(11, -0x7e00),
                ppc_lis(10, -0x7e00),
                ppc_addi(11, 11, 0x4100),
                ppc_stw(11, 10, 0x5120),
                0x4e80_0020,
            ],
        );

        // Entries 2 & 3: shared table 0x82005200 + distinct curve objects 0x82006010 and 0x82006020
        put_words(
            &mut pe,
            0x1500,
            &[
                ppc_lis(4, -0x7e00),
                ppc_addi(4, 4, 0x5200),
                ppc_lis(3, -0x7e00),
                ppc_addi(3, 3, 0x6010),
                0x4e80_0020,
            ],
        );
        put_words(
            &mut pe,
            0x1520,
            &[
                ppc_lis(4, -0x7e00),
                ppc_addi(4, 4, 0x5200),
                ppc_lis(3, -0x7e00),
                ppc_addi(3, 3, 0x6020),
                0x4e80_0020,
            ],
        );
        // Dummy extra entries so find_retail_crt_table sees >= 4 entries
        put_words(&mut pe, 0x1540, &[0x4e80_0020]);

        put_words(
            &mut pe,
            rdata_va + 0x10,
            &[
                0,
                (BASE + 0x1400) as u32,
                (BASE + 0x1500) as u32,
                (BASE + 0x1520) as u32,
                (BASE + 0x1540) as u32,
                0,
            ],
        );

        let table_rva = find_retail_crt_table(&pe, rdata_va, code_lo, code_hi).unwrap();
        assert_eq!(table_rva, rdata_va + 0x14);
        let entries = scan_crt_entries(&pe, table_rva, code_lo, code_hi, data_lo, bss_hi, None, &HashMap::new());
        assert_eq!(entries.len(), 4);
        assert_eq!(entries[0].e_rva, 0x1400);
        assert_eq!(entries[0].f_rva, Some(0x1800));
        assert!(entries[0].all_data_rvas.contains(&0x5120));
        assert_eq!(entries[1].all_data_rvas, BTreeSet::from([0x5200, 0x6010]));
        assert_eq!(entries[2].all_data_rvas, BTreeSet::from([0x5200, 0x6020]));
    }

    #[test]
    fn extracts_and_renames_yc_yd_and_externalizes_placed_data() {
        let yc = Part {
            name: ".text$yc".into(),
            data: vec![0x3c, 0x60, 0x00, 0x00, 0x48, 0x00, 0x00, 0x01, 0x4e, 0x80, 0x00, 0x20],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some("??__Eg_alloc@@YAXXZ".into()),
            relocations: vec![
                (0, "??__Fg_alloc@@YAXXZ".into(), ADDR32),
                (4, "??0s_foo@@QAA@XZ".into(), 0x06),
                (8, "atexit".into(), 0x06),
            ],
            associative: None,
        };
        let yd = Part {
            name: ".text$yd".into(),
            data: vec![
                0x3d, 0x60, 0x00, 0x00, 0x3d, 0x40, 0x00, 0x00, 0x39, 0x6b, 0x00, 0x00, 0x91, 0x6a, 0x00, 0x00, 0x4e,
                0x80, 0x00, 0x20,
            ],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some("??__Fg_alloc@@YAXXZ".into()),
            relocations: vec![(0, "?g_alloc@@3HA".into(), ADDR32)],
            associative: None,
        };
        let ctor_text = Part {
            name: ".text".into(),
            data: vec![0x4e, 0x80, 0x00, 0x20],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some("??0s_foo@@QAA@XZ".into()),
            relocations: vec![(0, "?global_up3d@@3PBTreal_vector3d@@A".into(), ADDR32)],
            associative: None,
        };
        let data = Part {
            name: ".data".into(),
            data: vec![0; 16],
            uninitialized: 0,
            flags: INITIALIZED | ALIGN_4,
            comdat: None,
            relocations: vec![],
            associative: None,
        };
        let crt = Part {
            name: ".CRT$XCU".into(),
            data: vec![0; 4],
            uninitialized: 0,
            flags: INITIALIZED | ALIGN_4,
            comdat: None,
            relocations: vec![(0, "??__Eg_alloc@@YAXXZ".into(), ADDR32)],
            associative: None,
        };
        // Place ?g_alloc@@3HA at non-zero value 8 and static storage (3) to test relocation externalization.
        let mut raw = coff(&[yc, yd, ctor_text, data, crt], &[("?g_alloc@@3HA".into(), 3, 8)]);
        let parsed0 = read_coff(&raw);
        let table0 = u32le(&raw, 8) as usize;
        for (&idx, sym) in &parsed0.symbols {
            if sym.name == "?g_alloc@@3HA" || sym.name.starts_with("??__") {
                raw[table0 + 18 * idx + 16] = 3;
            }
        }

        let crt_entries = vec![CrtEntry {
            e_rva: 0x7076d8,
            e_size: 12,
            f_rva: Some(0x70b650),
            f_size: Some(20),
            e_data_rvas: BTreeSet::new(),
            f_data_rvas: BTreeSet::from([0x74b834]),
            all_data_rvas: BTreeSet::from([0x74b834]),
        }];
        let mut placed_data = HashMap::new();
        placed_data.insert("?g_alloc@@3HA".to_string(), 0x74b834);
        let mut extents = HashMap::new();
        extents.insert(0x7076d8, 12);
        extents.insert(0x70b650, 20);
        let dirs = vec![("??0s_foo@@QAA@XZ".to_string(), 0x2b8e00)];

        let skipped = extract_unit_inits(
            "tu/blamlibxbox/main_time.cpp",
            "main_time",
            "main_time",
            &raw,
            &crt_entries,
            0x80000,
            0x720000,
            0x720000,
            &dirs,
            &extents,
            &placed_data,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            None,
            |_, _| None,
            |_, _| None,
            |_| false,
        )
        .unwrap();
        assert!(skipped.is_none());

        let mut wrong_size_entries = crt_entries.clone();
        wrong_size_entries[0].e_size = 52;
        let skipped_size = extract_unit_inits(
            "tu/networkinglibxbox/network_memory.cpp",
            "network_memory",
            "network_memory",
            &raw,
            &wrong_size_entries,
            0x80000,
            0x720000,
            0x720000,
            &dirs,
            &extents,
            &placed_data,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            None,
            |_, _| None,
            |_, _| None,
            |sym| sym == "atexit" || sym == "??0s_foo@@QAA@XZ",
        )
        .unwrap();
        assert!(skipped_size.is_none());

        let extracted = extract_unit_inits(
            "tu/blamlibxbox/main_time.cpp",
            "main_time",
            "main_time",
            &raw,
            &crt_entries,
            0x80000,
            0x720000,
            0x720000,
            &dirs,
            &extents,
            &placed_data,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            None,
            |_, _| None,
            |_, _| None,
            |sym| sym == "atexit" || sym == "??0s_foo@@QAA@XZ",
        )
        .unwrap()
        .unwrap();

        assert_eq!(
            extracted.placed,
            vec![
                (0x7076d8, "__wpl_init_7076d8".into(), 12),
                (0x70b650, "__wpl_init_70b650".into(), 20),
            ]
        );
        assert!(extracted.rel_absolutes.is_empty());
        let after = read_coff(&extracted.object_bytes);
        let live: Vec<_> = after.sections.values().filter(|s| s.flags & REMOVE == 0).collect();
        assert_eq!(live.len(), 2);
        assert!(live.iter().all(|s| s.name == ".text" && s.flags & COMDAT != 0));
        let e_sym = after.symbols.values().find(|s| s.name == "__wpl_init_7076d8").unwrap();
        let f_sym = after.symbols.values().find(|s| s.name == "__wpl_init_70b650").unwrap();
        let g_sym = after.symbols.values().find(|s| s.name == "?g_alloc@@3HA").unwrap();
        let c_sym = after.symbols.values().find(|s| s.name == "??0s_foo@@QAA@XZ").unwrap();
        assert_eq!((e_sym.storage, f_sym.storage), (2, 2));
        assert_eq!((g_sym.section, g_sym.value, g_sym.storage), (0, 0, 2));
        assert_eq!((c_sym.section, c_sym.value, c_sym.storage), (0, 0, 2));
        assert!(!after.symbols.values().any(|s| s.name.contains("global_up3d")));
        assert!(after
            .symbols
            .values()
            .filter(|s| s.section == 0)
            .all(|s| matches!(s.name.as_str(), "atexit" | "?g_alloc@@3HA" | "??0s_foo@@QAA@XZ")));

        let stripped = strip_native_crt_inits(&raw);
        let after_strip = read_coff(&stripped);
        let live_strip: Vec<_> = after_strip.sections.values().filter(|s| s.flags & REMOVE == 0).collect();
        assert_eq!(live_strip.len(), 2);
        assert!(live_strip.iter().any(|s| s.name == ".text"));
        assert!(live_strip.iter().any(|s| s.name == ".data"));
    }

    #[test]
    fn rewrites_real_literals_and_preserves_gprs_across_fp_loads() {
        let mut pe = vec![0u8; 0x3000];
        let ppc_lfs = |frt: u32, ra: u32, simm: i16| -> u32 {
            (48 << 26) | (frt << 21) | (ra << 16) | ((simm as u16) as u32)
        };
        // Load f11 from 0xaf8(r11), run VMX128 op 4, then load f0 from 0xafc(r11) reusing r11!
        put_words(
            &mut pe,
            0x1400,
            &[
                ppc_lis(11, -0x7e00),
                ppc_lfs(11, 11, 0x0af8),
                0x1000_50c3,
                ppc_lfs(0, 11, 0x0afc),
                0x4e80_0020,
            ],
        );
        let (refs, _) = decode_fn_refs(&pe, 0x1400, 20, 0x400, 0x8000);
        assert_eq!(refs, BTreeSet::from([0xaf8, 0xafc]));

        let yc = Part {
            name: ".text$yc".into(),
            data: vec![0; 20],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some("??__EhkQuaternionIdentity@@YAXXZ".into()),
            relocations: vec![
                (0, "__real@00000000".into(), ADDR32),
                (4, "__real@3f800000".into(), ADDR32),
                (8, "?hkQuaternionIdentity@@3VhkQuaternion@@B".into(), ADDR32),
            ],
            associative: None,
        };
        let r0 = Part {
            name: ".rdata".into(),
            data: vec![0, 0, 0, 0],
            uninitialized: 0,
            flags: INITIALIZED | COMDAT | ALIGN_4,
            comdat: Some("__real@00000000".into()),
            relocations: vec![],
            associative: None,
        };
        let r1 = Part {
            name: ".rdata".into(),
            data: vec![0x3f, 0x80, 0, 0],
            uninitialized: 0,
            flags: INITIALIZED | COMDAT | ALIGN_4,
            comdat: Some("__real@3f800000".into()),
            relocations: vec![],
            associative: None,
        };
        let raw = coff(&[yc, r0, r1], &[]);
        let crt_entries = vec![CrtEntry {
            e_rva: 0x70add0,
            e_size: 20,
            f_rva: None,
            f_size: None,
            e_data_rvas: BTreeSet::from([0xaf8, 0xafc, 0x7ce5a0]),
            f_data_rvas: BTreeSet::new(),
            all_data_rvas: BTreeSet::from([0xaf8, 0xafc, 0x7ce5a0]),
        }];
        let mut placed_data = HashMap::new();
        placed_data.insert("?hkQuaternionIdentity@@3VhkQuaternion@@B".to_string(), 0x7ce5a0);
        let mut extents = HashMap::new();
        extents.insert(0x70add0, 20);

        let ext = extract_unit_inits(
            "tu/hkmath/hkQuaternion.cpp",
            "hkQuaternion",
            "hkQuaternion",
            &raw,
            &crt_entries,
            0x80000,
            0x720000,
            0x720000,
            &[],
            &extents,
            &placed_data,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            None,
            |_, _| None,
            |sym, cands| {
                let c = cands?;
                match sym {
                    "__real@00000000" if c.contains(&0xaf8) => Some(0xaf8),
                    _ => None,
                }
            },
            |sym| sym.starts_with("__real@"),
        )
        .unwrap()
        .unwrap();

        assert_eq!(ext.rel_absolutes.len(), 1);
        assert_eq!(ext.rel_absolutes[0].1, BASE + 0xaf8);
        let after = read_coff(&ext.object_bytes);
        assert!(!after.symbols.values().any(|s| s.name.starts_with("__real@")));
        assert!(after.symbols.values().any(|s| s.name.starts_with("__wpl_ireal_hkQuaternion_")));
        assert!(after.symbols.values().any(|s| s.name == "__wpl_real_3f800000"));
    }

    #[test]
    fn scans_real_retail_pe_when_present() {
        let rel = std::path::Path::new("local/reference/default.pe");
        let alt = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../local/reference/default.pe");
        let Ok(pe) = std::fs::read(rel).or_else(|_| std::fs::read(&alt)) else { return };
        let crt_rva = find_retail_crt_table(&pe, 0x720000, 0x80000, 0x720000).expect("retail .CRT$XCU in .data");
        assert_eq!(crt_rva, 0x720014);
        let entries = scan_crt_entries(&pe, crt_rva, 0x80000, 0x720000, 0x400, 0x1000000, Some(0x58dec0), &HashMap::new());
        assert_eq!(entries.len(), 400);
        for &(global_rva, exp_e, exp_f) in &[
            (0x74b834i64, 0x7076d8i64, Some(0x70b650i64)),
            (0x949af4, 0x707988, Some(0x70b748)),
            (0xf03ce8, 0x708b80, None),
            (0xf05cf0, 0x708ba0, None),
            (0xf07cf8, 0x708bc0, None),
            (0x7ce55c, 0x70acc8, Some(0x70d248)),
            (0x7ce5a0, 0x70add0, None),
        ] {
            let cands: Vec<_> = entries.iter().filter(|e| e.all_data_rvas.contains(&global_rva)).collect();
            assert_eq!(cands.len(), 1, "global {global_rva:#x} matched {} entries", cands.len());
            assert_eq!(cands[0].e_rva, exp_e);
            assert_eq!(cands[0].f_rva, exp_f);
            if global_rva == 0x7ce5a0 {
                assert!(cands[0].e_data_rvas.contains(&0xaf8));
                assert!(cands[0].e_data_rvas.contains(&0xafc));
            }
        }
    }

    #[test]
    fn resolves_vtables_across_e_and_f_with_strings_and_reals() {
        let yc = Part {
            name: ".text$yc".into(),
            data: vec![0; 48],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some("??__Eg_widget@@YAXXZ".into()),
            relocations: vec![
                (0, "??_7c_base@@6B@".into(), ADDR32),
                (4, "??_7c_derived@@6B@".into(), ADDR32),
                (8, "??_C@_03foo@bar@".into(), ADDR32),
                (12, "__real@3f800000".into(), ADDR32),
                (16, "?g_widget@@3Vc_derived@@A".into(), ADDR32),
                (20, "??__Fg_widget@@YAXXZ".into(), ADDR32),
                (24, "atexit".into(), 0x06),
            ],
            associative: None,
        };
        let yd = Part {
            name: ".text$yd".into(),
            data: vec![0; 24],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some("??__Fg_widget@@YAXXZ".into()),
            relocations: vec![
                (0, "??_7c_derived@@6B@".into(), ADDR32),
                (4, "?g_widget@@3Vc_derived@@A".into(), ADDR32),
            ],
            associative: None,
        };
        let vt_base = Part {
            name: ".rdata".into(),
            data: vec![0; 8],
            uninitialized: 0,
            flags: INITIALIZED | COMDAT | ALIGN_4,
            comdat: Some("??_7c_base@@6B@".into()),
            relocations: vec![(0, "FUN_unplaced_base_virt".into(), ADDR32)],
            associative: None,
        };
        let str_sec = Part {
            name: ".rdata".into(),
            data: b"foo\0".to_vec(),
            uninitialized: 0,
            flags: INITIALIZED | COMDAT | ALIGN_4,
            comdat: Some("??_C@_03foo@bar@".into()),
            relocations: vec![],
            associative: None,
        };
        let r1 = Part {
            name: ".rdata".into(),
            data: vec![0x3f, 0x80, 0, 0],
            uninitialized: 0,
            flags: INITIALIZED | COMDAT | ALIGN_4,
            comdat: Some("__real@3f800000".into()),
            relocations: vec![],
            associative: None,
        };
        let raw = coff(&[yc, yd, vt_base, str_sec, r1], &[]);
        let crt_entries = vec![CrtEntry {
            e_rva: 0x709000,
            e_size: 48,
            f_rva: Some(0x70c000),
            f_size: Some(24),
            e_data_rvas: BTreeSet::from([0xaf8, 0x1200, 0x3e6e0, 0x3e6fc, 0x7c3400]),
            f_data_rvas: BTreeSet::from([0x3e6fc, 0x7c3400]),
            all_data_rvas: BTreeSet::from([0xaf8, 0x1200, 0x3e6e0, 0x3e6fc, 0x7c3400]),
        }];
        let mut placed_data = HashMap::new();
        placed_data.insert("?g_widget@@3Vc_derived@@A".to_string(), 0x7c3400);
        let mut extents = HashMap::new();
        extents.insert(0x709000, 48);
        extents.insert(0x70c000, 24);

        let ext = extract_unit_inits(
            "tu/interfacelibxbox/widget.cpp",
            "widget",
            "widget",
            &raw,
            &crt_entries,
            0x80000,
            0x720000,
            0x720000,
            &[],
            &extents,
            &placed_data,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            None,
            |sym, _| (sym == "??_C@_03foo@bar@").then_some((0x1200, 4)),
            |sym, cands| {
                let c = cands?;
                (sym == "__real@3f800000" && c.contains(&0xaf8)).then_some(0xaf8)
            },
            |sym| sym == "atexit",
        )
        .unwrap()
        .expect("should resolve both base and derived vtables via fixpoint");

        assert_eq!(ext.placed.len(), 2);
        let abs_rvas: BTreeSet<i64> = ext.rel_absolutes.iter().map(|&(_, va)| va - BASE).collect();
        assert_eq!(abs_rvas, BTreeSet::from([0xaf8, 0x3e6e0, 0x3e6fc]));
        assert_eq!(ext.strings.len(), 1);
        assert_eq!(ext.strings[0].1, 0x1200);
        let after = read_coff(&ext.object_bytes);
        assert!(!after.symbols.values().any(|s| s.name.starts_with("??_7")));
    }

    #[test]
    fn skips_external_inline_local_static_destructor() {
        let sym_name = "??__Fthe_instance@?1??instance@c_foo@@SAAAV1@XZ@YAXXZ";
        let yd = Part {
            name: ".text$yd".into(),
            data: vec![0x4e, 0x80, 0x00, 0x20],
            uninitialized: 0,
            flags: CODE | COMDAT | ALIGN_4,
            comdat: Some(sym_name.into()),
            relocations: vec![],
            associative: None,
        };
        let raw = coff(&[yd], &[]);
        let dirs = vec![(sym_name.to_string(), 0x70c590)];
        let mut extents = HashMap::new();
        extents.insert(0x70c590, 4);

        let ext = extract_unit_inits(
            "tu/networkinglibxbox/simulation_game_interface.cpp",
            "simulation_game_interface",
            "simulation_game_interface",
            &raw,
            &[],
            0x80000,
            0x720000,
            0x720000,
            &dirs,
            &extents,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
            None,
            |_, _| None,
            |_, _| None,
            |_| true,
        )
        .unwrap();
        assert!(ext.is_none());

        let stripped = strip_native_crt_inits(&raw);
        let after = read_coff(&stripped);
        let live: Vec<_> = after.sections.values().filter(|s| s.flags & REMOVE == 0).collect();
        assert_eq!(live.len(), 1);
        assert_eq!(live[0].name, ".text$yd");
    }
}
