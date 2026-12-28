//! Xbox 360 (Xenon) VMX128 decoding for the PowerPC listings.
//!
//! GNU objdump (`powerpc:common64`) does not know the VMX128 extension: words in primary opcodes 4, 5 and 6 come out
//! as `.long 0x...` or, worse, as unrelated mnemonics (`vinsd`, `vucmprlb`, `lxvp`, ...). `decode` names them the way
//! the XDK's own tools do (`dumpbin /disasm` is the oracle the table was checked against: every word of the retail
//! image decodes identically), in objdump's text style (`v12`, `0` for a zero base register).
//!
//! Register fields (IBM bit numbers, bit 0 the most significant; "lsb n" counts from the least significant bit):
//!   VD128 = bits 6-10  | lsb 2-3 << 5      VB128 = bits 16-20 | lsb 0-1 << 5
//!   VA128 = bits 11-15 | lsb 5 << 5 | lsb 10 << 6      VC (vperm128) = lsb 6-8      (a 3-bit field, v0-v7)
//! Loads and stores (primary 4, `lvx128 vD,rA,rB`) keep the 7-bit VD128/VS128 and plain 5-bit rA and rB.

fn bits(w: u32, lo: u32, n: u32) -> u32 {
    (w >> lo) & ((1 << n) - 1)
}

fn vd(w: u32) -> u32 {
    bits(w, 21, 5) | bits(w, 2, 2) << 5
}

fn vb(w: u32) -> u32 {
    bits(w, 11, 5) | bits(w, 0, 2) << 5
}

fn va(w: u32) -> u32 {
    bits(w, 16, 5) | bits(w, 5, 1) << 5 | bits(w, 10, 1) << 6
}

#[derive(Clone, Copy)]
enum Form {
    /// `vD,vA,vB`
    Vab,
    /// `vD,vB`
    Vb,
    /// `vD,vA,vB,vD` (the destination is also the addend)
    VabD,
    /// `vD,vA,vD,vB`
    VaDb,
    /// `vD,vA,vB,vC` (vC a 3-bit field)
    Vabc,
    /// `vD,vB,uimm5` (bits 11-15 of the word; a splat or conversion scale)
    VbU5,
    /// the compare forms: `vD,vA,vB` with the record bit (lsb 6) as a trailing dot
    Cmp,
    /// `vD,rA,rB`
    Mem,
    /// `vD,vA,vB,sh` (4-bit shift, lsb 6-9)
    Sldoi,
    /// `vD,vB,perm` (8-bit word permute: bits 11-15 | lsb 6-8 << 5)
    Permwi,
    /// `vD,vB,mask,rot` (4-bit mask in bits 11-14, 2-bit rotate lsb 6-7)
    Rlimi,
    /// `vD,vB,type,mask,shift`
    Pkd3d,
    /// `vD,vB,type`
    Upkd3d,
}

use Form::*;

/// (primary opcode, mask over the low 11 bits, value, mnemonic, form), most specific first.
const TABLE: &[(u32, u32, u32, &str, Form)] = &[
    // primary 4: loads and stores
    (4, 0x7f1, 0x003 & !2, "lvsl128", Mem),
    (4, 0x7f1, 0x043 & !2, "lvsr128", Mem),
    (4, 0x7f1, 0x083 & !2, "lvewx128", Mem),
    (4, 0x7f1, 0x0c3 & !2, "lvx128", Mem),
    (4, 0x7f1, 0x183 & !2, "stvewx128", Mem),
    (4, 0x7f1, 0x1c3 & !2, "stvx128", Mem),
    (4, 0x7f1, 0x2c3 & !2, "lvxl128", Mem),
    (4, 0x7f1, 0x3c3 & !2, "stvxl128", Mem),
    (4, 0x7f1, 0x403 & !2, "lvlx128", Mem),
    (4, 0x7f1, 0x443 & !2, "lvrx128", Mem),
    (4, 0x7f1, 0x503 & !2, "stvlx128", Mem),
    (4, 0x7f1, 0x543 & !2, "stvrx128", Mem),
    (4, 0x7f1, 0x603 & !2, "lvlxl128", Mem),
    (4, 0x7f1, 0x643 & !2, "lvrxl128", Mem),
    (4, 0x7f1, 0x703 & !2, "stvlxl128", Mem),
    (4, 0x7f1, 0x743 & !2, "stvrxl128", Mem),
    // primary 4: vsldoi128 (every remaining word with bit lsb 4 set)
    (4, 0x010, 0x010, "vsldoi128", Sldoi),
    // primary 5
    (5, 0x210, 0x000, "vperm128", Vabc),
    (5, 0x3d0, 0x010, "vaddfp128", Vab),
    (5, 0x3d0, 0x050, "vsubfp128", Vab),
    (5, 0x3d0, 0x090, "vmulfp128", Vab),
    (5, 0x3d0, 0x0d0, "vmaddfp128", VabD),
    (5, 0x3d0, 0x110, "vmaddcfp128", VaDb),
    (5, 0x3d0, 0x150, "vnmsubfp128", VabD),
    (5, 0x3d0, 0x190, "vmsum3fp128", Vab),
    (5, 0x3d0, 0x1d0, "vmsum4fp128", Vab),
    (5, 0x3d0, 0x200, "vpkshss128", Vab),
    (5, 0x3d0, 0x210, "vand128", Vab),
    (5, 0x3d0, 0x240, "vpkshus128", Vab),
    (5, 0x3d0, 0x250, "vandc128", Vab),
    (5, 0x3d0, 0x280, "vpkswss128", Vab),
    (5, 0x3d0, 0x290, "vnor128", Vab),
    (5, 0x3d0, 0x2c0, "vpkswus128", Vab),
    (5, 0x3d0, 0x2d0, "vor128", Vab),
    (5, 0x3d0, 0x300, "vpkuhum128", Vab),
    (5, 0x3d0, 0x310, "vxor128", Vab),
    (5, 0x3d0, 0x340, "vpkuhus128", Vab),
    (5, 0x3d0, 0x350, "vsel128", VabD),
    (5, 0x3d0, 0x380, "vpkuwum128", Vab),
    (5, 0x3d0, 0x390, "vslo128", Vab),
    (5, 0x3d0, 0x3c0, "vpkuwus128", Vab),
    (5, 0x3d0, 0x3d0, "vsro128", Vab),
    // primary 6: single-source forms first (they share bits with the three-operand ones)
    (6, 0x7f0, 0x230, "vcfpsxws128", VbU5),
    (6, 0x7f0, 0x270, "vcfpuxws128", VbU5),
    (6, 0x7f0, 0x2b0, "vcsxwfp128", VbU5),
    (6, 0x7f0, 0x2f0, "vcuxwfp128", VbU5),
    (6, 0x7f0, 0x330, "vrfim128", Vb),
    (6, 0x7f0, 0x370, "vrfin128", Vb),
    (6, 0x7f0, 0x3b0, "vrfip128", Vb),
    (6, 0x7f0, 0x3f0, "vrfiz128", Vb),
    (6, 0x7f0, 0x630, "vrefp128", Vb),
    (6, 0x7f0, 0x670, "vrsqrtefp128", Vb),
    (6, 0x7f0, 0x6b0, "vexptefp128", Vb),
    (6, 0x7f0, 0x6f0, "vlogefp128", Vb),
    (6, 0x7f0, 0x730, "vspltw128", VbU5),
    (6, 0x7f0, 0x770, "vspltisw128", VbU5),
    (6, 0x7f0, 0x7a0, "vupkhsh128", Vb),
    (6, 0x7f0, 0x7e0, "vupklsh128", Vb),
    (6, 0x7f0, 0x7f0, "vupkd3d128", Upkd3d),
    (6, 0x3d0, 0x380, "vupkhsb128", Vb),
    (6, 0x3d0, 0x3c0, "vupklsb128", Vb),
    (6, 0x630, 0x210, "vpermwi128", Permwi),
    (6, 0x730, 0x610, "vpkd3d128", Pkd3d),
    (6, 0x730, 0x710, "vrlimi128", Rlimi),
    (6, 0x390, 0x000, "vcmpeqfp128", Cmp),
    (6, 0x390, 0x080, "vcmpgefp128", Cmp),
    (6, 0x390, 0x100, "vcmpgtfp128", Cmp),
    (6, 0x390, 0x180, "vcmpbfp128", Cmp),
    (6, 0x390, 0x200, "vcmpequw128", Cmp),
    (6, 0x3d0, 0x050, "vrlw128", Vab),
    (6, 0x3d0, 0x0d0, "vslw128", Vab),
    (6, 0x3d0, 0x150, "vsraw128", Vab),
    (6, 0x3d0, 0x1d0, "vsrw128", Vab),
    (6, 0x3d0, 0x280, "vmaxfp128", Vab),
    (6, 0x3d0, 0x2c0, "vminfp128", Vab),
    (6, 0x3d0, 0x300, "vmrghw128", Vab),
    (6, 0x3d0, 0x340, "vmrglw128", Vab),
];

/// The VMX128 instruction `word` spells, as `mnemonic operands`; None when it is not one (the caller keeps whatever
/// objdump said).
pub fn decode(word: u32) -> Option<String> {
    let op = word >> 26;
    if !(4..=6).contains(&op) {
        return None;
    }
    let low = word & 0x7ff;
    let &(_, _, _, name, form) = TABLE.iter().find(|(o, m, v, _, _)| *o == op && low & m == *v)?;
    let (d, a, b) = (vd(word), va(word), vb(word));
    let text = match form {
        Vab => format!("{name} v{d},v{a},v{b}"),
        Vb => format!("{name} v{d},v{b}"),
        VabD => format!("{name} v{d},v{a},v{b},v{d}"),
        VaDb => format!("{name} v{d},v{a},v{d},v{b}"),
        Vabc => format!("{name} v{d},v{a},v{b},v{}", bits(word, 6, 3)),
        VbU5 => format!("{name} v{d},v{b},{}", bits(word, 16, 5)),
        Cmp => format!("{name}{} v{d},v{a},v{b}", if low & 0x40 != 0 { "." } else { "" }),
        Mem => {
            let (ra, rb) = (bits(word, 16, 5), bits(word, 11, 5));
            let base = if ra == 0 { "0".to_string() } else { format!("r{ra}") };
            format!("{name} v{d},{base},r{rb}")
        }
        Sldoi => format!("{name} v{d},v{a},v{b},{}", bits(word, 6, 4)),
        Permwi => format!("{name} v{d},v{b},{}", bits(word, 16, 5) | bits(word, 6, 3) << 5),
        Rlimi => format!("{name} v{d},v{b},{},{}", bits(word, 16, 4), bits(word, 6, 2)),
        Pkd3d => format!("{name} v{d},v{b},{},{},{}", bits(word, 18, 3), bits(word, 16, 2), bits(word, 6, 2)),
        Upkd3d => format!("{name} v{d},v{b},{}", bits(word, 18, 3)),
    };
    Some(text)
}

/// One line of `objdump -D -b binary` output (`  addr:\tb0 b1 b2 b3 \ttext`) with a VMX128 word's text replaced by
/// `decode`'s; any other line comes back unchanged.
pub fn fix_objdump_line(line: &str) -> Option<String> {
    let mut parts = line.splitn(3, '\t');
    let (head, bytes, _text) = (parts.next()?, parts.next()?, parts.next()?);
    if !head.trim_end().ends_with(':') {
        return None;
    }
    let digits: Vec<&str> = bytes.split_whitespace().collect();
    if digits.len() != 4 || digits.iter().any(|d| d.len() != 2) {
        return None;
    }
    let word = u32::from_str_radix(&digits.concat(), 16).ok()?;
    let text = decode(word)?;
    let (name, args) = text.split_once(' ').unwrap_or((&text, ""));
    Some(format!("{head}\t{bytes}\t{name:<7} {args}"))
}

/// $PATH with the VMX128-aware objdump in front, for the engine processes that list PowerPC (`draft`'s
/// `match --diff`): the wrapper binary sits beside the running tool; a one-entry directory of its own keeps the
/// other tools' names off the path. None when it is not installed (the listing then falls back to plain objdump).
pub fn path_with_wrapper(root: &std::path::Path) -> Option<std::ffi::OsString> {
    let name = "powerpc64-linux-gnu-objdump";
    let exe = std::env::current_exe().ok()?.parent()?.join(name);
    if !exe.is_file() {
        return None;
    }
    let dir = root.join("local/vmx-objdump");
    let link = dir.join(name);
    if std::fs::read_link(&link).ok().as_deref() != Some(exe.as_path()) {
        std::fs::create_dir_all(&dir).ok()?;
        let tmp = dir.join(format!(".{name}.{}", std::process::id()));
        let _ = std::fs::remove_file(&tmp);
        std::os::unix::fs::symlink(&exe, &tmp).ok()?;
        std::fs::rename(&tmp, &link).ok()?;
    }
    let mut paths = vec![dir];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()));
    std::env::join_paths(paths).ok()
}
