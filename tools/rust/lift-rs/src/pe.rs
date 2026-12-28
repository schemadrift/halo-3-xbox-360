//! The retail PE (tools/bfb.py pe_sections, tools/ppc_listing.py Image): sections and reads at an address. The
//! reference is stored in its mapped layout: a file offset is the RVA.

pub const BASE: i64 = 0x8200_0000;

#[derive(Clone, Debug)]
pub struct Section {
    pub name: String,
    pub va: i64,
    pub vsize: i64,
    pub rsize: i64,
    pub raw: i64,
    pub flags: u32,
}

fn u16le(b: &[u8], o: usize) -> u32 {
    u16::from_le_bytes([b[o], b[o + 1]]) as u32
}

fn u32le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

pub fn pe_sections(pe: &[u8]) -> Vec<Section> {
    let e = u32le(pe, 0x3C) as usize;
    let count = u16le(pe, e + 6) as usize;
    let optional = u16le(pe, e + 20) as usize;
    (0..count)
        .map(|i| {
            let o = e + 24 + optional + 40 * i;
            let raw_name = &pe[o..o + 8];
            let end = raw_name.iter().rposition(|&c| c != 0).map_or(0, |p| p + 1);
            Section {
                name: String::from_utf8_lossy(&raw_name[..end]).into_owned(),
                vsize: u32le(pe, o + 8) as i64,
                va: u32le(pe, o + 12) as i64,
                rsize: u32le(pe, o + 16) as i64,
                raw: u32le(pe, o + 20) as i64,
                flags: u32le(pe, o + 36),
            }
        })
        .collect()
}

pub struct Image {
    pub pe: Vec<u8>,
    pub sections: Vec<Section>,
    pub tls: Option<(u32, u32)>,
}

impl Image {
    pub fn new(pe: Vec<u8>) -> Image {
        let sections = pe_sections(&pe);
        let mut image = Image { pe, sections, tls: None };
        let e = u32le(&image.pe, 0x3C) as usize;
        let magic = u16le(&image.pe, e + 24);
        let directories = e + 24 + if magic == 0x10B { 96 } else { 112 };
        let tls_rva = u32le(&image.pe, directories + 9 * 8) as i64;
        if tls_rva != 0 {
            if let Some(data) = image.read(BASE + tls_rva, 24) {
                let big = data[0] == 0x82 || data[0] == 0x83;
                let rd = |o: usize| {
                    let b = [data[o], data[o + 1], data[o + 2], data[o + 3]];
                    if big { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }
                };
                image.tls = Some((rd(0), rd(4)));
            }
        }
        image
    }

    pub fn section(&self, va: i64) -> Option<&Section> {
        let rva = va - BASE;
        self.sections.iter().find(|s| s.va <= rva && rva < s.va + s.vsize.max(s.rsize))
    }

    /// Bytes at an address (None outside the sections or past the file).
    pub fn read(&self, va: i64, n: usize) -> Option<&[u8]> {
        self.section(va)?;
        let off = va - BASE;
        if off < 0 {
            // Python's slice of a negative offset counts from the end; no section starts below BASE.
            return None;
        }
        let off = off as usize;
        if off + n <= self.pe.len() {
            Some(&self.pe[off..off + n])
        } else {
            None
        }
    }

    pub fn u32be(&self, va: i64) -> Option<u32> {
        self.read(va, 4).map(|d| u32::from_be_bytes([d[0], d[1], d[2], d[3]]))
    }

    /// (start, end) RVAs of .text (bfb.text_range).
    pub fn text_range(&self) -> (i64, i64) {
        let s = self.sections.iter().find(|s| s.name == ".text").expect(".text");
        (s.va, s.va + s.vsize)
    }
}
