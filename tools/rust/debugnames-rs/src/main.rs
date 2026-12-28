//! Extract the base PE image from an Xbox 360 XEX2 executable.
//!
//! usage: debugnames-rs xex <in.xex> <out.pe>

use aes::Aes128;
use aes::cipher::{BlockDecrypt, KeyInit, generic_array::GenericArray};

const RETAIL_KEY: [u8; 16] = [
    0x20, 0xB1, 0x85, 0xA5, 0x9D, 0x28, 0xFD, 0xC3, 0x40, 0x58, 0x3F, 0xBB, 0x08, 0x96, 0xBF, 0x91,
];
const DEVKIT_KEY: [u8; 16] = [0; 16];

fn be16(b: &[u8], o: usize) -> u16 {
    u16::from_be_bytes([b[o], b[o + 1]])
}
fn be32(b: &[u8], o: usize) -> u32 {
    u32::from_be_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn aes_ecb(key: &[u8; 16], block: &[u8]) -> [u8; 16] {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut b = GenericArray::clone_from_slice(block);
    cipher.decrypt_block(&mut b);
    b.into()
}

fn aes_cbc(key: &[u8; 16], data: &[u8]) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut out = Vec::with_capacity(data.len());
    let mut prev = [0u8; 16];
    for chunk in data.chunks_exact(16) {
        let mut b = GenericArray::clone_from_slice(chunk);
        cipher.decrypt_block(&mut b);
        for i in 0..16 {
            out.push(b[i] ^ prev[i]);
        }
        prev.copy_from_slice(chunk);
    }
    out
}

fn xex_to_image(xex: &[u8]) -> Result<Vec<u8>, String> {
    if &xex[..4] != b"XEX2" {
        return Err("not an XEX2".into());
    }
    let pe_offset = be32(xex, 8) as usize;
    let security = be32(xex, 0x10) as usize;
    let count = be32(xex, 0x14) as usize;
    let format = (0..count)
        .map(|i| (be32(xex, 0x18 + 8 * i), be32(xex, 0x1c + 8 * i)))
        .find(|&(k, _)| k == 0x3ff)
        .ok_or("no file format header")?
        .1 as usize;
    let (size, encryption, compression) =
        (be32(xex, format) as usize, be16(xex, format + 4), be16(xex, format + 6));
    if compression != 1 {
        return Err(format!("compression type {compression} not supported (basic only)"));
    }
    let raw = &xex[pe_offset..];
    let raw = &raw[..raw.len() / 16 * 16];
    let file_key = &xex[security + 0x150..security + 0x160];
    let keys: Vec<Option<[u8; 16]>> =
        if encryption == 1 { vec![Some(RETAIL_KEY), Some(DEVKIT_KEY)] } else { vec![None] };
    for key in keys {
        let payload = match key {
            Some(k) => aes_cbc(&aes_ecb(&k, file_key), raw),
            None => raw.to_vec(),
        };
        let mut image = Vec::new();
        let mut cursor = 0;
        for i in 0..(size - 8) / 8 {
            let data = be32(xex, format + 8 + 8 * i) as usize;
            let zeros = be32(xex, format + 12 + 8 * i) as usize;
            image.extend_from_slice(&payload[cursor..cursor + data]);
            image.resize(image.len() + zeros, 0);
            cursor += data;
        }
        if image.starts_with(b"MZ") {
            return Ok(image);
        }
    }
    Err("no key produced a PE image".into())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = match args.get(1).map(String::as_str) {
        Some("xex") if args.len() == 4 => std::fs::read(&args[2])
            .map_err(|e| format!("{}: {e}", args[2]))
            .and_then(|b| xex_to_image(&b))
            .and_then(|img| {
                let n = img.len();
                std::fs::write(&args[3], &img)
                    .map_err(|e| format!("{}: {e}", args[3]))
                    .map(|_| eprintln!("wrote {} ({n} bytes)", args[3]))
            }),
        _ => Err("usage: debugnames-rs xex <in.xex> <out.pe>".into()),
    };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
