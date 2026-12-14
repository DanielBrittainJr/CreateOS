//! Standalone Rust fixture. Pin the complete bytes against the independent
//! Python hashlib producer. A host build never runs Python or invokes ffmpeg.
use crate::sha256::{sha256_bytes, to_hex};

fn words(b: &[u8]) -> [u8; 32] {
    let mut digest = sha256_bytes(b);
    for w in digest.chunks_exact_mut(4) {
        w.reverse();
    }
    digest
}

fn table() -> Vec<u8> {
    let mut t = Vec::new();
    for (c, count) in [10000; 8]
        .into_iter()
        .chain([4096, 128, 128, 64])
        .enumerate()
    {
        for i in 0..count {
            let n = i as i64;
            let h = ((i ^ (i >> 5)) & 7) as usize;
            let clip = (37 * n + 11) % 77;
            let duration = |i: i64| 49152 + (i * 2713) % 81920;
            let cos = [65536, 46341, 0, -46341, -65536, -46341, 0, 46341];
            let v: i64 = match c {
                0 => (178427 * n + 65180) % 4194304 - 2097152,
                1 => (51749 * n + 553) % 4194304 - 2097152,
                2 => [0, 51472, 102944, 154416, 205887, -154416, -102944, -51472][h],
                3 => cos[h],
                4 => cos[(h + 6) & 7],
                5 => (13891 * n + 7) % duration(clip),
                6 => clip,
                7 => ((241 * n + 17) & 65535) | (((137 * n + 45) & 65535) << 16),
                8 => {
                    let x = (n & 63) - 32;
                    let z = (n >> 6) - 32;
                    192 * x * z + 128 * (x * x - z * z) + ((1063 * n) & 4095)
                }
                9 => duration(n),
                10 => 65536 + 1013 * n,
                _ => 65536 - (n - 32) * 512,
            };
            t.extend(v.to_le_bytes());
        }
    }
    t
}

pub(super) fn color(x: u32, y: u32, f: u32) -> u16 {
    ((((x / 10 + 7 * f) & 31) << 11) | (((y / 3 + 9 * f) & 63) << 5) | (((x ^ y) / 8 + 5 * f) & 31))
        as u16
}

pub(super) fn make() -> Result<Vec<u8>, String> {
    let mut bytes = vec![0u8; 4194304];
    let mut cursor = 4096usize;
    for i in 0..5 {
        let (kind, w, h, tile) = if i == 0 {
            (3u32, 1u32, 1u32, table())
        } else {
            let mut b = Vec::new();
            for y in 0..180 {
                for x in 0..320 {
                    b.extend(color(x, y, i as u32 - 1).to_le_bytes());
                }
            }
            (1, 320, 180, b)
        };
        let mut record = Vec::from((cursor as u64).to_le_bytes());
        for v in [tile.len() as u32, kind, w, h, 0, 0] {
            record.extend(v.to_le_bytes());
        }
        record.extend(words(&tile));
        bytes[64 * (i + 1)..64 * (i + 2)].copy_from_slice(&record);
        bytes[cursor..cursor + tile.len()].copy_from_slice(&tile);
        cursor += tile.len().div_ceil(4096) * 4096;
    }
    let mut head = Vec::from(*b"CREATEOS12");
    head.extend(1u16.to_le_bytes());
    for v in [5u32, 4194304, 0, 320, 180] {
        head.extend(v.to_le_bytes());
    }
    head.extend(words(&bytes[64..384]));
    bytes[..64].copy_from_slice(&head);
    if to_hex(&sha256_bytes(&bytes))
        != "17000de36f4b398ee7f4dabc3739bcb644775faae5749ff152e53adf3fb779e9"
    {
        return Err("fixture differs from build_step12_pack.py --synthetic-qemu".into());
    }
    Ok(bytes)
}

pub(super) fn config(pack: &[u8], offset: u64) -> Vec<u8> {
    let mut cfg = Vec::from(*b"CR12CFG001");
    cfg.extend(1u16.to_le_bytes());
    cfg.extend(0u32.to_le_bytes());
    cfg.extend(offset.to_le_bytes());
    cfg.extend((pack.len() as u64).to_le_bytes());
    cfg.extend(words(&pack[..64]));
    cfg
}
