//! Shared input fixture and the canonical byte order of a tile.
//! The scalar reference algorithm lives exclusively in blockc.

pub const ROWS: usize = 10_000;
pub const INPUT_WORDS: usize = 8 * ROWS + 4096 + 128 + 128 + 64;
pub const OUTPUTS: usize = 12;

pub fn offset(c: usize, i: usize) -> usize {
    let start = match c {
        0..=8 => c * ROWS,
        9 => 8 * ROWS + 4096,
        10 => 8 * ROWS + 4096 + 128,
        _ => 8 * ROWS + 4096 + 256,
    };
    start + i
}

pub fn length(c: usize, rows: usize) -> usize {
    match c {
        8 => 4096,
        9 | 10 => 128,
        11 => 64,
        12..=15 => 0,
        _ => rows,
    }
}

// Heights wrap on both axes. Heading is a signed turn in radians,
// with Q16.16 unit vectors sampled at multiples of pi/4.
pub fn input(c: usize, i: usize) -> i64 {
    let n = i as i64;
    let heading = (i ^ (i >> 5)) & 7;
    const COS: [i64; 8] = [65536, 46341, 0, -46341, -65536, -46341, 0, 46341];
    let id = (n * 37 + 11) % 77;
    match c {
        0 => (n * 178427 + 65180) % 4194304 - 2097152,
        1 => (n * 51749 + 553) % 4194304 - 2097152,
        2 => [0, 51472, 102944, 154416, 205887, -154416, -102944, -51472][heading],
        3 => COS[heading],
        4 => COS[(heading + 6) & 7],
        5 => (n * 13891 + 7).checked_rem(duration(id)).unwrap(),
        6 => id,
        7 => ((n * 241 + 17) & 65535) | (((n * 137 + 45) & 65535) << 16),
        8 => {
            let x = (n & 63) - 32;
            let z = (n >> 6) - 32;
            192 * x * z + 128 * (x * x - z * z) + ((n * 1063) & 4095)
        }
        9 => duration(n),
        10 => 65536 + n * 1013,
        _ => 65536 - (n - 32) * 512,
    }
}

fn duration(clip: i64) -> i64 {
    49152 + (clip * 2713) % 81920
}

// SHA-256 of the complete column-major little-endian i64 stream.
// The existing verified one-shot API stops at 4096 bytes. This aligned
// specialization of build/src/sha256.rs is ordinary safe Rust. The host
// independently hashes the raw reference bytes in the build gate.
pub fn digest(words: &[i64]) -> [u32; 8] {
    let mut h = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut blocks = words.chunks_exact(8);
    for slice in &mut blocks {
        let mut block = [0u8; 64];
        for (dst, word) in block.chunks_exact_mut(8).zip(slice) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        compress(&mut h, &block);
    }
    let tail = blocks.remainder();
    let mut pad = [0u8; 64];
    for (dst, word) in pad.chunks_exact_mut(8).zip(tail) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
    pad[8 * tail.len()] = 0x80;
    if tail.len() == 7 {
        compress(&mut h, &pad);
        pad = [0; 64];
    }
    pad[56..].copy_from_slice(&((words.len() as u64).wrapping_mul(64)).to_be_bytes());
    compress(&mut h, &pad);
    h
}

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[inline(never)]
fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([
            block[i * 4],
            block[i * 4 + 1],
            block[i * 4 + 2],
            block[i * 4 + 3],
        ]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = hh
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        hh = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(hh);
}
