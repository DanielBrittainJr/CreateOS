//! CREATEOS V9 kernel-only beat publisher and incremental SHA-256 (no_std, no heap).
//!
//! A bounded, single-owner specialisation of `tools/ref/verified/beat_pub.rs`:
//! * two snapshot slots (committed + candidate), column-major `[[i64; 8]; 4]`;
//! * `attempt` publishes only the next frame (`cursor + 1`, at most `LAST_FRAME`) and only a
//!   clean run (no fuel exhaustion, kernel-validated regions and outputs). Every withheld or
//!   rejected attempt leaves the committed snapshot, version, cursor and digest unchanged;
//! * a publish masks columns `>= width` to zero, installs the candidate in the inactive slot,
//!   then flips the active slot, bumps `version` by one and sets `cursor = frame`;
//! * the digest is SHA-256 over every published frame's exported columns `0..width`, each as
//!   8 little-endian i64 (no padding column when width is 3).
//!
//! The caller is the single exclusive owner (handoff to other cores is done outside with
//! release/acquire); there are no concurrent readers. A compiler release fence orders the
//! candidate write before the slot flip. No statics, strings or pointer tables: the only
//! constant table is `K` (64 x u32, plain integers, read PC-relative).

use core::sync::atomic::{compiler_fence, Ordering};

pub const ROWS: usize = 8;
pub const COLS: usize = 4;
pub const LAST_FRAME: u64 = 360;

pub type Snapshot = [[i64; ROWS]; COLS];

const ZERO_SNAPSHOT: Snapshot = [[0; ROWS]; COLS];

/// Incremental SHA-256 (FIPS 180-4). `update` any number of times, `finish` consumes a copy.
#[derive(Clone, Copy)]
pub struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    fill: usize,
    total: u64,
}

const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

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

impl Sha256 {
    pub const fn new() -> Self {
        Sha256 {
            h: IV,
            buf: [0; 64],
            fill: 0,
            total: 0,
        }
    }

    fn compress(&mut self) {
        let mut w = [0u32; 16];
        let mut i = 0;
        while i < 16 {
            let o = (i * 4) & 63;
            w[i & 15] = u32::from_be_bytes([
                self.buf[o],
                self.buf[(o + 1) & 63],
                self.buf[(o + 2) & 63],
                self.buf[(o + 3) & 63],
            ]);
            i += 1;
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        let mut t = 0;
        while t < 64 {
            if t >= 16 {
                let w15 = w[(t + 1) & 15];
                let w2 = w[(t + 14) & 15];
                let s0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
                let s1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
                w[t & 15] = w[t & 15]
                    .wrapping_add(s0)
                    .wrapping_add(w[(t + 9) & 15])
                    .wrapping_add(s1);
            }
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[t & 63])
                .wrapping_add(w[t & 15]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
            t += 1;
        }
        let out = [a, b, c, d, e, f, g, h];
        let mut j = 0;
        while j < 8 {
            self.h[j & 7] = self.h[j & 7].wrapping_add(out[j & 7]);
            j += 1;
        }
    }

    pub fn update(&mut self, data: &[u8]) {
        for &byte in data {
            self.buf[self.fill & 63] = byte;
            self.fill = (self.fill & 63) + 1;
            if self.fill == 64 {
                self.compress();
                self.fill = 0;
            }
        }
        self.total = self.total.wrapping_add(data.len() as u64);
    }

    /// Digest of everything so far; `self` is a copy, so the running state is untouched.
    pub fn finish(mut self) -> [u8; 32] {
        let bits = self.total.wrapping_mul(8);
        self.buf[self.fill & 63] = 0x80;
        self.fill = (self.fill & 63) + 1;
        if self.fill > 56 {
            while self.fill < 64 {
                self.buf[self.fill & 63] = 0;
                self.fill += 1;
            }
            self.compress();
            self.fill = 0;
        }
        while self.fill < 56 {
            self.buf[self.fill & 63] = 0;
            self.fill += 1;
        }
        let len = bits.to_be_bytes();
        let mut i = 0;
        while i < 8 {
            self.buf[(56 + i) & 63] = len[i & 7];
            i += 1;
        }
        self.compress();
        let mut out = [0u8; 32];
        let mut j = 0;
        while j < 8 {
            let v = self.h[j & 7].to_be_bytes();
            let mut k = 0;
            while k < 4 {
                out[(j * 4 + k) & 31] = v[k & 3];
                k += 1;
            }
            j += 1;
        }
        out
    }
}

/// Double-buffered committed/candidate beat publisher (~0.7 KiB per instance).
pub struct Publisher {
    slots: [Snapshot; 2],
    active: usize,
    width: usize,
    version: u64,
    cursor: u64,
    withheld: u64,
    sha: Sha256,
}

/// Name used by the task brief.
pub type BeatPublisher = Publisher;

impl Publisher {
    /// Inert until `reset`: width 0 rejects every attempt.
    pub const fn empty() -> Self {
        Publisher {
            slots: [ZERO_SNAPSHOT; 2],
            active: 0,
            width: 0,
            version: 0,
            cursor: 0,
            withheld: 0,
            sha: Sha256::new(),
        }
    }

    /// Install the initial snapshot (columns `>= width` zeroed) in both slots and restart at
    /// version 0, cursor 0, empty digest. A width outside 1..=4 leaves the publisher inert.
    pub fn reset(&mut self, initial: Snapshot, width: usize) {
        let width = if (1..=COLS).contains(&width) {
            width
        } else {
            0
        };
        let masked = mask(initial, width);
        self.slots = [masked, masked];
        self.active = 0;
        self.width = width;
        self.version = 0;
        self.cursor = 0;
        self.withheld = 0;
        self.sha = Sha256::new();
    }

    /// Publish `candidate` as frame `frame` iff it is exactly the next frame (cursor + 1,
    /// <= LAST_FRAME), the publisher is reset, and the kernel-validated run was clean.
    /// Returns true only when this call published. Nothing changes on false except the
    /// withheld counter for a next-frame attempt that failed validation.
    pub fn attempt(
        &mut self,
        frame: u64,
        candidate: Snapshot,
        fuel_exhausted: bool,
        regions_ok: bool,
        outputs_ok: bool,
    ) -> bool {
        if self.width == 0 || self.cursor >= LAST_FRAME || frame != self.cursor + 1 {
            return false;
        }
        if fuel_exhausted || !regions_ok || !outputs_ok {
            self.withheld = self.withheld.wrapping_add(1);
            return false;
        }
        if self.version == u64::MAX {
            return false;
        }
        let cand = (self.active ^ 1) & 1;
        let snap = mask(candidate, self.width);
        self.slots[cand] = snap;
        compiler_fence(Ordering::Release);
        self.active = cand;
        self.version = self.version.wrapping_add(1);
        self.cursor = frame;
        let mut c = 0;
        while c < COLS {
            if c < self.width {
                let mut r = 0;
                while r < ROWS {
                    self.sha.update(&snap[c][r].to_le_bytes());
                    r += 1;
                }
            }
            c += 1;
        }
        true
    }

    /// The committed snapshot (column-major, columns `>= width` are zero).
    pub fn active(&self) -> &Snapshot {
        &self.slots[self.active & 1]
    }

    pub fn version(&self) -> u64 {
        self.version
    }

    pub fn cursor(&self) -> u64 {
        self.cursor
    }

    pub fn width(&self) -> usize {
        self.width
    }

    /// Next-frame attempts refused for fuel/regions/outputs since `reset` (evidence only).
    pub fn withheld(&self) -> u64 {
        self.withheld
    }

    /// SHA-256 of all published frames' exported columns so far (frames 1..=cursor).
    pub fn digest(&self) -> [u8; 32] {
        self.sha.finish()
    }
}

fn mask(mut s: Snapshot, width: usize) -> Snapshot {
    let mut c = width;
    while c < COLS {
        s[c] = [0; ROWS];
        c += 1;
    }
    s
}
