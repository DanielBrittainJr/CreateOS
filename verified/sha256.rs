//! Layer 0 Verus-Proved Cryptographic Hash (`sha256`) — FIPS 180-4 SHA-256.
//!
//! Zero `unsafe`, zero `std`, zero floats, zero `asm`, Gate 8 total public API
//! (0 `requires` on every `pub` exec function). Replaces 64-bit FNV-1a as the
//! cryptographic code-slot authenticity digest across `validator`, `sched`,
//! `system_isolation`, and the live kernel beat loop (`T3` / Phase 3 Track 2).

#![no_std]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

/// Maximum message length supported by `sha256_bytes` (covers all Ring-3 blocks:
/// `validator::MAX_BLOCK_BYTES == 512`, plus any kernel manifest/audit buffer up to 4 KiB).
pub const MAX_SHA256_MSG_LEN: usize = 4096;

/// FIPS 180-4 initial hash values `H^(0)`.
pub const SHA256_IV: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
    0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

/// FIPS 180-4 round constants `K_0 .. K_63`.
pub const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5,
    0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3,
    0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc,
    0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
    0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13,
    0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3,
    0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5,
    0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208,
    0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

/// 256-bit cryptographic digest (`[u32; 8]`, big-endian FIPS 180-4 word order).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Sha256Digest {
    pub words: [u32; 8],
}

impl Sha256Digest {
    pub const ZERO: Sha256Digest = Sha256Digest { words: [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32] };

    pub open spec fn words_spec(self) -> Seq<u32> {
        self.words@
    }

    pub open spec fn is_nonzero_spec(self) -> bool {
        exists|i: int| 0 <= i < 8 && self.words@[i] != 0u32
    }

    pub fn zero() -> (z: Self)
        ensures
            z == Sha256Digest::ZERO,
            !z.is_nonzero_spec(),
    {
        Sha256Digest::ZERO
    }

    pub fn is_nonzero(&self) -> (nz: bool)
        ensures
            nz <==> self.is_nonzero_spec(),
        no_unwind
    {
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                forall|j: int| 0 <= j < i ==> self.words@[j] == 0u32,
            decreases 8 - i,
        {
            if self.words[i] != 0 {
                proof {
                    assert(self.words@[i as int] != 0u32);
                }
                return true;
            }
            i = i + 1;
        }
        false
    }

    pub fn eq_digest(&self, other: &Self) -> (eq: bool)
        ensures
            eq <==> (self.words@ == other.words@),
        no_unwind
    {
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                forall|j: int| 0 <= j < i ==> self.words@[j] == other.words@[j],
            decreases 8 - i,
        {
            if self.words[i] != other.words[i] {
                return false;
            }
            i = i + 1;
        }
        proof {
            assert(self.words@ =~= other.words@);
        }
        true
    }

    /// Top 64 bits of the digest for compact serial telemetry logging.
    pub fn prefix_u64(&self) -> (p: u64)
        ensures
            p == (((self.words[0] as u64) << 32u64) | (self.words[1] as u64)),
    {
        ((self.words[0] as u64) << 32u64) | (self.words[1] as u64)
    }
}

// ---------------------------------------------------------------------------
// Pure Mathematical FIPS 180-4 Specification
// ---------------------------------------------------------------------------

pub open spec fn spec_add32(a: u32, b: u32) -> u32 {
    ((a as int + b as int) % 0x1_0000_0000int) as u32
}

pub open spec fn spec_rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << ((32u32 - n) as u32))
}

pub open spec fn spec_ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ ((!x) & z)
}

pub open spec fn spec_maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

pub open spec fn spec_bsig0(x: u32) -> u32 {
    spec_rotr32(x, 2u32) ^ spec_rotr32(x, 13u32) ^ spec_rotr32(x, 22u32)
}

pub open spec fn spec_bsig1(x: u32) -> u32 {
    spec_rotr32(x, 6u32) ^ spec_rotr32(x, 11u32) ^ spec_rotr32(x, 25u32)
}

pub open spec fn spec_ssig0(x: u32) -> u32 {
    spec_rotr32(x, 7u32) ^ spec_rotr32(x, 18u32) ^ (x >> 3u32)
}

pub open spec fn spec_ssig1(x: u32) -> u32 {
    spec_rotr32(x, 17u32) ^ spec_rotr32(x, 19u32) ^ (x >> 10u32)
}

pub open spec fn spec_be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)
}

/// Number of 64-byte SHA-256 blocks after FIPS 180-4 padding (`>= 1`).
pub open spec fn spec_num_blocks(msg_len: int) -> int {
    (msg_len + 9 + 63) / 64
}

/// Total padded message length in bytes (multiple of 64).
pub open spec fn spec_pad_len(msg_len: int) -> int {
    spec_num_blocks(msg_len) * 64
}

/// Byte `idx` of the FIPS 180-4 padded message.
pub open spec fn spec_padded_byte(msg: Seq<u8>, idx: int) -> u8 {
    let mlen = msg.len() as int;
    let plen = spec_pad_len(mlen);
    if idx < mlen {
        msg[idx]
    } else if idx == mlen {
        0x80u8
    } else if idx < plen - 8 {
        0u8
    } else {
        let bit_len: u64 = ((mlen as u64) * 8u64) as u64;
        let shift: u64 = (((plen - 1 - idx) * 8) as u64);
        ((bit_len >> shift) & 0xFFu64) as u8
    }
}

/// Message schedule word `W[t]` for block `blk` (`0 <= t < 64`).
pub open spec fn spec_block_word(msg: Seq<u8>, blk: int, t: int) -> u32
    decreases t,
{
    if t < 0 {
        0u32
    } else if t < 16 {
        let base = blk * 64 + t * 4;
        spec_be_u32(
            spec_padded_byte(msg, base),
            spec_padded_byte(msg, base + 1),
            spec_padded_byte(msg, base + 2),
            spec_padded_byte(msg, base + 3),
        )
    } else {
        spec_add32(
            spec_add32(
                spec_add32(
                    spec_ssig1(spec_block_word(msg, blk, t - 2)),
                    spec_block_word(msg, blk, t - 7),
                ),
                spec_ssig0(spec_block_word(msg, blk, t - 15)),
            ),
            spec_block_word(msg, blk, t - 16),
        )
    }
}

/// 8-word working state `(a, b, c, d, e, f, g, h)`.
pub open spec fn spec_round_step(
    st: (u32, u32, u32, u32, u32, u32, u32, u32),
    k_t: u32,
    w_t: u32,
) -> (u32, u32, u32, u32, u32, u32, u32, u32) {
    let (a, b, c, d, e, f, g, h) = st;
    let t1 = spec_add32(
        spec_add32(
            spec_add32(spec_add32(h, spec_bsig1(e)), spec_ch(e, f, g)),
            k_t,
        ),
        w_t,
    );
    let t2 = spec_add32(spec_bsig0(a), spec_maj(a, b, c));
    (spec_add32(t1, t2), a, b, c, spec_add32(d, t1), e, f, g)
}

pub open spec fn spec_compress_rounds(
    h_in: Seq<u32>,
    msg: Seq<u8>,
    blk: int,
    r: int,
) -> (u32, u32, u32, u32, u32, u32, u32, u32)
    decreases r,
{
    if r <= 0 {
        (h_in[0], h_in[1], h_in[2], h_in[3], h_in[4], h_in[5], h_in[6], h_in[7])
    } else {
        let prev = spec_compress_rounds(h_in, msg, blk, r - 1);
        spec_round_step(prev, SHA256_K@[r - 1], spec_block_word(msg, blk, r - 1))
    }
}

pub open spec fn spec_compress_block(h_in: Seq<u32>, msg: Seq<u8>, blk: int) -> Seq<u32> {
    let (a, b, c, d, e, f, g, h) = spec_compress_rounds(h_in, msg, blk, 64);
    seq![
        spec_add32(h_in[0], a),
        spec_add32(h_in[1], b),
        spec_add32(h_in[2], c),
        spec_add32(h_in[3], d),
        spec_add32(h_in[4], e),
        spec_add32(h_in[5], f),
        spec_add32(h_in[6], g),
        spec_add32(h_in[7], h),
    ]
}

pub open spec fn spec_sha256_blocks(msg: Seq<u8>, nblocks: int) -> Seq<u32>
    decreases nblocks,
{
    if nblocks <= 0 {
        SHA256_IV@
    } else {
        spec_compress_block(spec_sha256_blocks(msg, nblocks - 1), msg, nblocks - 1)
    }
}

/// Complete FIPS 180-4 SHA-256 specification returning 8 big-endian `u32` words.
pub open spec fn spec_sha256(msg: Seq<u8>) -> Seq<u32> {
    spec_sha256_blocks(msg, spec_num_blocks(msg.len() as int))
}

// ---------------------------------------------------------------------------
// Proof Lemmas
// ---------------------------------------------------------------------------

pub proof fn lemma_sha256_blocks_len(msg: Seq<u8>, n: int)
    requires
        n >= 0,
    ensures
        spec_sha256_blocks(msg, n).len() == 8,
    decreases n,
{
    if n > 0 {
        lemma_sha256_blocks_len(msg, n - 1);
    }
}

pub proof fn lemma_sha256_len(msg: Seq<u8>)
    ensures
        spec_sha256(msg).len() == 8,
{
    assert(spec_num_blocks(msg.len() as int) >= 1);
    lemma_sha256_blocks_len(msg, spec_num_blocks(msg.len() as int));
}

pub proof fn lemma_sha256_deterministic(a: Seq<u8>, b: Seq<u8>)
    requires
        a =~= b,
    ensures
        spec_sha256(a) =~= spec_sha256(b),
{
    assert(a == b);
}

// ---------------------------------------------------------------------------
// Executable Verified FIPS 180-4 SHA-256 Implementation (Gate 8 Total)
// ---------------------------------------------------------------------------

fn add32(a: u32, b: u32) -> (r: u32)
    ensures
        r == spec_add32(a, b),
{
    a.wrapping_add(b)
}

fn rotr32(x: u32, n: u32) -> (r: u32)
    requires
        0 < n < 32,
    ensures
        r == spec_rotr32(x, n),
{
    (x >> n) | (x << (32u32 - n))
}

fn ch(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_ch(x, y, z),
{
    (x & y) ^ ((!x) & z)
}

fn maj(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_maj(x, y, z),
{
    (x & y) ^ (x & z) ^ (y & z)
}

fn bsig0(x: u32) -> (r: u32)
    ensures
        r == spec_bsig0(x),
{
    rotr32(x, 2u32) ^ rotr32(x, 13u32) ^ rotr32(x, 22u32)
}

fn bsig1(x: u32) -> (r: u32)
    ensures
        r == spec_bsig1(x),
{
    rotr32(x, 6u32) ^ rotr32(x, 11u32) ^ rotr32(x, 25u32)
}

fn ssig0(x: u32) -> (r: u32)
    ensures
        r == spec_ssig0(x),
{
    rotr32(x, 7u32) ^ rotr32(x, 18u32) ^ (x >> 3u32)
}

fn ssig1(x: u32) -> (r: u32)
    ensures
        r == spec_ssig1(x),
{
    rotr32(x, 17u32) ^ rotr32(x, 19u32) ^ (x >> 10u32)
}

fn load_be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> (w: u32)
    ensures
        w == spec_be_u32(b0, b1, b2, b3),
{
    ((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)
}

fn get_padded_byte(msg: &[u8], idx: usize, plen: usize) -> (b: u8)
    requires
        msg@.len() <= MAX_SHA256_MSG_LEN,
        plen as int == spec_pad_len(msg@.len() as int),
        idx < plen,
    ensures
        b == spec_padded_byte(msg@, idx as int),
{
    let mlen = msg.len();
    if idx < mlen {
        msg[idx]
    } else if idx == mlen {
        0x80u8
    } else if idx < plen - 8 {
        0u8
    } else {
        let bit_len: u64 = (mlen as u64) * 8u64;
        let byte_pos: usize = (plen - 1) - idx;
        let shift: u64 = (byte_pos as u64) * 8u64;
        ((bit_len >> shift) & 0xFFu64) as u8
    }
}

fn compress_block(h_state: &mut [u32; 8], msg: &[u8], blk: usize, plen: usize)
    requires
        msg@.len() <= MAX_SHA256_MSG_LEN,
        plen as int == spec_pad_len(msg@.len() as int),
        (blk as int) < spec_num_blocks(msg@.len() as int),
    ensures
        final(h_state)@ =~= spec_compress_block(old(h_state)@, msg@, blk as int),
{
    let mut w = [0u32; 64];
    let mut t: usize = 0;
    while t < 16
        invariant
            0 <= t <= 16,
            msg@.len() <= MAX_SHA256_MSG_LEN,
            plen as int == spec_pad_len(msg@.len() as int),
            (blk as int) < spec_num_blocks(msg@.len() as int),
            forall|j: int| 0 <= j < t ==> w@[j] == spec_block_word(msg@, blk as int, j),
        decreases 16 - t,
    {
        let base: usize = blk * 64 + t * 4;
        let b0 = get_padded_byte(msg, base, plen);
        let b1 = get_padded_byte(msg, base + 1, plen);
        let b2 = get_padded_byte(msg, base + 2, plen);
        let b3 = get_padded_byte(msg, base + 3, plen);
        w[t] = load_be_u32(b0, b1, b2, b3);
        t = t + 1;
    }

    while t < 64
        invariant
            16 <= t <= 64,
            msg@.len() <= MAX_SHA256_MSG_LEN,
            plen as int == spec_pad_len(msg@.len() as int),
            (blk as int) < spec_num_blocks(msg@.len() as int),
            forall|j: int| 0 <= j < t ==> w@[j] == spec_block_word(msg@, blk as int, j),
        decreases 64 - t,
    {
        let s1 = ssig1(w[t - 2]);
        let s0 = ssig0(w[t - 15]);
        w[t] = add32(add32(add32(s1, w[t - 7]), s0), w[t - 16]);
        t = t + 1;
    }

    let mut a = h_state[0];
    let mut b = h_state[1];
    let mut c = h_state[2];
    let mut d = h_state[3];
    let mut e = h_state[4];
    let mut f = h_state[5];
    let mut g = h_state[6];
    let mut h = h_state[7];

    let mut r: usize = 0;
    while r < 64
        invariant
            0 <= r <= 64,
            forall|j: int| 0 <= j < 64 ==> w@[j] == spec_block_word(msg@, blk as int, j),
            (a, b, c, d, e, f, g, h) == spec_compress_rounds(old(h_state)@, msg@, blk as int, r as int),
        decreases 64 - r,
    {
        let t1 = add32(
            add32(
                add32(add32(h, bsig1(e)), ch(e, f, g)),
                SHA256_K[r],
            ),
            w[r],
        );
        let t2 = add32(bsig0(a), maj(a, b, c));
        h = g;
        g = f;
        f = e;
        e = add32(d, t1);
        d = c;
        c = b;
        b = a;
        a = add32(t1, t2);
        r = r + 1;
    }

    h_state[0] = add32(h_state[0], a);
    h_state[1] = add32(h_state[1], b);
    h_state[2] = add32(h_state[2], c);
    h_state[3] = add32(h_state[3], d);
    h_state[4] = add32(h_state[4], e);
    h_state[5] = add32(h_state[5], f);
    h_state[6] = add32(h_state[6], g);
    h_state[7] = add32(h_state[7], h);
}

/// Computes the FIPS 180-4 SHA-256 digest of `msg`.
/// Gate 8 total (0 `requires`): exact specification refinement for all `msg.len() <= MAX_SHA256_MSG_LEN`.
pub fn sha256_bytes(msg: &[u8]) -> (out: Sha256Digest)
    ensures
        msg@.len() <= MAX_SHA256_MSG_LEN ==> out.words_spec() =~= spec_sha256(msg@),
        msg@.len() > MAX_SHA256_MSG_LEN ==> out == Sha256Digest::ZERO,
{
    if msg.len() > MAX_SHA256_MSG_LEN {
        return Sha256Digest::ZERO;
    }
    let nblocks: usize = (msg.len() + 9 + 63) / 64;
    let plen: usize = nblocks * 64;
    let mut h_state: [u32; 8] = SHA256_IV;

    let mut blk: usize = 0;
    while blk < nblocks
        invariant
            0 <= blk <= nblocks,
            msg@.len() <= MAX_SHA256_MSG_LEN,
            nblocks as int == spec_num_blocks(msg@.len() as int),
            plen as int == spec_pad_len(msg@.len() as int),
            h_state@ =~= spec_sha256_blocks(msg@, blk as int),
        decreases nblocks - blk,
    {
        compress_block(&mut h_state, msg, blk, plen);
        blk = blk + 1;
    }

    Sha256Digest { words: h_state }
}

/// Runtime FIPS 180-4 NIST Known-Answer Test (`""` and `"abc"`).
/// Gate 8 total (0 `requires`). Called both by `build self-test` and live kernel boot!
pub fn verify_nist_sha256_vectors() -> (ok: bool)
    ensures
        ok ==> (
            spec_sha256(Seq::<u8>::empty()) =~= seq![
                0xe3b0_c442u32, 0x98fc_1c14u32, 0x9afb_f4c8u32, 0x996f_b924u32,
                0x27ae_41e4u32, 0x649b_934cu32, 0xa495_991bu32, 0x7852_b855u32,
            ]
        ),
{
    let empty: [u8; 0] = [];
    let d_empty = sha256_bytes(&empty);
    let exp_empty = Sha256Digest {
        words: [
            0xe3b0_c442, 0x98fc_1c14, 0x9afb_f4c8, 0x996f_b924,
            0x27ae_41e4, 0x649b_934c, 0xa495_991b, 0x7852_b855,
        ],
    };
    if !d_empty.eq_digest(&exp_empty) {
        return false;
    }

    let abc: [u8; 3] = [0x61, 0x62, 0x63];
    let d_abc = sha256_bytes(&abc);
    let exp_abc = Sha256Digest {
        words: [
            0xba78_16bf, 0x8f01_cfea, 0x4141_40de, 0x5dae_2223,
            0xb003_61a3, 0x9617_7a9c, 0xb410_ff61, 0xf200_15ad,
        ],
    };
    if !d_abc.eq_digest(&exp_abc) {
        return false;
    }

    proof {
        assert(empty@ =~= Seq::<u8>::empty());
        assert(d_empty.words@ =~= exp_empty.words@);
    }
    true
}

// ===========================================================================
// Phase 15C — Verified RFC 2104 / RFC 4231 HMAC-SHA256 & Constant-Time Tag Eq
// ===========================================================================

pub const MAX_HMAC_MSG_LEN: usize = 256;

#[verifier::opaque]
pub open spec fn spec_digest_bytes(words: Seq<u32>) -> Seq<u8> {
    Seq::new(32nat, |i: int| {
        let w = words[i / 4];
        let shift = ((3 - (i % 4)) * 8) as u32;
        ((w >> shift) & 0xFFu32) as u8
    })
}

/// Converts a `Sha256Digest` into big-endian 32-byte array. Gate 8 total.
#[inline(never)]
pub fn digest_to_be_bytes(d: &Sha256Digest) -> (out: [u8; 32])
    ensures
        out@ =~= spec_digest_bytes(d.words@),
{
    proof {
        reveal(spec_digest_bytes);
    }
    let mut out: [u8; 32] = [0u8; 32];
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            forall|k: int| 0 <= k < (i * 4) as int ==> out@[k] == spec_digest_bytes(d.words@)[k],
        decreases 8 - i,
    {
        let w = d.words[i];
        out[i * 4] = ((w >> 24u32) & 0xFFu32) as u8;
        out[i * 4 + 1] = ((w >> 16u32) & 0xFFu32) as u8;
        out[i * 4 + 2] = ((w >> 8u32) & 0xFFu32) as u8;
        out[i * 4 + 3] = (w & 0xFFu32) as u8;
        proof {
            reveal(spec_digest_bytes);
            let base = (i * 4) as int;
            assert(base / 4 == i as int && base % 4 == 0);
            assert((base + 1) / 4 == i as int && (base + 1) % 4 == 1);
            assert((base + 2) / 4 == i as int && (base + 2) % 4 == 2);
            assert((base + 3) / 4 == i as int && (base + 3) % 4 == 3);
            assert(((w >> 0u32) & 0xFFu32) == (w & 0xFFu32)) by (bit_vector);
        }
        i = i + 1;
    }
    proof {
        reveal(spec_digest_bytes);
    }
    out
}

/// Branchless bitwise 32-byte constant-time equality (`ok <==> a@ == b@`). Gate 8 total.
pub fn ct_eq_32_pure(a: &[u8; 32], b: &[u8; 32]) -> (ok: bool)
    ensures
        ok <==> a@ =~= b@,
{
    let mut diff: u8 = 0u8;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|j: int| 0 <= j < i as int ==> a@[j] == b@[j]),
        decreases 32 - i,
    {
        let ai = a[i];
        let bi = b[i];
        let x = ai ^ bi;
        let prev = diff;
        diff = prev | x;
        proof {
            assert(((prev | x) == 0u8) <==> (prev == 0u8 && x == 0u8)) by (bit_vector);
            assert((ai ^ bi) == 0u8 <==> ai == bi) by (bit_vector);
        }
        i = i + 1;
    }
    diff == 0u8
}

#[verifier::opaque]
pub open spec fn spec_hmac_inner_input(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    Seq::new(64nat + msg.len(), |i: int| {
        if i < 32 {
            key[i] ^ 0x36u8
        } else if i < 64 {
            0x36u8
        } else {
            msg[i - 64]
        }
    })
}

#[verifier::opaque]
pub open spec fn spec_hmac_outer_input(key: Seq<u8>, inner_bytes: Seq<u8>) -> Seq<u8> {
    Seq::new(96nat, |i: int| {
        if i < 32 {
            key[i] ^ 0x5cu8
        } else if i < 64 {
            0x5cu8
        } else {
            inner_bytes[i - 64]
        }
    })
}

#[verifier::opaque]
pub open spec fn spec_hmac_sha256_32(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    let inner_d = spec_sha256(spec_hmac_inner_input(key, msg));
    let inner_b = spec_digest_bytes(inner_d);
    let outer_d = spec_sha256(spec_hmac_outer_input(key, inner_b));
    spec_digest_bytes(outer_d)
}

/// Computes RFC 2104 HMAC-SHA256 for a 32-byte key and `msg.len() <= MAX_HMAC_MSG_LEN` (`256 B`).
/// Gate 8 total: returns `[0u8; 32]` if `msg.len() > MAX_HMAC_MSG_LEN`, else exact RFC 2104 digest,
/// and clears local `inner_buf`, `outer_buf`, and `inner_b` temporaries before returning.
pub fn hmac_sha256_32(key: &[u8; 32], msg: &[u8]) -> (mac: [u8; 32])
    ensures
        msg@.len() <= MAX_HMAC_MSG_LEN ==> mac@ =~= spec_hmac_sha256_32(key@, msg@),
{
    let n = msg.len();
    if n > MAX_HMAC_MSG_LEN {
        return [0u8; 32];
    }
    let mut inner_buf: [u8; 320] = [0u8; 320];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i as int ==> inner_buf@[k] == (key@[k] ^ 0x36u8),
        decreases 32 - i,
    {
        inner_buf[i] = key[i] ^ 0x36u8;
        i = i + 1;
    }
    while i < 64
        invariant
            32 <= i <= 64,
            forall|k: int| 0 <= k < 32 ==> inner_buf@[k] == (key@[k] ^ 0x36u8),
            forall|k: int| 32 <= k < i as int ==> inner_buf@[k] == 0x36u8,
        decreases 64 - i,
    {
        inner_buf[i] = 0x36u8;
        i = i + 1;
    }
    let mut m: usize = 0;
    while m < n
        invariant
            0 <= m <= n,
            n == msg@.len(),
            n <= MAX_HMAC_MSG_LEN,
            forall|k: int| 0 <= k < 32 ==> inner_buf@[k] == (key@[k] ^ 0x36u8),
            forall|k: int| 32 <= k < 64 ==> inner_buf@[k] == 0x36u8,
            forall|k: int| 0 <= k < m as int ==> inner_buf@[64 + k] == msg@[k],
        decreases n - m,
    {
        inner_buf[64 + m] = msg[m];
        m = m + 1;
    }
    let inner_slice = &inner_buf[..64 + n];
    proof {
        reveal(spec_hmac_inner_input);
        assert(inner_slice@ =~= spec_hmac_inner_input(key@, msg@));
    }
    let inner_d = sha256_bytes(inner_slice);
    let mut inner_b = digest_to_be_bytes(&inner_d);

    let mut outer_buf: [u8; 96] = [0u8; 96];
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
            forall|k: int| 0 <= k < j as int ==> outer_buf@[k] == (key@[k] ^ 0x5cu8),
        decreases 32 - j,
    {
        outer_buf[j] = key[j] ^ 0x5cu8;
        j = j + 1;
    }
    while j < 64
        invariant
            32 <= j <= 64,
            forall|k: int| 0 <= k < 32 ==> outer_buf@[k] == (key@[k] ^ 0x5cu8),
            forall|k: int| 32 <= k < j as int ==> outer_buf@[k] == 0x5cu8,
        decreases 64 - j,
    {
        outer_buf[j] = 0x5cu8;
        j = j + 1;
    }
    let mut b: usize = 0;
    while b < 32
        invariant
            0 <= b <= 32,
            forall|k: int| 0 <= k < 32 ==> outer_buf@[k] == (key@[k] ^ 0x5cu8),
            forall|k: int| 32 <= k < 64 ==> outer_buf@[k] == 0x5cu8,
            forall|k: int| 0 <= k < b as int ==> outer_buf@[64 + k] == inner_b@[k],
        decreases 32 - b,
    {
        outer_buf[64 + b] = inner_b[b];
        b = b + 1;
    }
    proof {
        reveal(spec_hmac_outer_input);
        assert(outer_buf@ =~= spec_hmac_outer_input(key@, inner_b@));
    }
    let outer_d = sha256_bytes(&outer_buf);
    let mac = digest_to_be_bytes(&outer_d);

    // Clear key-derived inner/outer pad temporaries before returning.
    let mut z: usize = 0;
    while z < 320
        invariant 0 <= z <= 320,
        decreases 320 - z,
    {
        inner_buf[z] = 0u8;
        z = z + 1;
    }
    z = 0;
    while z < 96
        invariant 0 <= z <= 96,
        decreases 96 - z,
    {
        outer_buf[z] = 0u8;
        z = z + 1;
    }
    z = 0;
    while z < 32
        invariant 0 <= z <= 32,
        decreases 32 - z,
    {
        inner_b[z] = 0u8;
        z = z + 1;
    }
    proof {
        reveal(spec_hmac_sha256_32);
    }
    mac
}

/// Official RFC 4231 Test Case 1 & Test Case 2 HMAC-SHA256 Known-Answer Tests.
/// (In RFC 2104, any key <= 64 B is zero-padded to 64 B, so zero-padding a 20 B / 4 B key to 32 B
/// produces the exact same 64-byte key block `K_0`.) Gate 8 total.
pub fn verify_rfc4231_hmac_kat() -> (ok: bool) {
    // Test Case 1: key = 0x0b * 20, msg = "Hi There"
    let key1: [u8; 32] = [
        0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b,
        0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b,
        0x0b, 0x0b, 0x0b, 0x0b, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    ];
    let msg1: [u8; 8] = [0x48, 0x69, 0x20, 0x54, 0x68, 0x65, 0x72, 0x65];
    let exp1: [u8; 32] = [
        0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53,
        0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b, 0xf1, 0x2b,
        0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7,
        0x26, 0xe9, 0x37, 0x6c, 0x2e, 0x32, 0xcf, 0xf7,
    ];
    let got1 = hmac_sha256_32(&key1, &msg1);
    if !ct_eq_32_pure(&got1, &exp1) {
        return false;
    }

    // Test Case 2: key = "Jefe", msg = "what do ya want for nothing?"
    let key2: [u8; 32] = [
        0x4a, 0x65, 0x66, 0x65, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    ];
    let msg2: [u8; 28] = [
        0x77, 0x68, 0x61, 0x74, 0x20, 0x64, 0x6f, 0x20,
        0x79, 0x61, 0x20, 0x77, 0x61, 0x6e, 0x74, 0x20,
        0x66, 0x6f, 0x72, 0x20, 0x6e, 0x6f, 0x74, 0x68,
        0x69, 0x6e, 0x67, 0x3f,
    ];
    let exp2: [u8; 32] = [
        0x5b, 0xdc, 0xc1, 0x46, 0xbf, 0x60, 0x75, 0x4e,
        0x6a, 0x04, 0x24, 0x26, 0x08, 0x95, 0x75, 0xc7,
        0x5a, 0x00, 0x3f, 0x08, 0x9d, 0x27, 0x39, 0x83,
        0x9d, 0xec, 0x58, 0xb9, 0x64, 0xec, 0x38, 0x43,
    ];
    let got2 = hmac_sha256_32(&key2, &msg2);
    ct_eq_32_pure(&got2, &exp2)
}

} // verus!
