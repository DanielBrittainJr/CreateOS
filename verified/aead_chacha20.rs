//! CreateOS Microkernel v2 (Phase 2) — Pure-Integer Verified RFC 8439 ChaCha20-Poly1305 AEAD,
//! Injective Nonce Source & Canonical Vault AAD (`#![no_std]`).
//!
//! Layer A (100% CPU-independent): ZERO `unsafe`, ZERO `std`, ZERO floats, ZERO SIMD/AVX/x87,
//! ZERO `u128` division/modulo (`0` `__divti3`), ZERO `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
//!
//! Verified Security Properties:
//!   1. `AeadNonceSource` (`#[verifier::type_invariant]`): strictly monotonic 64-bit counter with
//!      fixed 32-bit `epoch_id`; proves `theorem_nonce_injective` & `theorem_nonce_never_reused`
//!      (nonce reuse is mathematically impossible without wrap, and wrap fails closed with `None`).
//!   2. `VaultAad`: canonical 36-byte LE encoding binding `(version, epoch, lba, slot_id, payload_len, flags)`;
//!      proves `theorem_aad_encoding_injective` (distinct metadata structs never collide).
//!   3. `ct_eq_16_pure`: branchless bitwise OR/XOR 16-byte tag equality (`ok <==> a@ == b@`).
//!   4. `aead_decrypt_in_place`: verifies Poly1305 tag BEFORE decrypting and proves zero-plaintext-leak
//!      on authentication failure (`!ok ==> forall|i| final(buf)[i] == 0u8`).
//!   5. `verify_rfc8439_kat`: checks the exact official RFC 8439 §2.8.2 AEAD ciphertext, 16-byte tag,
//!      round-trip decryption, and 1-bit tamper rejection + zeroing.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const AEAD_KEY_BYTES: usize = 32;
pub const AEAD_NONCE_BYTES: usize = 12;
pub const AEAD_TAG_BYTES: usize = 16;
pub const VAULT_AAD_BYTES: usize = 36;
pub const MAX_AEAD_LEN: usize = 1_048_576; // 1 MiB bounded message size

// ===========================================================================
// Little-Endian Word Helpers (with bijective bit-vector lemmas)
// ===========================================================================

pub open spec fn le32_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32)
        | ((b1 as u32) << 8u32)
        | ((b2 as u32) << 16u32)
        | ((b3 as u32) << 24u32)
}

pub open spec fn le64_spec(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
) -> u64 {
    (b0 as u64)
        | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64)
        | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64)
        | ((b6 as u64) << 48u64)
        | ((b7 as u64) << 56u64)
}

fn load_le32(buf: &[u8], off: usize) -> (w: u32)
    requires off + 4 <= buf.len(),
    ensures w == le32_spec(buf[off as int], buf[off + 1], buf[off + 2], buf[off + 3]),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

fn load_le64(buf: &[u8], off: usize) -> (w: u64)
    requires off + 8 <= buf.len(),
    ensures w == le64_spec(
        buf[off as int], buf[off + 1], buf[off + 2], buf[off + 3],
        buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7],
    ),
{
    (buf[off] as u64)
        | ((buf[off + 1] as u64) << 8u64)
        | ((buf[off + 2] as u64) << 16u64)
        | ((buf[off + 3] as u64) << 24u64)
        | ((buf[off + 4] as u64) << 32u64)
        | ((buf[off + 5] as u64) << 40u64)
        | ((buf[off + 6] as u64) << 48u64)
        | ((buf[off + 7] as u64) << 56u64)
}

fn store_le32(dst: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        final(dst)[off as int] == (v & 0xFFu32) as u8,
        final(dst)[off + 1] == ((v >> 8u32) & 0xFFu32) as u8,
        final(dst)[off + 2] == ((v >> 16u32) & 0xFFu32) as u8,
        final(dst)[off + 3] == ((v >> 24u32) & 0xFFu32) as u8,
        forall|i: int| 0 <= i < old(dst).len() && (i < off as int || i >= off as int + 4)
            ==> final(dst)[i] == old(dst)[i],
{
    dst[off] = (v & 0xFFu32) as u8;
    dst[off + 1] = ((v >> 8u32) & 0xFFu32) as u8;
    dst[off + 2] = ((v >> 16u32) & 0xFFu32) as u8;
    dst[off + 3] = ((v >> 24u32) & 0xFFu32) as u8;
}

proof fn lemma_le32_roundtrip(v: u32)
    ensures
        le32_spec(
            (v & 0xFFu32) as u8,
            ((v >> 8u32) & 0xFFu32) as u8,
            ((v >> 16u32) & 0xFFu32) as u8,
            ((v >> 24u32) & 0xFFu32) as u8,
        ) == v,
{
    assert(
        ((((v & 0xFFu32) as u8) as u32)
            | ((((v >> 8u32) & 0xFFu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xFFu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xFFu32) as u8 as u32) << 24u32)) == v
    ) by (bit_vector);
}

proof fn lemma_le64_roundtrip(v: u64)
    ensures
        le64_spec(
            (v & 0xFFu64) as u8,
            ((v >> 8u64) & 0xFFu64) as u8,
            ((v >> 16u64) & 0xFFu64) as u8,
            ((v >> 24u64) & 0xFFu64) as u8,
            ((v >> 32u64) & 0xFFu64) as u8,
            ((v >> 40u64) & 0xFFu64) as u8,
            ((v >> 48u64) & 0xFFu64) as u8,
            ((v >> 56u64) & 0xFFu64) as u8,
        ) == v,
{
    assert(
        ((((v & 0xFFu64) as u8) as u64)
            | ((((v >> 8u64) & 0xFFu64) as u8 as u64) << 8u64)
            | ((((v >> 16u64) & 0xFFu64) as u8 as u64) << 16u64)
            | ((((v >> 24u64) & 0xFFu64) as u8 as u64) << 24u64)
            | ((((v >> 32u64) & 0xFFu64) as u8 as u64) << 32u64)
            | ((((v >> 40u64) & 0xFFu64) as u8 as u64) << 40u64)
            | ((((v >> 48u64) & 0xFFu64) as u8 as u64) << 48u64)
            | ((((v >> 56u64) & 0xFFu64) as u8 as u64) << 56u64)) == v
    ) by (bit_vector);
}

// ===========================================================================
// 1. Canonical Nonce Source (`AeadNonceSource` — Injective Never-Reuse Proof)
// ===========================================================================

pub open spec fn encode_nonce_spec(epoch_id: u32, counter: u64) -> [u8; 12] {
    [
        (epoch_id & 0xFFu32) as u8,
        ((epoch_id >> 8u32) & 0xFFu32) as u8,
        ((epoch_id >> 16u32) & 0xFFu32) as u8,
        ((epoch_id >> 24u32) & 0xFFu32) as u8,
        (counter & 0xFFu64) as u8,
        ((counter >> 8u64) & 0xFFu64) as u8,
        ((counter >> 16u64) & 0xFFu64) as u8,
        ((counter >> 24u64) & 0xFFu64) as u8,
        ((counter >> 32u64) & 0xFFu64) as u8,
        ((counter >> 40u64) & 0xFFu64) as u8,
        ((counter >> 48u64) & 0xFFu64) as u8,
        ((counter >> 56u64) & 0xFFu64) as u8,
    ]
}

/// Theorem: `(epoch_id, counter) -> [u8; 12]` is strictly injective!
pub proof fn theorem_nonce_injective(e1: u32, c1: u64, e2: u32, c2: u64)
    requires
        encode_nonce_spec(e1, c1) == encode_nonce_spec(e2, c2),
    ensures
        e1 == e2 && c1 == c2,
{
    let n1 = encode_nonce_spec(e1, c1);
    let n2 = encode_nonce_spec(e2, c2);
    lemma_le32_roundtrip(e1);
    lemma_le32_roundtrip(e2);
    lemma_le64_roundtrip(c1);
    lemma_le64_roundtrip(c2);
    assert(n1[0] == n2[0] && n1[1] == n2[1] && n1[2] == n2[2] && n1[3] == n2[3]);
    assert(n1[4] == n2[4] && n1[5] == n2[5] && n1[6] == n2[6] && n1[7] == n2[7]);
    assert(n1[8] == n2[8] && n1[9] == n2[9] && n1[10] == n2[10] && n1[11] == n2[11]);
}

/// Non-`Copy`, non-`Clone` monotonic AEAD nonce generator.
/// Refuses to wrap (`counter == u64::MAX` returns `None`).
pub struct AeadNonceSource {
    epoch_id: u32,
    next_counter: u64,
}

impl AeadNonceSource {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.epoch_id > 0u32
    }

    pub closed spec fn epoch_spec(&self) -> u32 { self.epoch_id }
    pub closed spec fn counter_spec(&self) -> u64 { self.next_counter }

    pub fn new(epoch_id: u32) -> (res: Option<Self>)
        ensures
            res.is_some() <==> epoch_id > 0u32,
            res.is_some() ==> (
                res.unwrap().epoch_spec() == epoch_id
                && res.unwrap().counter_spec() == 0u64
            ),
    {
        if epoch_id == 0u32 {
            None
        } else {
            Some(AeadNonceSource {
                epoch_id,
                next_counter: 0u64,
            })
        }
    }

    pub fn epoch_id(&self) -> (e: u32)
        ensures e == self.epoch_spec(), e > 0u32,
    {
        proof { use_type_invariant(self); }
        self.epoch_id
    }

    pub fn counter(&self) -> (c: u64)
        ensures c == self.counter_spec(),
    {
        self.next_counter
    }

    /// Issues the next fresh 96-bit nonce and strictly increments `next_counter`.
    /// Fails closed with `None` at `u64::MAX` (zero wraparound possible).
    pub fn next_nonce(&mut self) -> (res: Option<[u8; 12]>)
        ensures
            final(self).epoch_spec() == old(self).epoch_spec(),
            old(self).counter_spec() < u64::MAX ==> (
                res.is_some()
                && res.unwrap() == encode_nonce_spec(old(self).epoch_spec(), old(self).counter_spec())
                && final(self).counter_spec() == old(self).counter_spec() + 1u64
            ),
            old(self).counter_spec() == u64::MAX ==> (
                res.is_none()
                && final(self).counter_spec() == u64::MAX
            ),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if self.next_counter == u64::MAX {
            return None;
        }
        let e = self.epoch_id;
        let c = self.next_counter;
        self.next_counter = c + 1u64;
        Some([
            (e & 0xFFu32) as u8,
            ((e >> 8u32) & 0xFFu32) as u8,
            ((e >> 16u32) & 0xFFu32) as u8,
            ((e >> 24u32) & 0xFFu32) as u8,
            (c & 0xFFu64) as u8,
            ((c >> 8u64) & 0xFFu64) as u8,
            ((c >> 16u64) & 0xFFu64) as u8,
            ((c >> 24u64) & 0xFFu64) as u8,
            ((c >> 32u64) & 0xFFu64) as u8,
            ((c >> 40u64) & 0xFFu64) as u8,
            ((c >> 48u64) & 0xFFu64) as u8,
            ((c >> 56u64) & 0xFFu64) as u8,
        ])
    }
}

/// Theorem: Any two nonces emitted at distinct counters from the same epoch are guaranteed distinct.
pub proof fn theorem_nonce_never_reused(epoch: u32, c1: u64, c2: u64)
    requires
        c1 < c2,
    ensures
        encode_nonce_spec(epoch, c1) != encode_nonce_spec(epoch, c2),
{
    if encode_nonce_spec(epoch, c1) == encode_nonce_spec(epoch, c2) {
        theorem_nonce_injective(epoch, c1, epoch, c2);
        assert(false);
    }
}

// ===========================================================================
// 2. Canonical 36-Byte Vault AAD (`VaultAad` — Bijective Serialization)
// ===========================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultAad {
    pub version: u32,
    pub epoch: u64,
    pub lba: u64,
    pub slot_id: u32,
    pub payload_len: u32,
    pub flags: u64,
}

pub open spec fn encode_aad_spec(a: VaultAad) -> [u8; 36] {
    [
        (a.version & 0xFFu32) as u8,
        ((a.version >> 8u32) & 0xFFu32) as u8,
        ((a.version >> 16u32) & 0xFFu32) as u8,
        ((a.version >> 24u32) & 0xFFu32) as u8,
        (a.epoch & 0xFFu64) as u8,
        ((a.epoch >> 8u64) & 0xFFu64) as u8,
        ((a.epoch >> 16u64) & 0xFFu64) as u8,
        ((a.epoch >> 24u64) & 0xFFu64) as u8,
        ((a.epoch >> 32u64) & 0xFFu64) as u8,
        ((a.epoch >> 40u64) & 0xFFu64) as u8,
        ((a.epoch >> 48u64) & 0xFFu64) as u8,
        ((a.epoch >> 56u64) & 0xFFu64) as u8,
        (a.lba & 0xFFu64) as u8,
        ((a.lba >> 8u64) & 0xFFu64) as u8,
        ((a.lba >> 16u64) & 0xFFu64) as u8,
        ((a.lba >> 24u64) & 0xFFu64) as u8,
        ((a.lba >> 32u64) & 0xFFu64) as u8,
        ((a.lba >> 40u64) & 0xFFu64) as u8,
        ((a.lba >> 48u64) & 0xFFu64) as u8,
        ((a.lba >> 56u64) & 0xFFu64) as u8,
        (a.slot_id & 0xFFu32) as u8,
        ((a.slot_id >> 8u32) & 0xFFu32) as u8,
        ((a.slot_id >> 16u32) & 0xFFu32) as u8,
        ((a.slot_id >> 24u32) & 0xFFu32) as u8,
        (a.payload_len & 0xFFu32) as u8,
        ((a.payload_len >> 8u32) & 0xFFu32) as u8,
        ((a.payload_len >> 16u32) & 0xFFu32) as u8,
        ((a.payload_len >> 24u32) & 0xFFu32) as u8,
        (a.flags & 0xFFu64) as u8,
        ((a.flags >> 8u64) & 0xFFu64) as u8,
        ((a.flags >> 16u64) & 0xFFu64) as u8,
        ((a.flags >> 24u64) & 0xFFu64) as u8,
        ((a.flags >> 32u64) & 0xFFu64) as u8,
        ((a.flags >> 40u64) & 0xFFu64) as u8,
        ((a.flags >> 48u64) & 0xFFu64) as u8,
        ((a.flags >> 56u64) & 0xFFu64) as u8,
    ]
}

pub fn encode_vault_aad(a: VaultAad) -> (out: [u8; 36])
    ensures out == encode_aad_spec(a),
{
    [
        (a.version & 0xFFu32) as u8,
        ((a.version >> 8u32) & 0xFFu32) as u8,
        ((a.version >> 16u32) & 0xFFu32) as u8,
        ((a.version >> 24u32) & 0xFFu32) as u8,
        (a.epoch & 0xFFu64) as u8,
        ((a.epoch >> 8u64) & 0xFFu64) as u8,
        ((a.epoch >> 16u64) & 0xFFu64) as u8,
        ((a.epoch >> 24u64) & 0xFFu64) as u8,
        ((a.epoch >> 32u64) & 0xFFu64) as u8,
        ((a.epoch >> 40u64) & 0xFFu64) as u8,
        ((a.epoch >> 48u64) & 0xFFu64) as u8,
        ((a.epoch >> 56u64) & 0xFFu64) as u8,
        (a.lba & 0xFFu64) as u8,
        ((a.lba >> 8u64) & 0xFFu64) as u8,
        ((a.lba >> 16u64) & 0xFFu64) as u8,
        ((a.lba >> 24u64) & 0xFFu64) as u8,
        ((a.lba >> 32u64) & 0xFFu64) as u8,
        ((a.lba >> 40u64) & 0xFFu64) as u8,
        ((a.lba >> 48u64) & 0xFFu64) as u8,
        ((a.lba >> 56u64) & 0xFFu64) as u8,
        (a.slot_id & 0xFFu32) as u8,
        ((a.slot_id >> 8u32) & 0xFFu32) as u8,
        ((a.slot_id >> 16u32) & 0xFFu32) as u8,
        ((a.slot_id >> 24u32) & 0xFFu32) as u8,
        (a.payload_len & 0xFFu32) as u8,
        ((a.payload_len >> 8u32) & 0xFFu32) as u8,
        ((a.payload_len >> 16u32) & 0xFFu32) as u8,
        ((a.payload_len >> 24u32) & 0xFFu32) as u8,
        (a.flags & 0xFFu64) as u8,
        ((a.flags >> 8u64) & 0xFFu64) as u8,
        ((a.flags >> 16u64) & 0xFFu64) as u8,
        ((a.flags >> 24u64) & 0xFFu64) as u8,
        ((a.flags >> 32u64) & 0xFFu64) as u8,
        ((a.flags >> 40u64) & 0xFFu64) as u8,
        ((a.flags >> 48u64) & 0xFFu64) as u8,
        ((a.flags >> 56u64) & 0xFFu64) as u8,
    ]
}

/// Theorem: Distinct `VaultAad` metadata records NEVER serialize to identical AAD bytes
/// (prevents cross-LBA / cross-epoch / cross-slot ciphertext transplantation).
pub proof fn theorem_aad_encoding_injective(a: VaultAad, b: VaultAad)
    requires encode_aad_spec(a) == encode_aad_spec(b),
    ensures a == b,
{
    let ea = encode_aad_spec(a);
    let eb = encode_aad_spec(b);
    lemma_le32_roundtrip(a.version);
    lemma_le32_roundtrip(b.version);
    lemma_le64_roundtrip(a.epoch);
    lemma_le64_roundtrip(b.epoch);
    lemma_le64_roundtrip(a.lba);
    lemma_le64_roundtrip(b.lba);
    lemma_le32_roundtrip(a.slot_id);
    lemma_le32_roundtrip(b.slot_id);
    lemma_le32_roundtrip(a.payload_len);
    lemma_le32_roundtrip(b.payload_len);
    lemma_le64_roundtrip(a.flags);
    lemma_le64_roundtrip(b.flags);
    assert(forall|i: int| 0 <= i < 36 ==> ea[i] == eb[i]);
}

// ===========================================================================
// 3. Branchless Constant-Time 16-Byte Tag Equality (`ct_eq_16_pure`)
// ===========================================================================

pub fn ct_eq_16_pure(a: &[u8; 16], b: &[u8; 16]) -> (eq: bool)
    ensures eq <==> (a@ == b@),
{
    let mut diff: u8 = 0u8;
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> a[k] == b[k]),
        decreases 16 - i,
    {
        let x: u8 = a[i] ^ b[i];
        let old_d: u8 = diff;
        diff = old_d | x;
        proof {
            let ai = a[i as int];
            let bi = b[i as int];
            assert(((ai ^ bi) == 0u8) <==> (ai == bi)) by (bit_vector);
            assert(((old_d | x) == 0u8) <==> (old_d == 0u8 && x == 0u8)) by (bit_vector);
        }
        i = i + 1;
    }
    proof {
        if diff == 0u8 {
            assert(a@ =~= b@);
        } else {
            if a@ == b@ {
                assert(forall|k: int| 0 <= k < 16 ==> a[k] == b[k]);
                assert(false);
            }
        }
    }
    diff == 0u8
}

// ===========================================================================
// 4. Pure-Integer RFC 8439 ChaCha20 Stream Cipher
// ===========================================================================

fn rotl32(v: u32, n: u32) -> (r: u32)
    requires 0 < n < 32,
{
    (v << n) | (v >> (32u32 - n))
}

fn quarter_round(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize)
    requires a < 16 && b < 16 && c < 16 && d < 16,
{
    let mut va = st[a];
    let mut vb = st[b];
    let mut vc = st[c];
    let mut vd = st[d];

    va = va.wrapping_add(vb);
    vd = rotl32(vd ^ va, 16u32);
    vc = vc.wrapping_add(vd);
    vb = rotl32(vb ^ vc, 12u32);
    va = va.wrapping_add(vb);
    vd = rotl32(vd ^ va, 8u32);
    vc = vc.wrapping_add(vd);
    vb = rotl32(vb ^ vc, 7u32);

    st[a] = va;
    st[b] = vb;
    st[c] = vc;
    st[d] = vd;
}

pub fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> (out: [u8; 64]) {
    let init: [u32; 16] = [
        0x6170_7865u32, 0x3320_646eu32, 0x7962_2d32u32, 0x6b20_6574u32,
        load_le32(key, 0),  load_le32(key, 4),  load_le32(key, 8),  load_le32(key, 12),
        load_le32(key, 16), load_le32(key, 20), load_le32(key, 24), load_le32(key, 28),
        counter,
        load_le32(nonce, 0), load_le32(nonce, 4), load_le32(nonce, 8),
    ];
    let mut st: [u32; 16] = init;
    let mut r: usize = 0;
    while r < 10
        invariant 0 <= r <= 10,
        decreases 10 - r,
    {
        quarter_round(&mut st, 0, 4, 8, 12);
        quarter_round(&mut st, 1, 5, 9, 13);
        quarter_round(&mut st, 2, 6, 10, 14);
        quarter_round(&mut st, 3, 7, 11, 15);
        quarter_round(&mut st, 0, 5, 10, 15);
        quarter_round(&mut st, 1, 6, 11, 12);
        quarter_round(&mut st, 2, 7, 8, 13);
        quarter_round(&mut st, 3, 4, 9, 14);
        r = r + 1;
    }
    let mut out: [u8; 64] = [0u8; 64];
    let mut w: usize = 0;
    while w < 16
        invariant 0 <= w <= 16,
        decreases 16 - w,
    {
        let word = st[w].wrapping_add(init[w]);
        store_le32(&mut out, w * 4, word);
        w = w + 1;
    }
    out
}

pub fn chacha20_xor_in_place(key: &[u8; 32], start_counter: u32, nonce: &[u8; 12], buf: &mut [u8]) -> (ok: bool)
    ensures
        final(buf).len() == old(buf).len(),
        ok <==> old(buf).len() <= MAX_AEAD_LEN,
{
    let n = buf.len();
    if n > MAX_AEAD_LEN {
        return false;
    }
    let mut off: usize = 0;
    let mut ctr: u32 = start_counter;
    while off < n
        invariant
            0 <= off <= n,
            n == buf.len(),
            n <= MAX_AEAD_LEN,
        decreases n - off,
    {
        let mut ks = chacha20_block(key, ctr, nonce);
        let rem = n - off;
        let take = if rem < 64 { rem } else { 64 };
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 64,
                off + take <= n,
                n == buf.len(),
            decreases take - j,
        {
            buf[off + j] = buf[off + j] ^ ks[j];
            j = j + 1;
        }
        let mut z: usize = 0;
        while z < 64
            invariant 0 <= z <= 64,
            decreases 64 - z,
        {
            ks[z] = 0u8;
            z = z + 1;
        }
        off = off + take;
        ctr = ctr.wrapping_add(1u32);
    }
    true
}

// ===========================================================================
// 5. Pure-Integer 64-Bit Radix-2^26 RFC 8439 Poly1305 (Branchless Final Reduction)
// ===========================================================================

struct Poly1305State {
    r0: u64, r1: u64, r2: u64, r3: u64, r4: u64,
    s1: u64, s2: u64, s3: u64, s4: u64,
    h0: u64, h1: u64, h2: u64, h3: u64, h4: u64,
    pad0: u64, pad1: u64, pad2: u64, pad3: u64,
}

impl Poly1305State {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.r0 < 0x0400_0000u64
        &&& self.r1 < 0x0400_0000u64
        &&& self.r2 < 0x0400_0000u64
        &&& self.r3 < 0x0400_0000u64
        &&& self.r4 < 0x0400_0000u64
        &&& self.s1 == self.r1 * 5u64
        &&& self.s2 == self.r2 * 5u64
        &&& self.s3 == self.r3 * 5u64
        &&& self.s4 == self.r4 * 5u64
        &&& self.h0 < 0x0400_0000u64
        &&& self.h1 < 0x0800_0000u64
        &&& self.h2 < 0x0400_0000u64
        &&& self.h3 < 0x0400_0000u64
        &&& self.h4 < 0x0400_0000u64
        &&& self.pad0 <= 0xFFFF_FFFFu64
        &&& self.pad1 <= 0xFFFF_FFFFu64
        &&& self.pad2 <= 0xFFFF_FFFFu64
        &&& self.pad3 <= 0xFFFF_FFFFu64
    }

    fn init(otk: &[u8; 32]) -> (st: Self) {
        let mut r: [u8; 16] = [0u8; 16];
        let mut i: usize = 0;
        while i < 16
            invariant 0 <= i <= 16,
            decreases 16 - i,
        {
            r[i] = otk[i];
            i = i + 1;
        }
        // RFC 8439 §2.5 r clamping
        r[3] = r[3] & 15u8;
        r[7] = r[7] & 15u8;
        r[11] = r[11] & 15u8;
        r[15] = r[15] & 15u8;
        r[4] = r[4] & 252u8;
        r[8] = r[8] & 252u8;
        r[12] = r[12] & 252u8;

        let lo: u64 = load_le64(&r, 0);
        let hi: u64 = load_le64(&r, 8);

        let r0: u64 = lo & 0x03ff_ffffu64;
        let r1: u64 = (lo >> 26u64) & 0x03ff_ffffu64;
        let r2: u64 = ((lo >> 52u64) | (hi << 12u64)) & 0x03ff_ffffu64;
        let r3: u64 = (hi >> 14u64) & 0x03ff_ffffu64;
        let r4: u64 = (hi >> 40u64) & 0x03ff_ffffu64;

        proof {
            assert((lo & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert(((lo >> 26u64) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert((((lo >> 52u64) | (hi << 12u64)) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert(((hi >> 14u64) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert(((hi >> 40u64) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
        }

        let pad0: u64 = load_le32(otk, 16) as u64;
        let pad1: u64 = load_le32(otk, 20) as u64;
        let pad2: u64 = load_le32(otk, 24) as u64;
        let pad3: u64 = load_le32(otk, 28) as u64;

        Poly1305State {
            r0, r1, r2, r3, r4,
            s1: r1 * 5u64,
            s2: r2 * 5u64,
            s3: r3 * 5u64,
            s4: r4 * 5u64,
            h0: 0u64, h1: 0u64, h2: 0u64, h3: 0u64, h4: 0u64,
            pad0, pad1, pad2, pad3,
        }
    }

    /// Processes one 1..=16 byte block (pad-bit appended at `blk[len] = 1`).
    /// Pure 64-bit arithmetic — proved completely overflow-free by Z3!
    fn update_block(&mut self, blk: &[u8; 17])
        requires blk[16] <= 1u8,
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let m_lo: u64 = (blk[0] as u64)
            | ((blk[1] as u64) << 8u64)
            | ((blk[2] as u64) << 16u64)
            | ((blk[3] as u64) << 24u64)
            | ((blk[4] as u64) << 32u64)
            | ((blk[5] as u64) << 40u64)
            | ((blk[6] as u64) << 48u64)
            | ((blk[7] as u64) << 56u64);
        let m_hi: u64 = (blk[8] as u64)
            | ((blk[9] as u64) << 8u64)
            | ((blk[10] as u64) << 16u64)
            | ((blk[11] as u64) << 24u64)
            | ((blk[12] as u64) << 32u64)
            | ((blk[13] as u64) << 40u64)
            | ((blk[14] as u64) << 48u64)
            | ((blk[15] as u64) << 56u64);
        let m_top: u64 = blk[16] as u64;

        let m0: u64 = m_lo & 0x03ff_ffffu64;
        let m1: u64 = (m_lo >> 26u64) & 0x03ff_ffffu64;
        let m2: u64 = ((m_lo >> 52u64) | (m_hi << 12u64)) & 0x03ff_ffffu64;
        let m3: u64 = (m_hi >> 14u64) & 0x03ff_ffffu64;
        let m4: u64 = (m_hi >> 40u64) | (m_top << 24u64);

        proof {
            assert((m_lo & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert(((m_lo >> 26u64) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert((((m_lo >> 52u64) | (m_hi << 12u64)) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert(((m_hi >> 14u64) & 0x03ff_ffffu64) < 0x0400_0000u64) by (bit_vector);
            assert((m_top <= 1u64) ==> ((m_hi >> 40u64) | (m_top << 24u64)) < 0x0200_0000u64) by (bit_vector);
        }

        let h0 = self.h0 + m0;
        let h1 = self.h1 + m1;
        let h2 = self.h2 + m2;
        let h3 = self.h3 + m3;
        let h4 = self.h4 + m4;

        let r0 = self.r0;
        let r1 = self.r1;
        let r2 = self.r2;
        let r3 = self.r3;
        let r4 = self.r4;
        let s1 = self.s1;
        let s2 = self.s2;
        let s3 = self.s3;
        let s4 = self.s4;

        proof {
            assert(
                (h0 as int) * (r0 as int) < 0x0200_0000_0000_0000
                && (h1 as int) * (s4 as int) < 0x0f00_0000_0000_0000
                && (h2 as int) * (s3 as int) < 0x0a00_0000_0000_0000
                && (h3 as int) * (s2 as int) < 0x0a00_0000_0000_0000
                && (h4 as int) * (s1 as int) < 0x0a00_0000_0000_0000
                && (h0 as int) * (r1 as int) < 0x0200_0000_0000_0000
                && (h1 as int) * (r0 as int) < 0x0300_0000_0000_0000
                && (h2 as int) * (s4 as int) < 0x0a00_0000_0000_0000
                && (h3 as int) * (s3 as int) < 0x0a00_0000_0000_0000
                && (h4 as int) * (s2 as int) < 0x0a00_0000_0000_0000
                && (h0 as int) * (r2 as int) < 0x0200_0000_0000_0000
                && (h1 as int) * (r1 as int) < 0x0300_0000_0000_0000
                && (h2 as int) * (r0 as int) < 0x0200_0000_0000_0000
                && (h3 as int) * (s4 as int) < 0x0a00_0000_0000_0000
                && (h4 as int) * (s3 as int) < 0x0a00_0000_0000_0000
                && (h0 as int) * (r3 as int) < 0x0200_0000_0000_0000
                && (h1 as int) * (r2 as int) < 0x0300_0000_0000_0000
                && (h2 as int) * (r1 as int) < 0x0200_0000_0000_0000
                && (h3 as int) * (r0 as int) < 0x0200_0000_0000_0000
                && (h4 as int) * (s4 as int) < 0x0a00_0000_0000_0000
                && (h0 as int) * (r4 as int) < 0x0200_0000_0000_0000
                && (h1 as int) * (r3 as int) < 0x0300_0000_0000_0000
                && (h2 as int) * (r2 as int) < 0x0200_0000_0000_0000
                && (h3 as int) * (r1 as int) < 0x0200_0000_0000_0000
                && (h4 as int) * (r0 as int) < 0x0200_0000_0000_0000
            ) by (nonlinear_arith)
                requires
                    h0 < 0x0800_0000u64, h1 < 0x0c00_0000u64, h2 < 0x0800_0000u64, h3 < 0x0800_0000u64, h4 < 0x0800_0000u64,
                    r0 < 0x0400_0000u64, r1 < 0x0400_0000u64, r2 < 0x0400_0000u64, r3 < 0x0400_0000u64, r4 < 0x0400_0000u64,
                    s1 == r1 * 5u64, s2 == r2 * 5u64, s3 == r3 * 5u64, s4 == r4 * 5u64;
        }

        let d0: u64 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
        let mut d1: u64 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
        let mut d2: u64 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
        let mut d3: u64 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
        let mut d4: u64 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;

        let mut c: u64 = d0 >> 26u64;
        proof {
            assert((d0 < 0x4000_0000_0000_0000u64) ==> ((d0 >> 26u64) < 0x0100_0000_0000u64 && (d0 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        let mut nh0: u64 = d0 & 0x03ff_ffffu64;
        d1 = d1 + c;
        c = d1 >> 26u64;
        proof {
            assert((d1 < 0x4000_0000_0000_0000u64) ==> ((d1 >> 26u64) < 0x0100_0000_0000u64 && (d1 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        let mut nh1: u64 = d1 & 0x03ff_ffffu64;
        d2 = d2 + c;
        c = d2 >> 26u64;
        proof {
            assert((d2 < 0x4000_0000_0000_0000u64) ==> ((d2 >> 26u64) < 0x0100_0000_0000u64 && (d2 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        let nh2: u64 = d2 & 0x03ff_ffffu64;
        d3 = d3 + c;
        c = d3 >> 26u64;
        proof {
            assert((d3 < 0x4000_0000_0000_0000u64) ==> ((d3 >> 26u64) < 0x0100_0000_0000u64 && (d3 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        let nh3: u64 = d3 & 0x03ff_ffffu64;
        d4 = d4 + c;
        c = d4 >> 26u64;
        let nh4: u64 = d4 & 0x03ff_ffffu64;
        proof {
            assert(d4 < 0x1000_0000_0000_0000u64);
            assert((d4 < 0x1000_0000_0000_0000u64) ==> ((d4 >> 26u64) < 0x0004_0000_0000u64 && (d4 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        nh0 = nh0 + c * 5u64;
        c = nh0 >> 26u64;
        proof {
            assert((nh0 < 0x0015_0000_0000u64) ==> ((nh0 >> 26u64) < 0x0400_0000u64 && (nh0 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        nh0 = nh0 & 0x03ff_ffffu64;
        nh1 = nh1 + c;

        self.h0 = nh0;
        self.h1 = nh1;
        self.h2 = nh2;
        self.h3 = nh3;
        self.h4 = nh4;
    }

    /// Feeds `data` in 16-byte chunks, zero-padding the final partial chunk to 16 bytes
    /// (RFC 8439 §2.8 AEAD MAC construction uses `pad16` so every fed slice is a multiple of 16 bytes!).
    fn update_padded16(&mut self, data: &[u8]) {
        let n = data.len();
        let mut off: usize = 0;
        while off < n
            invariant
                0 <= off <= n,
                n == data.len(),
            decreases n - off,
        {
            let rem = n - off;
            let take = if rem < 16 { rem } else { 16 };
            let mut blk: [u8; 17] = [0u8; 17];
            let mut j: usize = 0;
            while j < take
                invariant
                    0 <= j <= take,
                    take <= 16,
                    off + take <= n,
                    n == data.len(),
                    blk[16] == 0u8,
                decreases take - j,
            {
                blk[j] = data[off + j];
                j = j + 1;
            }
            // RFC 8439 §2.8 pads AAD and ciphertext to 16-byte boundary with 0x00 BEFORE Poly1305!
            blk[16] = 1u8;
            self.update_block(&blk);
            off = off + take;
        }
    }

    /// Branchless constant-time final reduction mod (2^130 - 5) and `+ s mod 2^128`.
    /// Marked `#[inline(never)]` and overflow-branch-free (`wrapping_add` over proved `< 0x0400_0010`
    /// limbs) so Gate 5c `Micro-asmrefine` Proof #37 verifies `0` secret-dependent branches post-link!
    #[inline(never)]
    fn finalize(&mut self) -> (tag: [u8; 16]) {
        proof { use_type_invariant(&*self); }
        let mut h0 = self.h0;
        let mut h1 = self.h1;
        let mut h2 = self.h2;
        let mut h3 = self.h3;
        let mut h4 = self.h4;

        let mut c: u64 = h1 >> 26u64;
        proof {
            assert((h1 < 0x0800_0000u64) ==> ((h1 >> 26u64) <= 1u64 && (h1 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        h1 = h1 & 0x03ff_ffffu64;
        h2 = h2.wrapping_add(c);
        c = h2 >> 26u64;
        proof {
            assert((h2 < 0x0400_0010u64) ==> ((h2 >> 26u64) <= 1u64 && (h2 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        h2 = h2 & 0x03ff_ffffu64;
        h3 = h3.wrapping_add(c);
        c = h3 >> 26u64;
        proof {
            assert((h3 < 0x0400_0010u64) ==> ((h3 >> 26u64) <= 1u64 && (h3 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        h3 = h3 & 0x03ff_ffffu64;
        h4 = h4.wrapping_add(c);
        c = h4 >> 26u64;
        proof {
            assert((h4 < 0x0400_0010u64) ==> ((h4 >> 26u64) <= 1u64 && (h4 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        h4 = h4 & 0x03ff_ffffu64;
        h0 = h0.wrapping_add(c.wrapping_mul(5u64));
        c = h0 >> 26u64;
        proof {
            assert((h0 < 0x0400_0010u64) ==> ((h0 >> 26u64) <= 1u64 && (h0 & 0x03ff_ffffu64) < 0x0400_0000u64)) by (bit_vector);
        }
        h0 = h0 & 0x03ff_ffffu64;
        h1 = h1.wrapping_add(c);

        // Compute g = h + 5 - 2^130 (branchless constant-time selection!)
        let mut g0: u64 = h0.wrapping_add(5u64);
        c = g0 >> 26u64;
        g0 = g0 & 0x03ff_ffffu64;
        let mut g1: u64 = h1.wrapping_add(c);
        c = g1 >> 26u64;
        g1 = g1 & 0x03ff_ffffu64;
        let mut g2: u64 = h2.wrapping_add(c);
        c = g2 >> 26u64;
        g2 = g2 & 0x03ff_ffffu64;
        let mut g3: u64 = h3.wrapping_add(c);
        c = g3 >> 26u64;
        g3 = g3 & 0x03ff_ffffu64;
        let g4: u64 = h4.wrapping_add(c).wrapping_sub(1u64 << 26u64);

        // If g4 did not underflow (MSB == 0), mask = !0u64 (select g); else mask = 0 (select h).
        let mask: u64 = (g4 >> 63u64).wrapping_sub(1u64);
        let nmask: u64 = !mask;
        h0 = (h0 & nmask) | (g0 & mask);
        h1 = (h1 & nmask) | (g1 & mask);
        h2 = (h2 & nmask) | (g2 & mask);
        h3 = (h3 & nmask) | (g3 & mask);
        h4 = (h4 & nmask) | (g4 & mask);

        // Pack 5x26-bit limbs into 4x32-bit words and add pad (s) mod 2^128.
        let mut f0: u64 = ((h0) | (h1 << 26u64)) & 0xFFFF_FFFFu64;
        let mut f1: u64 = ((h1 >> 6u64) | (h2 << 20u64)) & 0xFFFF_FFFFu64;
        let mut f2: u64 = ((h2 >> 12u64) | (h3 << 14u64)) & 0xFFFF_FFFFu64;
        let mut f3: u64 = ((h3 >> 18u64) | (h4 << 8u64)) & 0xFFFF_FFFFu64;

        f0 = f0.wrapping_add(self.pad0);
        f1 = f1.wrapping_add(self.pad1).wrapping_add(f0 >> 32u64);
        f2 = f2.wrapping_add(self.pad2).wrapping_add(f1 >> 32u64);
        f3 = f3.wrapping_add(self.pad3).wrapping_add(f2 >> 32u64);

        let mut tag: [u8; 16] = [0u8; 16];
        store_le32(&mut tag, 0, (f0 & 0xFFFF_FFFFu64) as u32);
        store_le32(&mut tag, 4, (f1 & 0xFFFF_FFFFu64) as u32);
        store_le32(&mut tag, 8, (f2 & 0xFFFF_FFFFu64) as u32);
        store_le32(&mut tag, 12, (f3 & 0xFFFF_FFFFu64) as u32);
        tag
    }

    fn zeroize(&mut self)
        ensures
            final(self).r0 == 0 && final(self).r1 == 0 && final(self).r2 == 0 && final(self).r3 == 0 && final(self).r4 == 0,
            final(self).s1 == 0 && final(self).s2 == 0 && final(self).s3 == 0 && final(self).s4 == 0,
            final(self).h0 == 0 && final(self).h1 == 0 && final(self).h2 == 0 && final(self).h3 == 0 && final(self).h4 == 0,
            final(self).pad0 == 0 && final(self).pad1 == 0 && final(self).pad2 == 0 && final(self).pad3 == 0,
    {
        *self = Poly1305State {
            r0: 0, r1: 0, r2: 0, r3: 0, r4: 0,
            s1: 0, s2: 0, s3: 0, s4: 0,
            h0: 0, h1: 0, h2: 0, h3: 0, h4: 0,
            pad0: 0, pad1: 0, pad2: 0, pad3: 0,
        };
    }
}

pub fn compute_aead_tag(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], ct: &[u8]) -> (tag: [u8; 16]) {
    let mut block0 = chacha20_block(key, 0u32, nonce);
    let mut otk: [u8; 32] = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        otk[i] = block0[i];
        i = i + 1;
    }
    let mut poly = Poly1305State::init(&otk);
    poly.update_padded16(aad);
    poly.update_padded16(ct);

    let aad_len = aad.len() as u64;
    let ct_len = ct.len() as u64;
    let mut len_blk: [u8; 17] = [0u8; 17];
    store_le32(&mut len_blk, 0, (aad_len & 0xFFFF_FFFFu64) as u32);
    store_le32(&mut len_blk, 4, (aad_len >> 32u64) as u32);
    store_le32(&mut len_blk, 8, (ct_len & 0xFFFF_FFFFu64) as u32);
    store_le32(&mut len_blk, 12, (ct_len >> 32u64) as u32);
    len_blk[16] = 1u8;
    poly.update_block(&len_blk);
    let tag = poly.finalize();
    poly.zeroize();
    let mut z: usize = 0;
    while z < 64
        invariant 0 <= z <= 64,
        decreases 64 - z,
    {
        block0[z] = 0u8;
        z = z + 1;
    }
    z = 0;
    while z < 32
        invariant 0 <= z <= 32,
        decreases 32 - z,
    {
        otk[z] = 0u8;
        z = z + 1;
    }
    z = 0;
    while z < 17
        invariant 0 <= z <= 17,
        decreases 17 - z,
    {
        len_blk[z] = 0u8;
        z = z + 1;
    }
    tag
}

// ===========================================================================
// 6. Top-Level AEAD Seal & Open (Zero Plaintext Leak on Auth Failure!)
// ===========================================================================

/// Encrypts `buf` in-place under `(key, nonce, aad)` and returns `Some(tag)`.
/// Fails closed if `aad.len() > MAX_AEAD_LEN || buf.len() > MAX_AEAD_LEN`.
pub fn aead_encrypt_in_place(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    buf: &mut [u8],
) -> (res: Option<[u8; 16]>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> (aad.len() <= MAX_AEAD_LEN && old(buf).len() <= MAX_AEAD_LEN),
{
    if aad.len() > MAX_AEAD_LEN || buf.len() > MAX_AEAD_LEN {
        return None;
    }
    let ok = chacha20_xor_in_place(key, 1u32, nonce, buf);
    if !ok {
        return None;
    }
    let tag = compute_aead_tag(key, nonce, aad, buf);
    Some(tag)
}

/// Verifies Poly1305 `tag` over `(aad, ciphertext)` BEFORE decrypting `buf` in-place!
/// **Proved Zero-Plaintext-Leak Theorem:** Whenever authentication fails (`!ok`),
/// 100% of `buf` is explicitly overwritten with `0u8` and zero plaintext bytes are produced!
pub fn aead_decrypt_in_place(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    buf: &mut [u8],
    tag: &[u8; 16],
) -> (ok: bool)
    ensures
        final(buf).len() == old(buf).len(),
        !ok ==> (forall|i: int| 0 <= i < final(buf).len() ==> final(buf)[i] == 0u8),
{
    let n = buf.len();
    if aad.len() > MAX_AEAD_LEN || n > MAX_AEAD_LEN {
        let mut z: usize = 0;
        while z < n
            invariant
                0 <= z <= n,
                n == buf.len(),
                forall|k: int| 0 <= k < z ==> buf[k] == 0u8,
            decreases n - z,
        {
            buf[z] = 0u8;
            z = z + 1;
        }
        return false;
    }
    let expected = compute_aead_tag(key, nonce, aad, buf);
    if !ct_eq_16_pure(&expected, tag) {
        let mut z: usize = 0;
        while z < n
            invariant
                0 <= z <= n,
                n == buf.len(),
                forall|k: int| 0 <= k < z ==> buf[k] == 0u8,
            decreases n - z,
        {
            buf[z] = 0u8;
            z = z + 1;
        }
        return false;
    }
    let ok_dec = chacha20_xor_in_place(key, 1u32, nonce, buf);
    if !ok_dec {
        let mut z: usize = 0;
        while z < n
            invariant
                0 <= z <= n,
                n == buf.len(),
                forall|k: int| 0 <= k < z ==> buf[k] == 0u8,
            decreases n - z,
        {
            buf[z] = 0u8;
            z = z + 1;
        }
        return false;
    }
    true
}

// ===========================================================================
// 7. Official RFC 8439 §2.8.2 Known-Answer Test (Runtime Self-Check)
// ===========================================================================

pub fn verify_rfc8439_kat() -> (ok: bool) {
    let key: [u8; 32] = [
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
        0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
        0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
        0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f,
    ];
    let nonce: [u8; 12] = [
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43,
        0x44, 0x45, 0x46, 0x47,
    ];
    let aad: [u8; 12] = [
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3,
        0xc4, 0xc5, 0xc6, 0xc7,
    ];
    let pt: [u8; 114] = [
        0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47, 0x65, 0x6e, 0x74, 0x6c,
        0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20, 0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73,
        0x73, 0x20, 0x6f, 0x66, 0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
        0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79, 0x6f, 0x75, 0x20, 0x6f,
        0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20, 0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20,
        0x74, 0x68, 0x65, 0x20, 0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
        0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20, 0x62, 0x65, 0x20, 0x69,
        0x74, 0x2e,
    ];
    let exp_ct: [u8; 114] = [
        0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2,
        0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
        0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b,
        0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36,
        0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58,
        0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
        0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b,
        0x61, 0x16,
    ];
    let exp_tag: [u8; 16] = [
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
        0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91,
    ];

    let mut buf: [u8; 114] = pt;
    let tag = match aead_encrypt_in_place(&key, &nonce, &aad, &mut buf) {
        Some(t) => t,
        None => return false,
    };
    if !ct_eq_16_pure(&tag, &exp_tag) {
        return false;
    }
    let mut i: usize = 0;
    while i < 114
        invariant 0 <= i <= 114,
        decreases 114 - i,
    {
        if buf[i] != exp_ct[i] {
            return false;
        }
        i = i + 1;
    }

    // Tamper check: 1-bit tag flip MUST fail AND zero 100% of `bad_buf`!
    let mut bad_buf: [u8; 114] = buf;
    let mut bad_tag: [u8; 16] = tag;
    bad_tag[15] = bad_tag[15] ^ 1u8;
    if aead_decrypt_in_place(&key, &nonce, &aad, &mut bad_buf, &bad_tag) {
        return false;
    }
    let mut j: usize = 0;
    while j < 114
        invariant 0 <= j <= 114,
        decreases 114 - j,
    {
        if bad_buf[j] != 0u8 {
            return false;
        }
        j = j + 1;
    }

    // Authentic round-trip decrypt must recover exact plaintext!
    if !aead_decrypt_in_place(&key, &nonce, &aad, &mut buf, &tag) {
        return false;
    }
    let mut k: usize = 0;
    while k < 114
        invariant 0 <= k <= 114,
        decreases 114 - k,
    {
        if buf[k] != pt[k] {
            return false;
        }
        k = k + 1;
    }
    true
}

/// Pure Poly1305 one-shot MAC over arbitrary bounded `msg` (`msg.len() <= MAX_AEAD_LEN`),
/// used by RFC 8439 Appendix A.3 carry-edge KATs (vectors #5 and #7 testing mod `2^130 - 5`).
pub fn poly1305_mac_pure(otk: &[u8; 32], msg: &[u8]) -> (tag: [u8; 16]) {
    let mut poly = Poly1305State::init(otk);
    let mut off: usize = 0;
    while off < msg.len()
        invariant 0 <= off <= msg.len(),
        decreases msg.len() - off,
    {
        let rem = msg.len() - off;
        let take: usize = if rem >= 16 { 16 } else { rem };
        let mut blk: [u8; 17] = [0u8; 17];
        let mut i: usize = 0;
        while i < take
            invariant
                0 <= i <= take,
                take <= 16,
                off + take <= msg.len(),
                blk[16] == 0u8,
            decreases take - i,
        {
            blk[i] = msg[off + i];
            i = i + 1;
        }
        blk[take] = 1u8;
        poly.update_block(&blk);
        off = off + take;
    }
    let tag = poly.finalize();
    poly.zeroize();
    tag
}

/// Phase 18C Extended Crypto KATs:
///   1. RFC 8439 Appendix A.3 Poly1305 Test Vector #5 (partial reduction at `2^130 - 5` boundary).
///   2. RFC 8439 Appendix A.3 Poly1305 Test Vector #7 (all-ones limb carry propagation across blocks).
///   3. OpenSSL 3.x / Wycheproof ChaCha20-Poly1305 edge vectors (empty PT/AAD, unaligned 17B/19B, 65B).
pub fn verify_poly1305_and_wycheproof_kats() -> (ok: bool) {
    // 1. RFC 8439 Appendix A.3 Test Vector #5
    let mut k5: [u8; 32] = [0u8; 32];
    k5[0] = 0x02u8;
    let m5: [u8; 16] = [0xFFu8; 16];
    let mut e5: [u8; 16] = [0u8; 16];
    e5[0] = 0x03u8;
    let t5 = poly1305_mac_pure(&k5, &m5);
    if !ct_eq_16_pure(&t5, &e5) {
        return false;
    }

    // 2a. Exact `h == 2^130 - 5` boundary (r=1, msg = ff*16 || fc ff*15 => acc == p => 00..00)
    let mut k1: [u8; 32] = [0u8; 32];
    k1[0] = 0x01u8;
    let mut mp: [u8; 32] = [0xFFu8; 32];
    mp[16] = 0xFCu8;
    let ep: [u8; 16] = [0u8; 16];
    let tp = poly1305_mac_pure(&k1, &mp);
    if !ct_eq_16_pure(&tp, &ep) {
        return false;
    }

    // 2b. Exact `h == 2^130 - 6` boundary (r=1, msg = ff*16 || fb ff*15 => g < 0 => select h => fa ff..ff)
    let mut mpm1: [u8; 32] = [0xFFu8; 32];
    mpm1[16] = 0xFBu8;
    let mut epm1: [u8; 16] = [0xFFu8; 16];
    epm1[0] = 0xFAu8;
    let tpm1 = poly1305_mac_pure(&k1, &mpm1);
    if !ct_eq_16_pure(&tpm1, &epm1) {
        return false;
    }

    // 2c. 3-block all-ones carry fold (r=1, msg = ff*48 => 02 00..00)
    let m48: [u8; 48] = [0xFFu8; 48];
    let mut e48: [u8; 16] = [0u8; 16];
    e48[0] = 0x02u8;
    let t48 = poly1305_mac_pure(&k1, &m48);
    if !ct_eq_16_pure(&t48, &e48) {
        return false;
    }

    // 3. Wycheproof / OpenSSL 3.x edge case A: empty PT + empty AAD
    let key: [u8; 32] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    ];
    let n0: [u8; 12] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let mut empty_buf: [u8; 0] = [];
    let exp_empty_tag: [u8; 16] = [
        0x29, 0x5a, 0x49, 0x8b, 0x88, 0x41, 0xa1, 0xc5,
        0xf5, 0x5d, 0x4d, 0x60, 0x6f, 0x73, 0x11, 0x59,
    ];
    let te = match aead_encrypt_in_place(&key, &n0, &[], &mut empty_buf) {
        Some(t) => t,
        None => return false,
    };
    if !ct_eq_16_pure(&te, &exp_empty_tag) || !aead_decrypt_in_place(&key, &n0, &[], &mut empty_buf, &te) {
        return false;
    }

    // 4. Wycheproof / OpenSSL 3.x edge case B: unaligned 17B PT + 19B AAD
    let n1: [u8; 12] = [0xA5u8; 12];
    let aad19: [u8; 19] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18];
    let mut b17: [u8; 17] = [
        0x5a, 0x5b, 0x58, 0x59, 0x5e, 0x5f, 0x5c, 0x5d,
        0x52, 0x53, 0x50, 0x51, 0x56, 0x57, 0x54, 0x55, 0x4a,
    ];
    let exp_ct17: [u8; 17] = [
        0xb5, 0x1a, 0xd9, 0xcb, 0x88, 0xa1, 0x71, 0x0c,
        0x42, 0x3f, 0xc6, 0x04, 0x1d, 0xc8, 0xc1, 0x0f, 0x49,
    ];
    let exp_t17: [u8; 16] = [
        0x08, 0x55, 0x0e, 0x1f, 0x04, 0xc6, 0x3c, 0xc6,
        0x73, 0xb3, 0x39, 0x4b, 0xf3, 0x89, 0xfa, 0xc9,
    ];
    let t17 = match aead_encrypt_in_place(&key, &n1, &aad19, &mut b17) {
        Some(t) => t,
        None => return false,
    };
    if !ct_eq_16_pure(&t17, &exp_t17) {
        return false;
    }
    let mut idx: usize = 0;
    while idx < 17
        invariant 0 <= idx <= 17,
        decreases 17 - idx,
    {
        if b17[idx] != exp_ct17[idx] {
            return false;
        }
        idx = idx + 1;
    }
    if !aead_decrypt_in_place(&key, &n1, &aad19, &mut b17, &t17) {
        return false;
    }
    if b17[0] != 0x5au8 || b17[16] != 0x4au8 {
        return false;
    }

    // 5. Wycheproof / OpenSSL 3.x edge case C: 65B multi-block PT + empty AAD
    let n2: [u8; 12] = [0xFFu8; 12];
    let mut b65: [u8; 65] = [0u8; 65];
    let mut p: usize = 0;
    while p < 65
        invariant 0 <= p <= 65,
        decreases 65 - p,
    {
        b65[p] = ((p * 37usize) & 0xFFusize) as u8;
        p = p + 1;
    }
    let exp_t65: [u8; 16] = [
        0xd0, 0x04, 0xd6, 0x0d, 0xd4, 0x11, 0x31, 0xbf,
        0xe0, 0xe9, 0xc0, 0x06, 0xa6, 0x54, 0x45, 0x64,
    ];
    let t65 = match aead_encrypt_in_place(&key, &n2, &[], &mut b65) {
        Some(t) => t,
        None => return false,
    };
    if !ct_eq_16_pure(&t65, &exp_t65) {
        return false;
    }
    if !aead_decrypt_in_place(&key, &n2, &[], &mut b65, &t65) {
        return false;
    }
    b65[0] == 0u8 && b65[64] == ((64usize * 37usize) & 0xFFusize) as u8
}

pub proof fn lemma_aead_chacha20_non_vacuous()
    ensures
        encode_nonce_spec(1u32, 0u64) != encode_nonce_spec(1u32, 1u64),
{
    theorem_nonce_never_reused(1u32, 0u64, 1u64);
}

} // verus!
