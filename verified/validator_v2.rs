//! DOM_V1L instruction admission. The locked crate owns the old language,
//! ModRM grammar, limits, errors and report. Its executable decoder and
//! boundary bitset are private. Their local implementations below are
//! checked again against the original public specifications.
//! No instruction here grants memory access. The page tables decide that.
#![no_std]
extern crate sha256;
extern crate validator;

use vstd::prelude::*;
use sha256::{sha256_bytes, spec_sha256, Sha256Digest};
use validator::{
    BlockReport, ValidateErr, MAX_BLOCK_BYTES, MAX_BLOCK_INSNS,
    block_digest, spec_block_digest, spec_decode_modrm_tail, spec_decode_one_insn,
    spec_decode_rel32_target, spec_decode_rel32_u32, spec_decode_scalar_alu,
    spec_bitset_contains,
};

verus! {

type Decoded = (int, bool, bool, Option<int>);

#[verifier::opaque]
pub open spec fn spec_decode_ext_v2(b: Seq<u8>, i: int) -> Option<Decoded> {
    if i < 0 || i + 2 >= b.len() || b.len() > MAX_BLOCK_BYTES
        || b[i] < 0x40 || b[i] > 0x4f {
        None
    } else {
        let op = b[i+1];
        let x = b[i+2];
        if op == 0x0f && (x == 0xb6 || ((b[i] & 8u8) != 0 && (
            x == 0x42 || x == 0x43 || x == 0x4c || x == 0x4d || x == 0x4e || x == 0x4f))) {
            match spec_decode_modrm_tail(b, i+3) {
                Some(t) => Some((3+t, false, false, None)),
                None => None,
            }
        } else if x < 0xc0 && (op == 0x88 || (op == 0xc6 && (x & 0x38u8) == 0)) {
            match spec_decode_modrm_tail(b, i+2) {
                Some(t) => {
                    let n = 2 + t + (if op == 0xc6 { 1int } else { 0int });
                    if i+n <= b.len() { Some((n, false, false, None)) } else { None }
                },
                None => None,
            }
        } else { None }
    }
}

pub open spec fn spec_decode_one_insn_v2(b: Seq<u8>, i: int) -> Option<Decoded> {
    match validator::spec_decode_one_insn(b, i) {
        Some(n) => Some(n),
        None => spec_decode_ext_v2(b, i),
    }
}

// L2 uses a separate, relational encoding. Recover the tail length from the
// claimed total length and check the fields at their architectural positions.
pub open spec fn nine_forms(b: Seq<u8>, i: int, d: Decoded) -> bool {
    let n = d.0;
    &&& 0 <= i && i+2 < b.len() && i+n <= b.len() <= MAX_BLOCK_BYTES
    &&& d == (n, false, false, None::<int>)
    &&& 0x40 <= b[i] <= 0x4f
    &&& {
        let op = b[i+1];
        let x = b[i+2];
        let m = if op == 0x0f { i+3 } else { i+2 };
        &&& m < b.len()
        &&& !(b[m] >> 6u8 == 0 && (b[m] & 7u8) == 5)
        &&& (   (op == 0x88 && x >> 6u8 != 3 && spec_decode_modrm_tail(b, m) == Some(n-2))
             || (op == 0xc6 && x >> 6u8 != 3 && ((x >> 3u8) & 7u8) == 0
                 && spec_decode_modrm_tail(b, m) == Some(n-3))
             || (op == 0x0f && spec_decode_modrm_tail(b, m) == Some(n-3)
                 && (x == 0xb6 || (b[i] >= 0x48 && (x == 0x42 || x == 0x43 || 0x4c <= x <= 0x4f)))))
    }
}

pub proof fn lemma_l2_exact_delta(b: Seq<u8>, i: int, d: Decoded)
    requires spec_decode_one_insn_v2(b, i) == Some(d), validator::spec_decode_one_insn(b, i) is None,
    ensures nine_forms(b, i, d),
{
    reveal(spec_decode_ext_v2);
    let p = b[i];
    let x = b[i+2];
    assert(0x40u8 <= p <= 0x4fu8 && (p & 8u8) != 0 ==> p >= 0x48u8) by(bit_vector);
    assert(x < 0xc0u8 ==> (x >> 6u8) != 3u8) by(bit_vector);
    assert((x & 0x38u8) == 0 ==> ((x >> 3u8) & 7u8) == 0) by(bit_vector);
    let m = if b[i+1] == 0x0f { i+3 } else { i+2 };
    let a = b[m];
    assert((a >> 6u8) == 0 ==> ((a >> 6u8) & 3u8) == 0) by(bit_vector);
}


/// True iff byte sequence `bytes[pos..]` decodes cleanly through the allowlist within `max_rem`
/// instructions and ends with `ud2` (`0x0F 0x0B`) at the exact end of `bytes`.
pub open spec fn spec_stream_valid(bytes: Seq<u8>, pos: int, max_rem: int) -> bool
    decreases bytes.len() - pos,
{
    if pos < 0 || pos >= bytes.len() || max_rem <= 0 {
        false
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, is_term, _is_avx2, _tgt)) => {
                if len <= 0 || pos + len > bytes.len() {
                    false
                } else if pos + len == bytes.len() {
                    is_term
                } else {
                    !is_term && spec_stream_valid(bytes, pos + len, max_rem - 1)
                }
            }
        }
    }
}

/// True iff `target` is an exact decoded instruction start boundary reached from `pos`.
pub open spec fn spec_stream_is_start(bytes: Seq<u8>, pos: int, target: int) -> bool
    decreases bytes.len() - pos,
{
    if pos < 0 || pos >= bytes.len() {
        false
    } else if pos == target {
        true
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, _is_term, _is_avx2, _tgt)) => {
                if len <= 0 || pos + len > bytes.len() {
                    false
                } else {
                    spec_stream_is_start(bytes, pos + len, target)
                }
            }
        }
    }
}

/// True iff every relative branch (`EB`/`70..7F` rel8 and `E9`/`0F 80..8F` rel32) in
/// `bytes[pos..]` lands strictly on a decoded instruction start boundary of `bytes` from offset 0.
pub open spec fn spec_stream_branches_aligned(bytes: Seq<u8>, pos: int) -> bool
    decreases bytes.len() - pos,
{
    if pos == bytes.len() {
        true
    } else if pos < 0 || pos > bytes.len() {
        false
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, _is_term, _is_avx2, tgt_opt)) => {
                if len <= 0 || pos + len > bytes.len() {
                    false
                } else {
                    let ok_here = match tgt_opt {
                        Some(t) => spec_stream_is_start(bytes, 0, t),
                        None => true,
                    };
                    ok_here && spec_stream_branches_aligned(bytes, pos + len)
                }
            }
        }
    }
}

/// True iff at least one decoded instruction in `bytes[pos..]` is a 2-byte VEX AVX2/SSE2 op.
pub open spec fn spec_stream_uses_avx2(bytes: Seq<u8>, pos: int) -> bool
    decreases bytes.len() - pos,
{
    if pos < 0 || pos >= bytes.len() {
        false
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, _is_term, is_avx2, _tgt)) => {
                if len <= 0 || pos + len > bytes.len() {
                    false
                } else {
                    is_avx2 || spec_stream_uses_avx2(bytes, pos + len)
                }
            }
        }
    }
}

pub open spec fn spec_prefix_is_start(bytes: Seq<u8>, pos: int, limit: int, target: int) -> bool
    decreases limit - pos,
{
    if pos < 0 || pos >= limit || limit > bytes.len() {
        false
    } else if pos == target {
        true
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, _is_term, _is_avx2, _tgt)) => {
                if len <= 0 || pos + len > limit {
                    false
                } else {
                    spec_prefix_is_start(bytes, pos + len, limit, target)
                }
            }
        }
    }
}

pub open spec fn spec_prefix_uses_avx2(bytes: Seq<u8>, pos: int, limit: int) -> bool
    decreases limit - pos,
{
    if pos < 0 || pos >= limit || limit > bytes.len() {
        false
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, _is_term, is_avx2, _tgt)) => {
                if len <= 0 || pos + len > limit {
                    false
                } else {
                    is_avx2 || spec_prefix_uses_avx2(bytes, pos + len, limit)
                }
            }
        }
    }
}

pub open spec fn spec_prefix_valid(bytes: Seq<u8>, pos: int, limit: int, count: int) -> bool
    decreases limit - pos,
{
    if pos == limit {
        count == 0
    } else if pos < 0 || pos > limit || limit > bytes.len() || count <= 0 {
        false
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, is_term, _is_avx2, _tgt)) => {
                len > 0 && pos + len <= limit && !is_term
                    && spec_prefix_valid(bytes, pos + len, limit, count - 1)
            }
        }
    }
}

pub open spec fn spec_prefix_branches_aligned(bytes: Seq<u8>, pos: int, limit: int) -> bool
    decreases limit - pos,
{
    if pos == limit {
        true
    } else if pos < 0 || pos > limit || limit > bytes.len() {
        false
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => false,
            Some((len, _is_term, _is_avx2, tgt_opt)) => {
                if len <= 0 || pos + len > limit {
                    false
                } else {
                    let ok_here = match tgt_opt {
                        Some(t) => spec_stream_is_start(bytes, 0, t),
                        None => true,
                    };
                    ok_here && spec_prefix_branches_aligned(bytes, pos + len, limit)
                }
            }
        }
    }
}

proof fn lemma_extend_prefix_is_start(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
    step_len: int,
    c: int,
    target: int,
)
    requires
        0 <= pos <= limit,
        step_len > 0,
        limit + step_len <= bytes.len(),
        c >= 0,
        spec_prefix_valid(bytes, pos, limit, c),
        spec_decode_one_insn_v2(bytes, limit) is Some,
        spec_decode_one_insn_v2(bytes, limit).unwrap().0 == step_len,
    ensures
        spec_prefix_is_start(bytes, pos, limit + step_len, target)
            <==> (spec_prefix_is_start(bytes, pos, limit, target) || target == limit),
    decreases limit - pos,
{
    if pos == limit {
        assert(spec_prefix_is_start(bytes, limit, limit, target) == false);
        if target != limit {
            assert(spec_prefix_is_start(bytes, limit + step_len, limit + step_len, target) == false);
        }
    } else {
        let (len, _it, _ia, _t) = spec_decode_one_insn_v2(bytes, pos).unwrap();
        lemma_extend_prefix_is_start(bytes, pos + len, limit, step_len, c - 1, target);
    }
}

proof fn lemma_extend_prefix_uses_avx2(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
    step_len: int,
    step_avx2: bool,
    c: int,
)
    requires
        0 <= pos <= limit,
        step_len > 0,
        limit + step_len <= bytes.len(),
        c >= 0,
        spec_prefix_valid(bytes, pos, limit, c),
        spec_decode_one_insn_v2(bytes, limit) is Some,
        spec_decode_one_insn_v2(bytes, limit).unwrap().0 == step_len,
        spec_decode_one_insn_v2(bytes, limit).unwrap().2 == step_avx2,
    ensures
        spec_prefix_uses_avx2(bytes, pos, limit + step_len)
            == (spec_prefix_uses_avx2(bytes, pos, limit) || step_avx2),
    decreases limit - pos,
{
    if pos == limit {
        assert(spec_prefix_uses_avx2(bytes, limit, limit) == false);
        assert(spec_prefix_uses_avx2(bytes, limit + step_len, limit + step_len) == false);
    } else {
        let (len, _it, _ia, _t) = spec_decode_one_insn_v2(bytes, pos).unwrap();
        lemma_extend_prefix_uses_avx2(bytes, pos + len, limit, step_len, step_avx2, c - 1);
    }
}

proof fn lemma_extend_prefix_valid_nonterm(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
    step_len: int,
    c: int,
)
    requires
        0 <= pos <= limit,
        step_len > 0,
        limit + step_len <= bytes.len(),
        c >= 0,
        spec_prefix_valid(bytes, pos, limit, c),
        spec_decode_one_insn_v2(bytes, limit) is Some,
        spec_decode_one_insn_v2(bytes, limit).unwrap().0 == step_len,
        !spec_decode_one_insn_v2(bytes, limit).unwrap().1,
    ensures
        spec_prefix_valid(bytes, pos, limit + step_len, c + 1),
    decreases limit - pos,
{
    if pos == limit {
        assert(c == 0);
        assert(spec_prefix_valid(bytes, limit + step_len, limit + step_len, 0));
    } else {
        let (len, _it, _ia, _t) = spec_decode_one_insn_v2(bytes, pos).unwrap();
        lemma_extend_prefix_valid_nonterm(bytes, pos + len, limit, step_len, c - 1);
    }
}

proof fn lemma_finish_stream_valid(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
    step_len: int,
    c: int,
    max_rem: int,
)
    requires
        0 <= pos <= limit,
        step_len > 0,
        limit + step_len == bytes.len(),
        c >= 0,
        c + 1 <= max_rem,
        spec_prefix_valid(bytes, pos, limit, c),
        spec_decode_one_insn_v2(bytes, limit) is Some,
        spec_decode_one_insn_v2(bytes, limit).unwrap().0 == step_len,
        spec_decode_one_insn_v2(bytes, limit).unwrap().1,
    ensures
        spec_stream_valid(bytes, pos, max_rem),
    decreases limit - pos,
{
    if pos == limit {
    } else {
        let (len, _it, _ia, _t) = spec_decode_one_insn_v2(bytes, pos).unwrap();
        lemma_finish_stream_valid(bytes, pos + len, limit, step_len, c - 1, max_rem - 1);
    }
}

proof fn lemma_prefix_to_stream_is_start(bytes: Seq<u8>, pos: int, target: int)
    requires
        0 <= pos <= bytes.len(),
    ensures
        spec_prefix_is_start(bytes, pos, bytes.len() as int, target)
            <==> spec_stream_is_start(bytes, pos, target),
    decreases bytes.len() - pos,
{
    if pos == bytes.len() {
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => {}
            Some((len, _it, _ia, _t)) => {
                if len > 0 && pos + len <= bytes.len() {
                    lemma_prefix_to_stream_is_start(bytes, pos + len, target);
                }
            }
        }
    }
}

proof fn lemma_prefix_to_stream_uses_avx2(bytes: Seq<u8>, pos: int)
    requires
        0 <= pos <= bytes.len(),
    ensures
        spec_prefix_uses_avx2(bytes, pos, bytes.len() as int)
            == spec_stream_uses_avx2(bytes, pos),
    decreases bytes.len() - pos,
{
    if pos == bytes.len() {
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => {}
            Some((len, _it, _ia, _t)) => {
                if len > 0 && pos + len <= bytes.len() {
                    lemma_prefix_to_stream_uses_avx2(bytes, pos + len);
                }
            }
        }
    }
}

proof fn lemma_extend_prefix_branches_aligned(
    bytes: Seq<u8>,
    pos: int,
    limit: int,
    step_len: int,
)
    requires
        0 <= pos <= limit,
        step_len > 0,
        limit + step_len <= bytes.len(),
        spec_prefix_branches_aligned(bytes, pos, limit),
        spec_decode_one_insn_v2(bytes, limit) is Some,
        spec_decode_one_insn_v2(bytes, limit).unwrap().0 == step_len,
        match spec_decode_one_insn_v2(bytes, limit).unwrap().3 {
            Some(t) => spec_stream_is_start(bytes, 0, t),
            None => true,
        },
    ensures
        spec_prefix_branches_aligned(bytes, pos, limit + step_len),
    decreases limit - pos,
{
    if pos == limit {
        assert(spec_prefix_branches_aligned(bytes, limit + step_len, limit + step_len));
    } else {
        let (len, _it, _ia, _t) = spec_decode_one_insn_v2(bytes, pos).unwrap();
        lemma_extend_prefix_branches_aligned(bytes, pos + len, limit, step_len);
    }
}

proof fn lemma_prefix_to_stream_branches_aligned(bytes: Seq<u8>, pos: int)
    requires
        0 <= pos <= bytes.len(),
    ensures
        spec_prefix_branches_aligned(bytes, pos, bytes.len() as int)
            <==> spec_stream_branches_aligned(bytes, pos),
    decreases bytes.len() - pos,
{
    if pos == bytes.len() {
    } else {
        match spec_decode_one_insn_v2(bytes, pos) {
            None => {}
            Some((len, _it, _ia, _t)) => {
                if len > 0 && pos + len <= bytes.len() {
                    lemma_prefix_to_stream_branches_aligned(bytes, pos + len);
                }
            }
        }
    }
}

// The induction needs validity: after a decoding failure V2 may reach
// boundaries which do not exist in the old stream.
proof fn lift_start(b: Seq<u8>, p: int, cap: int, t: int)
    requires validator::spec_stream_valid(b,p,cap), validator::spec_stream_is_start(b,p,t),
    ensures spec_stream_is_start(b,p,t),
    decreases b.len()-p,
{
    if p != t {
        let d = validator::spec_decode_one_insn(b,p)->Some_0;
        if p+d.0 == b.len() {
            assert(!validator::spec_stream_is_start(b,p+d.0,t));
        } else {
            lift_start(b,p+d.0,cap-1,t);
        }
    }
}

proof fn lift_suffix(b: Seq<u8>, p: int, rem: int, cap: int)
    requires validator::spec_stream_valid(b,0,cap),
        validator::spec_stream_valid(b,p,rem), validator::spec_stream_branches_aligned(b,p),
    ensures spec_stream_valid(b,p,rem), spec_stream_branches_aligned(b,p),
        spec_stream_uses_avx2(b,p) == validator::spec_stream_uses_avx2(b,p),
    decreases b.len()-p,
{
    let d = validator::spec_decode_one_insn(b,p)->Some_0;
    if let Some(t) = d.3 { lift_start(b,0,cap,t); }
    if p+d.0 < b.len() {
        lift_suffix(b,p+d.0,rem-1,cap);
    } else {
        assert(spec_stream_branches_aligned(b,p+d.0));
        assert(!spec_stream_uses_avx2(b,p+d.0));
        assert(!validator::spec_stream_uses_avx2(b,p+d.0));
    }
}

pub proof fn lemma_l1_stream(b: Seq<u8>, cap: int)
    requires validator::spec_stream_valid(b,0,cap), validator::spec_stream_branches_aligned(b,0),
    ensures spec_stream_valid(b,0,cap), spec_stream_branches_aligned(b,0),
        spec_stream_uses_avx2(b,0) == validator::spec_stream_uses_avx2(b,0),
{
    lift_suffix(b,0,cap,cap);
}

// ---------------------------------------------------------------------------
// 4. Verified Exec Helpers (Refining Spec Exactly, Panic-Free Codegen)
// ---------------------------------------------------------------------------

#[inline(always)]
fn byte_at(code: &[u8], i: usize) -> (res: Option<u8>)
    ensures
        i < code.len() ==> res == Some(code@[i as int]),
        i >= code.len() ==> res is None,
{
    if i < code.len() {
        Some(code[i])
    } else {
        None
    }
}

#[inline(always)]
fn decode_modrm_tail(code: &[u8], modrm_pos: usize) -> (res: Option<usize>)
    requires
        modrm_pos < code.len(),
        code.len() <= MAX_BLOCK_BYTES,
    ensures
        match (res, spec_decode_modrm_tail(code@, modrm_pos as int)) {
            (Some(t), Some(st)) => (t as int) == st && 1 <= t <= 6 && modrm_pos + t <= code.len(),
            (None, None) => true,
            _ => false,
        },
{
    let modrm = byte_at(code, modrm_pos)?;
    let mod_bits = (modrm >> 6) & 3;
    let rm = modrm & 7;

    let tail_len: usize = if mod_bits == 3 {
        1
    } else if mod_bits == 0 {
        if rm == 4 {
            let sib_pos = modrm_pos.wrapping_add(1);
            let sib = byte_at(code, sib_pos)?;
            let base = sib & 7;
            if base == 5 { 6 } else { 2 }
        } else if rm == 5 {
            return None;
        } else {
            1
        }
    } else if mod_bits == 1 {
        if rm == 4 { 3 } else { 2 }
    } else {
        if rm == 4 { 6 } else { 5 }
    };

    if tail_len <= code.len().wrapping_sub(modrm_pos) {
        Some(tail_len)
    } else {
        None
    }
}

#[inline(always)]
fn decode_rel32_target(code: &[u8], disp_pos: usize, next_ip: usize) -> (res: Option<usize>)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        disp_pos + 4 <= code.len(),
        next_ip <= code.len(),
    ensures
        match (res, spec_decode_rel32_target(code@, disp_pos as int, next_ip as int)) {
            (Some(a), Some(b)) => (a as int) == b && a < code.len(),
            (None, None) => true,
            _ => false,
        },
{
    let b0 = byte_at(code, disp_pos)?;
    let b1 = byte_at(code, disp_pos.wrapping_add(1))?;
    let b2 = byte_at(code, disp_pos.wrapping_add(2))?;
    let b3 = byte_at(code, disp_pos.wrapping_add(3))?;
    proof { reveal(spec_decode_rel32_u32); }
    let rel: u32 = (b0 as u32)
        | ((b1 as u32) << 8u32)
        | ((b2 as u32) << 16u32)
        | ((b3 as u32) << 24u32);
    if rel < 0x8000_0000u32 {
        let fwd: usize = rel as usize;
        if fwd < code.len() && next_ip < code.len().wrapping_sub(fwd) {
            Some(next_ip.wrapping_add(fwd))
        } else {
            None
        }
    } else {
        let back_u32: u32 = 0u32.wrapping_sub(rel);
        proof {
            assert((rel >= 0x8000_0000u32) ==> ((0u32.wrapping_sub(rel) as int) == 0x1_0000_0000int - (rel as int)))
                by (nonlinear_arith);
        }
        let back: usize = back_u32 as usize;
        if back <= next_ip {
            let t = next_ip.wrapping_sub(back);
            if t < code.len() { Some(t) } else { None }
        } else {
            None
        }
    }
}

#[inline(always)]
fn decode_vex_insn(code: &[u8], pos: usize) -> (res: Option<(usize, bool, bool, Option<usize>)>)
    requires
        pos < code.len(),
        code.len() <= MAX_BLOCK_BYTES,
        code@[pos as int] == 0xC5u8,
    ensures
        match (res, spec_decode_one_insn(code@, pos as int)) {
            (Some((len, is_term, is_avx2, tgt)), Some((slen, sterm, savx2, stgt))) => {
                &&& (len as int) == slen
                &&& is_term == sterm
                &&& is_avx2 == savx2
                &&& match (tgt, stgt) {
                    (Some(a), Some(b)) => (a as int) == b && a < code.len(),
                    (None, None) => true,
                    _ => false,
                }
                &&& 1 <= len
                &&& pos + len <= code.len()
            }
            (None, None) => true,
            _ => false,
        },
{
    let rem = code.len().wrapping_sub(pos);
    if rem < 3 {
        return None;
    }
    let v1 = byte_at(code, pos.wrapping_add(1))?;
    let op = byte_at(code, pos.wrapping_add(2))?;

    if v1 == 0xF8 && op == 0x77 {
        return Some((3, false, true, None));
    }

    if v1 == 0xF8 && op == 0xAE {
        let mp = pos.wrapping_add(3);
        let modrm = byte_at(code, mp)?;
        let mod_bits = (modrm >> 6) & 3;
        let reg_ext = (modrm >> 3) & 7;
        if mod_bits == 3 || reg_ext != 3 {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        return Some((t.wrapping_add(3), false, true, None));
    }

    if (op == 0x6F || op == 0x7F) && (v1 == 0xFE || v1 == 0xFA || v1 == 0x7E || v1 == 0x7A) {
        let mp = pos.wrapping_add(3);
        if mp >= code.len() {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        return Some((t.wrapping_add(3), false, true, None));
    }

    let pp = v1 & 3;
    let l_bit = (v1 >> 2) & 1;

    if pp == 1
        && (op == 0xD4
            || op == 0xFB
            || op == 0xFE
            || op == 0xFA
            || op == 0xEF
            || op == 0xDB
            || op == 0xEB)
    {
        let mp = pos.wrapping_add(3);
        if mp >= code.len() {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        return Some((t.wrapping_add(3), false, true, None));
    }

    if l_bit == 0
        && (pp == 2 || pp == 3)
        && (op == 0x10 || op == 0x11 || op == 0x58 || op == 0x59 || op == 0x5C)
    {
        let mp = pos.wrapping_add(3);
        let modrm = byte_at(code, mp)?;
        let mod_bits = (modrm >> 6) & 3;
        if (op == 0x10 || op == 0x11) && mod_bits != 3 && ((v1 & 0x78) != 0x78) {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        return Some((t.wrapping_add(3), false, true, None));
    }

    None
}

#[inline(always)]
fn decode_scalar_alu_insn(
    code: &[u8],
    pos: usize,
    b0: u8,
    has_rex: bool,
    prefix_len: usize,
    op_pos: usize,
    op: u8,
) -> (res: Option<(usize, bool, bool, Option<usize>)>)
    requires
        pos < code.len(),
        code.len() <= MAX_BLOCK_BYTES,
        has_rex == (b0 >= 0x40 && b0 <= 0x4F),
        prefix_len == (if has_rex { 1usize } else { 0usize }),
        op_pos == pos + prefix_len,
        op_pos < code.len(),
        b0 == code@[pos as int],
        op == code@[op_pos as int],
    ensures
        match (res, spec_decode_scalar_alu(code@, b0, has_rex, prefix_len as int, op_pos as int, op)) {
            (Some((len, is_term, is_avx2, tgt)), Some((slen, sterm, savx2, stgt))) => {
                &&& len as int == slen
                &&& is_term == sterm
                &&& is_avx2 == savx2
                &&& match (tgt, stgt) {
                    (Some(t), Some(st)) => t as int == st && t < code.len(),
                    (None, None) => true,
                    _ => false,
                }
                &&& 1 <= len
                &&& pos + len <= code.len()
            }
            (None, None) => true,
            _ => false,
        },
{
    let mp = op_pos.wrapping_add(1);
    let base_len = prefix_len.wrapping_add(1);

    if b0 >= 0x48 && b0 <= 0x4F && op >= 0xB8 && op <= 0xBF {
        if code.len().wrapping_sub(op_pos) < 9 {
            return None;
        }
        return Some((prefix_len.wrapping_add(9), false, false, None));
    }

    if has_rex && op == 0x0F {
        if op_pos.wrapping_add(2) >= code.len() {
            return None;
        }
        let op2 = byte_at(code, op_pos.wrapping_add(1))?;
        let mp2 = op_pos.wrapping_add(2);
        if op2 == 0xAF || (b0 >= 0x48 && b0 <= 0x4F && (op2 == 0x44 || op2 == 0x45)) {
            let t = decode_modrm_tail(code, mp2)?;
            return Some((prefix_len.wrapping_add(2).wrapping_add(t), false, false, None));
        }
        if op2 == 0x92 || op2 == 0x94 || op2 == 0x9C {
            let modrm = byte_at(code, mp2)?;
            if (modrm & 0xF8) != 0xC0 {
                return None;
            }
            return Some((prefix_len.wrapping_add(3), false, false, None));
        }
        return None;
    }

    if b0 >= 0x48 && b0 <= 0x4F && op == 0xC1 {
        if op_pos.wrapping_add(2) >= code.len() {
            return None;
        }
        let modrm = byte_at(code, mp)?;
        let ext = (modrm >> 3) & 7;
        let imm = byte_at(code, op_pos.wrapping_add(2))?;
        if (modrm & 0xC0) != 0xC0 || (ext != 4 && ext != 5 && ext != 7) || imm >= 64 {
            return None;
        }
        return Some((prefix_len.wrapping_add(3), false, false, None));
    }

    if op == 0x01
        || op == 0x03
        || op == 0x09
        || op == 0x0B
        || op == 0x21
        || op == 0x23
        || op == 0x29
        || op == 0x2B
        || op == 0x31
        || op == 0x33
        || op == 0x39
        || op == 0x3B
        || op == 0x89
        || op == 0x8B
    {
        if mp >= code.len() {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        return Some((base_len.wrapping_add(t), false, false, None));
    }

    if op == 0x83 {
        if mp >= code.len() {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        if code.len().wrapping_sub(mp) < t.wrapping_add(1) {
            return None;
        }
        return Some((base_len.wrapping_add(t).wrapping_add(1), false, false, None));
    }

    if op == 0x81 {
        if mp >= code.len() {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        if code.len().wrapping_sub(mp) < t.wrapping_add(4) {
            return None;
        }
        return Some((base_len.wrapping_add(t).wrapping_add(4), false, false, None));
    }

    if op == 0xC7 {
        let modrm = byte_at(code, mp)?;
        if ((modrm >> 3) & 7) != 0 {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        if code.len().wrapping_sub(mp) < t.wrapping_add(4) {
            return None;
        }
        return Some((base_len.wrapping_add(t).wrapping_add(4), false, false, None));
    }

    if op == 0xFF {
        let modrm = byte_at(code, mp)?;
        let reg_ext = (modrm >> 3) & 7;
        if reg_ext > 1 {
            return None;
        }
        let t = decode_modrm_tail(code, mp)?;
        return Some((base_len.wrapping_add(t), false, false, None));
    }

    None
}

fn decode_one_insn(code: &[u8], pos: usize) -> (res: Option<(usize, bool, bool, Option<usize>)>)
    requires
        pos < code.len(),
        code.len() <= MAX_BLOCK_BYTES,
    ensures
        match (res, spec_decode_one_insn(code@, pos as int)) {
            (Some((len, is_term, is_avx2, tgt)), Some((slen, sterm, savx2, stgt))) => {
                &&& (len as int) == slen
                &&& is_term == sterm
                &&& is_avx2 == savx2
                &&& match (tgt, stgt) {
                    (Some(a), Some(b)) => (a as int) == b && a < code.len(),
                    (None, None) => true,
                    _ => false,
                }
                &&& 1 <= len
                &&& pos + len <= code.len()
            }
            (None, None) => true,
            _ => false,
        },
{
    let b0 = byte_at(code, pos)?;
    let rem = code.len().wrapping_sub(pos);

    if b0 == 0xC5 {
        return decode_vex_insn(code, pos);
    }

    if b0 == 0x0F {
        if pos.wrapping_add(2) == code.len() {
            let b1 = byte_at(code, pos.wrapping_add(1))?;
            if b1 == 0x0B {
                return Some((2, true, false, None));
            }
        }
        if rem >= 6 {
            let b1 = byte_at(code, pos.wrapping_add(1))?;
            if b1 >= 0x80 && b1 <= 0x8F {
                let target = decode_rel32_target(code, pos.wrapping_add(2), pos.wrapping_add(6))?;
                return Some((6, false, false, Some(target)));
            }
        }
        return None;
    }

    let has_rex = b0 >= 0x40 && b0 <= 0x4F;
    let prefix_len: usize = if has_rex { 1 } else { 0 };
    let op_pos = pos.wrapping_add(prefix_len);
    let op = byte_at(code, op_pos)?;

    if !has_rex {
        if op == 0x90 {
            return Some((1, false, false, None));
        }
        if op == 0xEB || (op >= 0x70 && op <= 0x7F) {
            if code.len().wrapping_sub(op_pos) < 2 {
                return None;
            }
            let rel = byte_at(code, op_pos.wrapping_add(1))?;
            let next_ip = op_pos.wrapping_add(2);
            let target_opt: Option<usize> = if rel < 128 {
                let fwd = rel as usize;
                if fwd < code.len() && next_ip <= code.len().wrapping_sub(1).wrapping_sub(fwd) {
                    Some(next_ip.wrapping_add(fwd))
                } else {
                    None
                }
            } else {
                let back = 256usize.wrapping_sub(rel as usize);
                if back <= next_ip {
                    let t = next_ip.wrapping_sub(back);
                    if t < code.len() { Some(t) } else { None }
                } else {
                    None
                }
            };
            let target = target_opt?;
            return Some((2, false, false, Some(target)));
        }
        if op == 0xE9 {
            if code.len().wrapping_sub(op_pos) < 5 {
                return None;
            }
            let target = decode_rel32_target(code, op_pos.wrapping_add(1), op_pos.wrapping_add(5))?;
            return Some((5, false, false, Some(target)));
        }
    }

    decode_scalar_alu_insn(code, pos, b0, has_rex, prefix_len, op_pos, op)
}


fn decode_ext_v2(code: &[u8], pos: usize) -> (res: Option<usize>)
    requires pos < code.len(), code.len() <= MAX_BLOCK_BYTES,
    ensures match res {
        Some(n) => 1 <= n && pos+n <= code.len()
            && spec_decode_ext_v2(code@,pos as int) == Some((n as int,false,false,None::<int>)),
        None => spec_decode_ext_v2(code@,pos as int) is None,
    },
{
    proof { reveal(spec_decode_ext_v2); }
    let p = byte_at(code,pos)?;
    if p < 0x40 || p > 0x4f { return None; }
    let op = byte_at(code,pos.wrapping_add(1))?;
    let x = byte_at(code,pos.wrapping_add(2))?;
    if op == 0x0f && (x == 0xb6 || ((p & 8) != 0 && (
        x == 0x42 || x == 0x43 || x == 0x4c || x == 0x4d || x == 0x4e || x == 0x4f))) {
        let m = pos.wrapping_add(3);
        if m >= code.len() { return None; }
        let t = decode_modrm_tail(code,m)?;
        Some(t.wrapping_add(3))
    } else if x < 0xc0 && (op == 0x88 || (op == 0xc6 && (x & 0x38) == 0)) {
        let t = decode_modrm_tail(code,pos.wrapping_add(2))?;
        let n = t.wrapping_add(if op == 0xc6 { 3 } else { 2 });
        if pos.wrapping_add(n) <= code.len() { Some(n) } else { None }
    } else { None }
}

fn decode_one_insn_v2(code: &[u8], pos: usize) -> (res: Option<(usize, bool, bool, Option<usize>)>)
    requires
        pos < code.len(),
        code.len() <= MAX_BLOCK_BYTES,
    ensures
        match (res, spec_decode_one_insn_v2(code@, pos as int)) {
            (Some((len, is_term, is_avx2, tgt)), Some((slen, sterm, savx2, stgt))) => {
                &&& (len as int) == slen
                &&& is_term == sterm
                &&& is_avx2 == savx2
                &&& match (tgt, stgt) {
                    (Some(a), Some(b)) => (a as int) == b && a < code.len(),
                    (None, None) => true,
                    _ => false,
                }
                &&& 1 <= len
                &&& pos + len <= code.len()
            }
            (None, None) => true,
            _ => false,
        },
{
    match decode_one_insn(code,pos) {
        Some(d) => Some(d),
        None => Some((decode_ext_v2(code,pos)?,false,false,None)),
    }
}

// ---------------------------------------------------------------------------
// 5. Verified 4096-Bit Instruction-Boundary Bitset (Full Functional + Frame Contracts)
// ---------------------------------------------------------------------------

proof fn lemma_bit_set_self(w: u64, b: u32)
    requires b < 64u32,
    ensures (((w | (1u64 << (b as u64))) >> (b as u64)) & 1u64) != 0u64,
{
    assert(b < 64u32 ==> ((((w | (1u64 << (b as u64))) >> (b as u64)) & 1u64) != 0u64)) by (bit_vector);
}

proof fn lemma_bit_set_other(w: u64, b: u32, k: u32)
    requires b < 64u32, k < 64u32, b != k,
    ensures ((((w | (1u64 << (b as u64))) >> (k as u64)) & 1u64) != 0u64)
        == (((w >> (k as u64)) & 1u64) != 0u64),
{
    assert((b < 64u32 && k < 64u32 && b != k) ==> (
        ((((w | (1u64 << (b as u64))) >> (k as u64)) & 1u64) != 0u64)
            == (((w >> (k as u64)) & 1u64) != 0u64)
    )) by (bit_vector);
}

proof fn lemma_zero_bit(k: u32)
    requires k < 64u32,
    ensures ((0u64 >> (k as u64)) & 1u64) == 0u64,
{
    assert(k < 64u32 ==> ((0u64 >> (k as u64)) & 1u64) == 0u64) by (bit_vector);
}

#[inline(always)]
fn bitset_get(bits: &[u64; 64], idx: usize) -> (set: bool)
    requires
        idx < MAX_BLOCK_BYTES,
    ensures
        set == spec_bitset_contains(bits@, idx as int),
{
    let word = idx.wrapping_shr(6) & 63usize;
    let bit = (idx & 63usize) as u32;
    proof {
        assert(idx.wrapping_shr(6) & 63usize == idx / 64usize) by (bit_vector)
            requires idx < 4096usize;
        assert((idx & 63usize) == idx % 64usize) by (bit_vector)
            requires idx < 4096usize;
        assert(word < 64);
        assert(bit < 64);
    }
    let w = bits[word];
    proof {
        assert(w.wrapping_shr(bit) == (w >> (bit as u64))) by (bit_vector)
            requires bit < 64u32;
    }
    (w.wrapping_shr(bit) & 1u64) != 0u64
}

#[inline(always)]
fn bitset_set(bits: &mut [u64; 64], idx: usize)
    requires
        idx < MAX_BLOCK_BYTES,
    ensures
        spec_bitset_contains(final(bits)@, idx as int),
        forall|j: int| 0 <= j < MAX_BLOCK_BYTES && j != (idx as int) ==>
            spec_bitset_contains(final(bits)@, j) == spec_bitset_contains(old(bits)@, j),
{
    let word = idx.wrapping_shr(6) & 63usize;
    let bit = (idx & 63usize) as u32;
    proof {
        assert(idx.wrapping_shr(6) & 63usize == idx / 64usize) by (bit_vector)
            requires idx < 4096usize;
        assert((idx & 63usize) == idx % 64usize) by (bit_vector)
            requires idx < 4096usize;
        assert(word < 64);
        assert(bit < 64);
    }
    let prev = bits[word];
    let mask = 1u64.wrapping_shl(bit);
    proof {
        assert(1u64.wrapping_shl(bit) == (1u64 << (bit as u64))) by (bit_vector)
            requires bit < 64u32;
    }
    bits[word] = prev | mask;
    proof {
        lemma_bit_set_self(prev, bit);
        assert forall|j: int| 0 <= j < MAX_BLOCK_BYTES && j != (idx as int) implies
            spec_bitset_contains(final(bits)@, j) == spec_bitset_contains(old(bits)@, j)
        by {
            let jw = j / 64;
            let jb = (j % 64) as u32;
            if jw == (word as int) {
                assert(jb != bit);
                lemma_bit_set_other(prev, bit, jb);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 6. Main Total Validator (`validate_stream_v2`, 100% Gate 8 Total)
// ---------------------------------------------------------------------------

/// Main total validator (`validate_stream_v2`, 100% Gate 8 Total).
/// Proves BOTH soundness (`Ok ==> spec_stream_valid && spec_stream_branches_aligned && ...`)
/// AND completeness (`1 <= len <= MAX_BLOCK_BYTES && 1 <= max_insns <= MAX_BLOCK_INSNS
/// && spec_stream_valid && spec_stream_branches_aligned ==> Ok`).
#[inline(never)]
fn validate_stream_v2(code: &[u8], max_insns: usize) -> (res: Result<BlockReport, ValidateErr>)
    ensures
        code.len() == 0 ==> res == Err(ValidateErr::Empty),
        code.len() > MAX_BLOCK_BYTES ==> res == Err(ValidateErr::TooLarge),
        (code.len() > 0 && code.len() <= MAX_BLOCK_BYTES && max_insns == 0)
            ==> res == Err(ValidateErr::BudgetZero),
        (code.len() > 0 && code.len() <= MAX_BLOCK_BYTES && max_insns > MAX_BLOCK_INSNS)
            ==> res == Err(ValidateErr::BudgetTooLarge),
        (1 <= code.len() <= MAX_BLOCK_BYTES
            && 1 <= max_insns <= MAX_BLOCK_INSNS
            && spec_stream_valid(code@, 0, max_insns as int)
            && spec_stream_branches_aligned(code@, 0)) ==> res is Ok,
        res is Ok ==> {
            let r = res->Ok_0;
            &&& r.byte_len == code.len()
            &&& 2 <= r.byte_len <= MAX_BLOCK_BYTES
            &&& 1 <= r.insn_count <= max_insns
            &&& r.insn_count <= MAX_BLOCK_INSNS
            &&& r.digest == spec_block_digest(code@)
            &&& r.sha256.words_spec() =~= spec_sha256(code@)
            &&& r.uses_avx2 == spec_stream_uses_avx2(code@, 0)
            &&& spec_stream_valid(code@, 0, max_insns as int)
            &&& spec_stream_branches_aligned(code@, 0)
            &&& code@[code.len() - 2] == 0x0Fu8
            &&& code@[code.len() - 1] == 0x0Bu8
        },
{
    if code.len() == 0 {
        return Err(ValidateErr::Empty);
    }
    if code.len() > MAX_BLOCK_BYTES {
        return Err(ValidateErr::TooLarge);
    }
    if max_insns == 0 {
        return Err(ValidateErr::BudgetZero);
    }
    if max_insns > MAX_BLOCK_INSNS {
        return Err(ValidateErr::BudgetTooLarge);
    }

    let mut starts: [u64; 64] = [0u64; 64];
    proof {
        assert forall|j: int| 0 <= j < MAX_BLOCK_BYTES implies !spec_bitset_contains(starts@, j) by {
            lemma_zero_bit((j % 64) as u32);
        }
    }

    let mut pos: usize = 0;
    let mut insns: usize = 0;
    let mut uses_avx2: bool = false;
    let mut terminated: bool = false;

    while pos < code.len()
        invariant
            0 <= pos <= code.len(),
            1 <= code.len() <= MAX_BLOCK_BYTES,
            insns <= max_insns,
            1 <= max_insns <= MAX_BLOCK_INSNS,
            pos == 0 ==> insns == 0 && !terminated,
            pos > 0 ==> insns >= 1,
            !terminated ==> spec_prefix_valid(code@, 0, pos as int, insns as int),
            terminated ==> (
                pos == code.len()
                && code.len() >= 2
                && code@[code.len() - 2] == 0x0Fu8
                && code@[code.len() - 1] == 0x0Bu8
                && spec_stream_valid(code@, 0, max_insns as int)
            ),
            uses_avx2 == spec_prefix_uses_avx2(code@, 0, pos as int),
            (spec_stream_valid(code@, 0, max_insns as int) && !terminated) ==>
                spec_stream_valid(code@, pos as int, (max_insns - insns) as int),
            forall|j: int| 0 <= j < MAX_BLOCK_BYTES ==>
                spec_bitset_contains(starts@, j) == spec_prefix_is_start(code@, 0, pos as int, j),
        decreases code.len() - pos,
    {
        if insns >= max_insns {
            return Err(ValidateErr::TooManyInsns);
        }
        let decoded = match decode_one_insn_v2(code, pos) {
            Some(d) => d,
            None => return Err(ValidateErr::DisallowedInsn),
        };
        let (len, is_term, is_avx2, _tgt) = decoded;
        let next_pos = pos.wrapping_add(len);
        if is_term && next_pos != code.len() {
            return Err(ValidateErr::DisallowedInsn);
        }
        if !is_term && next_pos == code.len() {
            return Err(ValidateErr::MissingTerminator);
        }

        bitset_set(&mut starts, pos);
        proof {
            assert forall|j: int| 0 <= j < MAX_BLOCK_BYTES implies
                spec_bitset_contains(starts@, j) == spec_prefix_is_start(code@, 0, next_pos as int, j)
            by {
                lemma_extend_prefix_is_start(code@, 0, pos as int, len as int, insns as int, j);
            }
            lemma_extend_prefix_uses_avx2(code@, 0, pos as int, len as int, is_avx2, insns as int);
            if is_term {
                reveal(spec_decode_ext_v2);
                lemma_finish_stream_valid(code@, 0, pos as int, len as int, insns as int, max_insns as int);
            } else {
                lemma_extend_prefix_valid_nonterm(code@, 0, pos as int, len as int, insns as int);
            }
        }

        if is_avx2 {
            uses_avx2 = true;
        }
        if is_term {
            terminated = true;
        }
        pos = next_pos;
        insns = insns.wrapping_add(1);
    }

    if !terminated {
        return Err(ValidateErr::MissingTerminator);
    }

    proof {
        assert forall|j: int| 0 <= j < MAX_BLOCK_BYTES implies
            spec_bitset_contains(starts@, j) == spec_stream_is_start(code@, 0, j)
        by {
            lemma_prefix_to_stream_is_start(code@, 0, j);
        }
        lemma_prefix_to_stream_uses_avx2(code@, 0);
    }

    let mut pos2: usize = 0;
    while pos2 < code.len()
        invariant
            0 <= pos2 <= code.len(),
            2 <= code.len() <= MAX_BLOCK_BYTES,
            1 <= max_insns <= MAX_BLOCK_INSNS,
            spec_stream_valid(code@, 0, max_insns as int),
            spec_prefix_branches_aligned(code@, 0, pos2 as int),
            spec_stream_branches_aligned(code@, 0) ==> spec_stream_branches_aligned(code@, pos2 as int),
            forall|j: int| 0 <= j < MAX_BLOCK_BYTES ==>
                spec_bitset_contains(starts@, j) == spec_stream_is_start(code@, 0, j),
        decreases code.len() - pos2,
    {
        let decoded = match decode_one_insn_v2(code, pos2) {
            Some(d) => d,
            None => return Err(ValidateErr::DisallowedInsn),
        };
        let (len, _is_term, _is_avx2, tgt_opt) = decoded;
        if let Some(tgt) = tgt_opt {
            if !bitset_get(&starts, tgt) {
                return Err(ValidateErr::InvalidBranchTarget);
            }
        }
        let next_pos2 = pos2.wrapping_add(len);
        proof {
            lemma_extend_prefix_branches_aligned(code@, 0, pos2 as int, len as int);
        }
        pos2 = next_pos2;
    }

    proof {
        lemma_prefix_to_stream_branches_aligned(code@, 0);
    }

    let digest = block_digest(code);
    let sha256 = sha256_bytes(code);
    Ok(BlockReport {
        byte_len: code.len(),
        insn_count: insns,
        uses_avx2,
        digest,
        sha256,
    })
}

// The locked contract bounds the instruction count but does not specify
// its exact value. Preserve the actual result, including every field,
// rather than inventing a uniqueness lemma about that weaker contract.
pub open spec fn select_report(old_result: Result<BlockReport, ValidateErr>,
    fallback: Result<BlockReport, ValidateErr>) -> Result<BlockReport, ValidateErr>
{
    if old_result is Ok { old_result } else { fallback }
}

// L1 quantifies over every possible successful report permitted by the
// locked contract. No uniqueness assumption about the count is needed.
pub proof fn lemma_l1_report(b: Seq<u8>, cap: int, r: BlockReport,
    fallback: Result<BlockReport, ValidateErr>)
    requires
        1 <= cap <= MAX_BLOCK_INSNS,
        2 <= b.len() <= MAX_BLOCK_BYTES,
        validator::spec_stream_valid(b, 0, cap),
        validator::spec_stream_branches_aligned(b, 0),
        r.byte_len == b.len(), 1 <= r.insn_count <= cap,
        r.digest == spec_block_digest(b),
        r.sha256.words_spec() =~= spec_sha256(b),
        r.uses_avx2 == validator::spec_stream_uses_avx2(b, 0),
        b[b.len()-2] == 0x0f, b[b.len()-1] == 0x0b,
    ensures
        select_report(Ok(r), fallback) == Ok(r),
        spec_report_v2(b, cap, r),
{
    lemma_l1_stream(b, cap);
}

pub open spec fn spec_report_v2(b: Seq<u8>, cap: int, r: BlockReport) -> bool {
    &&& 1 <= cap <= MAX_BLOCK_INSNS
    &&& 2 <= b.len() <= MAX_BLOCK_BYTES && r.byte_len == b.len()
    &&& 1 <= r.insn_count <= cap
    &&& r.digest == spec_block_digest(b)
    &&& r.sha256.words_spec() =~= spec_sha256(b)
    &&& r.uses_avx2 == spec_stream_uses_avx2(b, 0)
    &&& spec_stream_valid(b, 0, cap)
    &&& spec_stream_branches_aligned(b, 0)
    &&& b[b.len()-2] == 0x0f && b[b.len()-1] == 0x0b
}

// Check the relational postcondition against the actual locked invocation.
// Only a refusal enters the extended scanner.
#[inline(never)]
pub fn validate_block_v2(code: &[u8], max_insns: usize) -> (res: Result<BlockReport, ValidateErr>)
    ensures
        code.len() == 0 ==> res == Err(ValidateErr::Empty),
        code.len() > MAX_BLOCK_BYTES ==> res == Err(ValidateErr::TooLarge),
        (code.len() > 0 && code.len() <= MAX_BLOCK_BYTES && max_insns == 0)
            ==> res == Err(ValidateErr::BudgetZero),
        (code.len() > 0 && code.len() <= MAX_BLOCK_BYTES && max_insns > MAX_BLOCK_INSNS)
            ==> res == Err(ValidateErr::BudgetTooLarge),
        (1 <= code.len() <= MAX_BLOCK_BYTES
            && 1 <= max_insns <= MAX_BLOCK_INSNS
            && spec_stream_valid(code@, 0, max_insns as int)
            && spec_stream_branches_aligned(code@, 0)) ==> res is Ok,
        res is Ok ==> spec_report_v2(code@, max_insns as int, res->Ok_0),
{
    let prior = validator::validate_block(code, max_insns);
    let result = match prior {
        Ok(r) => Ok(r),
        Err(_) => validate_stream_v2(code, max_insns),
    };
    assert(result == select_report(prior, result));
    proof {
        if let Ok(r) = prior {
            lemma_l1_report(code@, max_insns as int, r, result);
        }
    }
    assert(prior is Ok ==> result == prior);
    result
}

// ---------------------------------------------------------------------------
// 7. Live-Swap Slot (`KEdit`) with Formal "Refusal Changes Nothing Else" (P1-6)
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct LiveSwapSlotV2 {
    active_version: u64,
    active_hash: u64,
    active_sha256: Sha256Digest,
    active_len: usize,
    active_insns: usize,
    active_uses_avx2: bool,
    swap_count: u64,
}

impl LiveSwapSlotV2 {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& self.active_version == self.swap_count
        &&& (self.swap_count == 0 ==> (
            self.active_len == 0
                && self.active_insns == 0
                && !self.active_uses_avx2
        ))
        &&& (self.swap_count > 0 ==> (
            2 <= self.active_len <= MAX_BLOCK_BYTES
                && 1 <= self.active_insns <= MAX_BLOCK_INSNS
        ))
    }

    pub closed spec fn spec_version(self) -> u64 { self.active_version }
    pub closed spec fn spec_hash(self) -> u64 { self.active_hash }
    pub closed spec fn spec_sha256(self) -> Sha256Digest { self.active_sha256 }
    pub closed spec fn spec_len(self) -> usize { self.active_len }
    pub closed spec fn spec_insns(self) -> usize { self.active_insns }
    pub closed spec fn spec_uses_avx2(self) -> bool { self.active_uses_avx2 }
    pub closed spec fn spec_swap_count(self) -> u64 { self.swap_count }

    pub fn new() -> (s: Self)
        ensures
            s.spec_version() == 0,
            s.spec_hash() == 0,
            s.spec_sha256() == Sha256Digest::ZERO,
            s.spec_len() == 0,
            s.spec_insns() == 0,
            !s.spec_uses_avx2(),
            s.spec_swap_count() == 0,
    {
        LiveSwapSlotV2 {
            active_version: 0,
            active_hash: 0,
            active_sha256: Sha256Digest::ZERO,
            active_len: 0,
            active_insns: 0,
            active_uses_avx2: false,
            swap_count: 0,
        }
    }

    pub fn active_version(&self) -> (v: u64)
        ensures v == self.spec_version(),
        no_unwind
    {
        self.active_version
    }

    pub fn active_hash(&self) -> (h: u64)
        ensures h == self.spec_hash(),
        no_unwind
    {
        self.active_hash
    }

    pub fn active_sha256(&self) -> (h: Sha256Digest)
        ensures h == self.spec_sha256(),
        no_unwind
    {
        self.active_sha256
    }

    pub fn active_len(&self) -> (n: usize)
        ensures n == self.spec_len(),
        no_unwind
    {
        self.active_len
    }

    pub fn active_insns(&self) -> (n: usize)
        ensures n == self.spec_insns(),
    {
        self.active_insns
    }

    pub fn active_uses_avx2(&self) -> (b: bool)
        ensures b == self.spec_uses_avx2(),
    {
        self.active_uses_avx2
    }

    pub fn swap_count(&self) -> (n: u64)
        ensures n == self.spec_swap_count(),
    {
        self.swap_count
    }

    /// Atomically validate and commit a candidate block into this live-swap slot.
    ///
    /// **Formal P1-6 ("Refusal Changes Nothing Else") + Closed-CFG Theorem:**
    /// - On `Err(_)`: `*final(self) == *old(self)` holds unconditionally.
    /// - On `Ok(r)`: `code@` satisfies `spec_stream_valid`, `spec_stream_branches_aligned`,
    ///   terminates with `ud2` (`0x0F 0x0B`), and uses AVX2 only if `avx2_enabled`.
    pub fn try_admit_and_swap(
        &mut self,
        code: &[u8],
        max_insns: usize,
        avx2_enabled: bool,
    ) -> (res: Result<BlockReport, ValidateErr>)
        ensures
            res is Err ==> *final(self) == *old(self),
            res is Ok ==> {
                let r = res->Ok_0;
                &&& spec_stream_valid(code@, 0, max_insns as int)
                &&& spec_stream_branches_aligned(code@, 0)
                &&& (!spec_stream_uses_avx2(code@, 0) || avx2_enabled)
                &&& code@[code.len() - 2] == 0x0Fu8
                &&& code@[code.len() - 1] == 0x0Bu8
                &&& final(self).spec_version() == old(self).spec_version() + 1
                &&& final(self).spec_swap_count() == old(self).spec_swap_count() + 1
                &&& final(self).spec_hash() == r.digest
                &&& final(self).spec_sha256() == r.sha256
                &&& final(self).spec_len() == code.len()
                &&& final(self).spec_insns() == r.insn_count
                &&& final(self).spec_uses_avx2() == r.uses_avx2
                &&& r.digest == spec_block_digest(code@)
                &&& r.sha256.words_spec() =~= spec_sha256(code@)
            },
    {
        proof { use_type_invariant(&*self); }
        let rep = match validate_block_v2(code, max_insns) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        if rep.uses_avx2 && !avx2_enabled {
            return Err(ValidateErr::Avx2Disabled);
        }
        if self.active_version == u64::MAX || self.swap_count == u64::MAX {
            return Err(ValidateErr::VersionOverflow);
        }
        *self = LiveSwapSlotV2 {
            active_version: self.active_version.wrapping_add(1),
            active_hash: rep.digest,
            active_sha256: rep.sha256,
            active_len: rep.byte_len,
            active_insns: rep.insn_count,
            active_uses_avx2: rep.uses_avx2,
            swap_count: self.swap_count.wrapping_add(1),
        };
        Ok(rep)
    }
}

} // verus!

verus! {
// Public total view of the same decoder used by the stream check.
pub fn decode_at_v2(code:&[u8], pos:usize) -> (res:Option<(usize,bool,bool,Option<usize>)>)
    ensures res.is_some() ==> 1 <= res.unwrap().0 && pos + res.unwrap().0 <= code.len()
        && spec_decode_one_insn_v2(code@,pos as int) == Some((res.unwrap().0 as int,
            res.unwrap().1,res.unwrap().2,match res.unwrap().3 {Some(t)=>Some(t as int),None=>None})),
{
    if pos>=code.len() || code.len()>MAX_BLOCK_BYTES {None}
    else {decode_one_insn_v2(code,pos)}
}

}
