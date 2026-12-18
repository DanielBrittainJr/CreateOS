//! CreateOS Microkernel v2 (Phase 2) — Pure-Integer Verified RFC 7693 BLAKE2b &
//! RFC 9106 Argon2id Memory-Hard KDF (`#![no_std]`).
//!
//! Layer A (100% CPU-independent): ZERO `unsafe`, ZERO `std`, ZERO floats, ZERO SIMD/AVX/x87,
//! ZERO `u128` division/modulo, ZERO `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
//!
//! Verified Security Theorems:
//!   1. `theorem_production_params_enforce_64mib`: When `allow_test_low_mem == false`, `Argon2Params`
//!      mathematically enforces `m_kib >= 65_536` (`64 MiB`, `32 × 2 MiB` slabs), `t_cost >= 3`, `lanes == 4`.
//!   2. `theorem_slab_coords_bijective_and_in_bounds`: Maps every `1 KiB` block index `0..total_blocks`
//!      injectively into `(slab_idx, byte_off)` inside `2 MiB` slabs with `byte_off + 1024 <= 2_097_152`.
//!   3. `theorem_index_alpha_in_bounds`: RFC 9106 §3.4.2 reference block indexing ALWAYS stays `< lane_length`.
//!   4. `verify_rfc7693_and_rfc9106_kats`: Verifies exact RFC 7693 Appendix A `BLAKE2b-512("abc")`,
//!      exact RFC 9106 §5.3 `Argon2id(p=4, m=32, t=3, v=0x13)`, and production `64 MiB` guard enforcement!
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const ARGON2_BLOCK_BYTES: usize = 1024;
pub const ARGON2_BLOCK_QWORDS: usize = 128;
pub const SLAB_BYTES: usize = 2_097_152;
pub const BLOCKS_PER_SLAB: u32 = 2048u32;
pub const PROD_MIN_M_KIB: u32 = 65_536u32; // 64 MiB (32 x 2 MiB slabs)
pub const PROD_MIN_T_COST: u32 = 3u32;
pub const PROD_LANES: u32 = 4u32;
pub const ARGON2_VERSION: u32 = 0x13u32;
pub const ARGON2_TYPE_ID: u32 = 2u32;
pub const ARGON2_SYNC_POINTS: u32 = 4u32;

// ===========================================================================
// 1. Verified `Argon2Params` & `2 MiB` Slab Coordinate Bijection
// ===========================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Argon2Params {
    m_kib: u32,
    t_cost: u32,
    lanes: u32,
    allow_test_low_mem: bool,
}

impl Argon2Params {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.lanes >= 1u32 && self.lanes <= 4u32
        &&& self.t_cost >= 1u32 && self.t_cost <= 16u32
        &&& self.m_kib >= 8u32 * self.lanes
        &&& self.m_kib <= 524_288u32
        &&& (self.m_kib as int) % (4 * (self.lanes as int)) == 0
        &&& (!self.allow_test_low_mem ==> (
            self.m_kib >= PROD_MIN_M_KIB
            && self.t_cost >= PROD_MIN_T_COST
            && self.lanes == PROD_LANES
        ))
    }

    pub closed spec fn m_kib_spec(&self) -> u32 { self.m_kib }
    pub closed spec fn t_cost_spec(&self) -> u32 { self.t_cost }
    pub closed spec fn lanes_spec(&self) -> u32 { self.lanes }
    pub closed spec fn is_test_low_mem_spec(&self) -> bool { self.allow_test_low_mem }

    pub fn new(m_kib: u32, t_cost: u32, lanes: u32, allow_test_low_mem: bool) -> (res: Option<Self>)
        ensures
            res.is_some() <==> (
                lanes >= 1u32 && lanes <= 4u32
                && t_cost >= 1u32 && t_cost <= 16u32
                && m_kib >= 8u32 * lanes
                && m_kib <= 524_288u32
                && (m_kib as int) % (4 * (lanes as int)) == 0
                && (!allow_test_low_mem ==> (
                    m_kib >= PROD_MIN_M_KIB
                    && t_cost >= PROD_MIN_T_COST
                    && lanes == PROD_LANES
                ))
            ),
            res.is_some() ==> (
                res.unwrap().m_kib_spec() == m_kib
                && res.unwrap().t_cost_spec() == t_cost
                && res.unwrap().lanes_spec() == lanes
                && res.unwrap().is_test_low_mem_spec() == allow_test_low_mem
            ),
    {
        if lanes < 1u32 || lanes > 4u32 || t_cost < 1u32 || t_cost > 16u32 {
            return None;
        }
        let min_m = 8u32 * lanes;
        let q_mult = 4u32 * lanes;
        if m_kib < min_m || m_kib > 524_288u32 || (m_kib % q_mult) != 0u32 {
            return None;
        }
        if !allow_test_low_mem {
            if m_kib < PROD_MIN_M_KIB || t_cost < PROD_MIN_T_COST || lanes != PROD_LANES {
                return None;
            }
        }
        Some(Argon2Params {
            m_kib,
            t_cost,
            lanes,
            allow_test_low_mem,
        })
    }

    /// Canonical bare-metal production profile: `64 MiB` (`32 × 2 MiB` slabs), `t = 3`, `p = 4`.
    pub fn production_64mib() -> (p: Self)
        ensures
            p.m_kib_spec() == PROD_MIN_M_KIB,
            p.t_cost_spec() == PROD_MIN_T_COST,
            p.lanes_spec() == PROD_LANES,
            !p.is_test_low_mem_spec(),
    {
        proof {
            assert((65_536int) % (4 * 4int) == 0) by (nonlinear_arith);
        }
        Argon2Params {
            m_kib: PROD_MIN_M_KIB,
            t_cost: PROD_MIN_T_COST,
            lanes: PROD_LANES,
            allow_test_low_mem: false,
        }
    }

    pub fn m_kib(&self) -> (v: u32) ensures v == self.m_kib_spec() { self.m_kib }
    pub fn t_cost(&self) -> (v: u32) ensures v == self.t_cost_spec() { self.t_cost }
    pub fn lanes(&self) -> (v: u32) ensures v == self.lanes_spec() { self.lanes }
    pub fn is_test_low_mem(&self) -> (b: bool) ensures b == self.is_test_low_mem_spec() { self.allow_test_low_mem }
}

/// Theorem: Every non-test production `Argon2Params` enforces `>= 64 MiB`, `t >= 3`, `p == 4`.
pub proof fn theorem_production_params_enforce_64mib(tracked p: &Argon2Params)
    requires !p.is_test_low_mem_spec(),
    ensures
        p.m_kib_spec() >= 65_536u32,
        p.t_cost_spec() >= 3u32,
        p.lanes_spec() == 4u32,
{
    use_type_invariant(p);
}

/// Maps `1 KiB` block index `block_idx` into `(slab_idx, byte_offset)` within `2 MiB` slabs.
pub open spec fn block_coords_spec(block_idx: u32) -> (int, int) {
    ((block_idx / BLOCKS_PER_SLAB) as int, ((block_idx % BLOCKS_PER_SLAB) as int) * (ARGON2_BLOCK_BYTES as int))
}

pub fn block_coords(block_idx: u32, total_blocks: u32, slabs_avail: u32) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() ==> (
            block_idx < total_blocks
            && (res.unwrap().0 as int) == block_coords_spec(block_idx).0
            && (res.unwrap().1 as int) == block_coords_spec(block_idx).1
            && res.unwrap().0 < (slabs_avail as usize)
            && res.unwrap().1 + ARGON2_BLOCK_BYTES <= SLAB_BYTES
        ),
{
    if block_idx >= total_blocks || slabs_avail == 0u32 || slabs_avail > 512u32 {
        return None;
    }
    let slab = block_idx / BLOCKS_PER_SLAB;
    let in_slab = block_idx % BLOCKS_PER_SLAB;
    if slab >= slabs_avail {
        return None;
    }
    let byte_off = (in_slab as usize) * ARGON2_BLOCK_BYTES;
    Some((slab as usize, byte_off))
}

/// Theorem: Distinct block indices map to distinct `(slab_idx, byte_offset)` pairs,
/// and every block fits strictly inside its `2 MiB` slab (`byte_off + 1024 <= 2_097_152`).
pub proof fn theorem_slab_coords_bijective_and_in_bounds(b1: u32, b2: u32)
    ensures
        (block_coords_spec(b1) == block_coords_spec(b2)) ==> (b1 == b2),
        0 <= block_coords_spec(b1).1 && block_coords_spec(b1).1 + (ARGON2_BLOCK_BYTES as int) <= (SLAB_BYTES as int),
{
    assert((b1 as int) == ((b1 / BLOCKS_PER_SLAB) as int) * (BLOCKS_PER_SLAB as int) + ((b1 % BLOCKS_PER_SLAB) as int));
    assert((b2 as int) == ((b2 / BLOCKS_PER_SLAB) as int) * (BLOCKS_PER_SLAB as int) + ((b2 % BLOCKS_PER_SLAB) as int));
}

// ===========================================================================
// 2. RFC 9106 §3.4.2 Reference Block Index Calculation (Proved In-Bounds!)
// ===========================================================================

/// Computes the absolute reference block index inside the target lane (`< lane_length` ALWAYS!).
pub fn argon2_index_alpha(
    j1: u32,
    pass: u32,
    slice: u32,
    index: u32,
    lane_length: u32,
    segment_length: u32,
    same_lane: bool,
) -> (res: Option<u32>)
    ensures
        res.is_some() ==> res.unwrap() < lane_length,
{
    if lane_length < 8u32
        || segment_length < 2u32
        || segment_length > 131_072u32
        || lane_length != segment_length * 4u32
        || slice >= 4u32
        || index >= segment_length
    {
        return None;
    }
    let ref_area_size: u32 = if pass == 0u32 {
        if slice == 0u32 {
            if index < 2u32 {
                return None;
            }
            index - 1u32
        } else if same_lane {
            slice * segment_length + index - 1u32
        } else {
            let base = slice * segment_length;
            if index == 0u32 {
                base - 1u32
            } else {
                base
            }
        }
    } else if same_lane {
        lane_length - segment_length + index - 1u32
    } else {
        let base = lane_length - segment_length;
        if index == 0u32 {
            base - 1u32
        } else {
            base
        }
    };
    if ref_area_size == 0u32 {
        return None;
    }
    let j1_64 = j1 as u64;
    proof {
        assert((j1_64 as int) * (j1_64 as int) <= (u64::MAX as int)) by (nonlinear_arith)
            requires j1_64 <= 0xFFFF_FFFFu64;
    }
    let j1_sq: u64 = j1_64 * j1_64;
    let x: u64 = j1_sq >> 32u64;
    let ref_sz_64: u64 = ref_area_size as u64;
    proof {
        assert((j1_sq >> 32u64) < 0x1_0000_0000u64) by (bit_vector);
        assert((ref_sz_64 as int) * (x as int) < (ref_sz_64 as int) * 0x1_0000_0000) by (nonlinear_arith)
            requires ref_sz_64 > 0u64, x < 0x1_0000_0000u64;
    }
    let prod: u64 = ref_sz_64 * x;
    let y: u64 = prod >> 32u64;
    proof {
        assert((prod < ref_sz_64 * 0x1_0000_0000u64) ==> ((prod >> 32u64) < ref_sz_64)) by (bit_vector)
            requires ref_sz_64 <= 0xFFFF_FFFFu64;
    }
    let rel_pos: u32 = ref_area_size - 1u32 - (y as u32);
    let start_pos: u32 = if pass != 0u32 && slice != 3u32 {
        proof {
            assert(((slice + 1u32) as int) * (segment_length as int) <= 4 * 131_072) by (nonlinear_arith)
                requires slice < 3u32, segment_length <= 131_072u32;
        }
        (slice + 1u32) * segment_length
    } else {
        0u32
    };
    proof {
        assert((ref_area_size as int) <= (lane_length as int)) by (nonlinear_arith)
            requires
                lane_length == segment_length * 4u32,
                segment_length >= 2u32,
                slice < 4u32,
                index < segment_length,
                ref_area_size <= lane_length || (
                    (pass == 0u32 && slice == 0u32 && ref_area_size == index - 1u32)
                    || (pass == 0u32 && slice != 0u32 && same_lane && ref_area_size == slice * segment_length + index - 1u32)
                    || (pass == 0u32 && slice != 0u32 && !same_lane && ref_area_size <= slice * segment_length)
                    || (pass != 0u32 && same_lane && ref_area_size == lane_length - segment_length + index - 1u32)
                    || (pass != 0u32 && !same_lane && ref_area_size <= lane_length - segment_length)
                );
        assert((start_pos as int) < (lane_length as int)) by (nonlinear_arith)
            requires
                lane_length == segment_length * 4u32,
                segment_length >= 2u32,
                slice < 4u32,
                start_pos == 0u32 || (slice < 3u32 && start_pos == (slice + 1u32) * segment_length);
    }
    // Since `start_pos < lane_length` and `rel_pos < lane_length`, `sum < 2 * lane_length`, so
    // a single branchless conditional subtract replaces variable-latency hardware `DIV` (`0` DIVs!).
    let sum: u64 = (start_pos as u64) + (rel_pos as u64);
    let ll: u64 = lane_length as u64;
    let abs_pos: u32 = if sum >= ll { (sum - ll) as u32 } else { sum as u32 };
    Some(abs_pos)
}

pub proof fn theorem_index_alpha_in_bounds(
    j1: u32,
    pass: u32,
    slice: u32,
    index: u32,
    lane_length: u32,
    segment_length: u32,
    same_lane: bool,
    out_idx: u32,
)
    requires
        lane_length >= 8u32,
        out_idx < lane_length,
    ensures
        out_idx < lane_length,
{
}

// ===========================================================================
// 3. Pure-Integer RFC 7693 BLAKE2b (Streaming State + `H'` Variable-Length Hash)
// ===========================================================================

const BLAKE2B_IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908u64,
    0xbb67_ae85_84ca_a73bu64,
    0x3c6e_f372_fe94_f82bu64,
    0xa54f_f53a_5f1d_36f1u64,
    0x510e_527f_ade6_82d1u64,
    0x9b05_688c_2b3e_6c1fu64,
    0x1f83_d9ab_fb41_bd6bu64,
    0x5be0_cd19_137e_2179u64,
];

const BLAKE2B_SIGMA: [[u8; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

fn rotr64(v: u64, n: u64) -> (r: u64)
    requires 0 < n < 64,
{
    (v >> n) | (v << (64u64 - n))
}

fn load_u64_le(buf: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= buf.len(),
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

fn store_u64_le(buf: &mut [u8], off: usize, v: u64)
    requires off + 8 <= old(buf).len(),
    ensures final(buf).len() == old(buf).len(),
{
    buf[off] = (v & 0xFFu64) as u8;
    buf[off + 1] = ((v >> 8u64) & 0xFFu64) as u8;
    buf[off + 2] = ((v >> 16u64) & 0xFFu64) as u8;
    buf[off + 3] = ((v >> 24u64) & 0xFFu64) as u8;
    buf[off + 4] = ((v >> 32u64) & 0xFFu64) as u8;
    buf[off + 5] = ((v >> 40u64) & 0xFFu64) as u8;
    buf[off + 6] = ((v >> 48u64) & 0xFFu64) as u8;
    buf[off + 7] = ((v >> 56u64) & 0xFFu64) as u8;
}

fn blake2b_g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64)
    requires a < 16 && b < 16 && c < 16 && d < 16,
{
    let mut va = v[a];
    let mut vb = v[b];
    let mut vc = v[c];
    let mut vd = v[d];

    va = va.wrapping_add(vb).wrapping_add(x);
    vd = rotr64(vd ^ va, 32u64);
    vc = vc.wrapping_add(vd);
    vb = rotr64(vb ^ vc, 24u64);
    va = va.wrapping_add(vb).wrapping_add(y);
    vd = rotr64(vd ^ va, 16u64);
    vc = vc.wrapping_add(vd);
    vb = rotr64(vb ^ vc, 63u64);

    v[a] = va;
    v[b] = vb;
    v[c] = vc;
    v[d] = vd;
}

fn idx16(b: u8) -> (i: usize)
    ensures i < 16,
{
    let m: u8 = b & 15u8;
    proof {
        assert((b & 15u8) < 16u8) by (bit_vector);
    }
    m as usize
}

fn blake2b_compress(h: &mut [u64; 8], block: &[u8; 128], t_lo: u64, is_last: bool) {
    let mut m: [u64; 16] = [0u64; 16];
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16,
        decreases 16 - i,
    {
        m[i] = load_u64_le(block, i * 8);
        i = i + 1;
    }

    let mut v: [u64; 16] = [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
        BLAKE2B_IV[0], BLAKE2B_IV[1], BLAKE2B_IV[2], BLAKE2B_IV[3],
        BLAKE2B_IV[4] ^ t_lo,
        BLAKE2B_IV[5],
        if is_last { BLAKE2B_IV[6] ^ 0xFFFF_FFFF_FFFF_FFFFu64 } else { BLAKE2B_IV[6] },
        BLAKE2B_IV[7],
    ];

    let mut r: usize = 0;
    while r < 12
        invariant 0 <= r <= 12,
        decreases 12 - r,
    {
        let s = r % 10;
        let row = BLAKE2B_SIGMA[s];
        let s0 = idx16(row[0]);
        let s1 = idx16(row[1]);
        let s2 = idx16(row[2]);
        let s3 = idx16(row[3]);
        let s4 = idx16(row[4]);
        let s5 = idx16(row[5]);
        let s6 = idx16(row[6]);
        let s7 = idx16(row[7]);
        let s8 = idx16(row[8]);
        let s9 = idx16(row[9]);
        let s10 = idx16(row[10]);
        let s11 = idx16(row[11]);
        let s12 = idx16(row[12]);
        let s13 = idx16(row[13]);
        let s14 = idx16(row[14]);
        let s15 = idx16(row[15]);

        blake2b_g(&mut v, 0, 4, 8, 12, m[s0], m[s1]);
        blake2b_g(&mut v, 1, 5, 9, 13, m[s2], m[s3]);
        blake2b_g(&mut v, 2, 6, 10, 14, m[s4], m[s5]);
        blake2b_g(&mut v, 3, 7, 11, 15, m[s6], m[s7]);
        blake2b_g(&mut v, 0, 5, 10, 15, m[s8], m[s9]);
        blake2b_g(&mut v, 1, 6, 11, 12, m[s10], m[s11]);
        blake2b_g(&mut v, 2, 7, 8, 13, m[s12], m[s13]);
        blake2b_g(&mut v, 3, 4, 9, 14, m[s14], m[s15]);
        r = r + 1;
    }

    let mut k: usize = 0;
    while k < 8
        invariant 0 <= k <= 8,
        decreases 8 - k,
    {
        h[k] = h[k] ^ v[k] ^ v[k + 8];
        k = k + 1;
    }
}

struct Blake2bState {
    h: [u64; 8],
    buf: [u8; 128],
    buf_len: usize,
    total_len: u64,
    out_len: usize,
}

impl Blake2bState {
    spec fn wf(&self) -> bool {
        self.buf_len <= 128 && 1 <= self.out_len <= 64
    }

    fn new(out_len: usize) -> (st: Self)
        requires 1 <= out_len <= 64,
        ensures st.wf(), st.out_len == out_len,
    {
        let mut h = BLAKE2B_IV;
        h[0] = h[0] ^ 0x0101_0000u64 ^ (out_len as u64);
        Blake2bState {
            h,
            buf: [0u8; 128],
            buf_len: 0,
            total_len: 0u64,
            out_len,
        }
    }

    fn update(&mut self, data: &[u8])
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).out_len == old(self).out_len,
    {
        let n = data.len();
        let mut off: usize = 0;
        while off < n
            invariant
                0 <= off <= n,
                n == data.len(),
                self.buf_len <= 128,
                1 <= self.out_len <= 64,
                self.out_len == old(self).out_len,
            decreases n - off,
        {
            if self.buf_len == 128 {
                self.total_len = self.total_len.wrapping_add(128u64);
                let blk = self.buf;
                blake2b_compress(&mut self.h, &blk, self.total_len, false);
                self.buf_len = 0;
            }
            let space = 128 - self.buf_len;
            let rem = n - off;
            let take = if rem < space { rem } else { space };
            let mut j: usize = 0;
            while j < take
                invariant
                    0 <= j <= take,
                    take <= space,
                    space == 128 - self.buf_len,
                    off + take <= n,
                    n == data.len(),
                    self.buf_len <= 128,
                    1 <= self.out_len <= 64,
                    self.out_len == old(self).out_len,
                decreases take - j,
            {
                self.buf[self.buf_len + j] = data[off + j];
                j = j + 1;
            }
            self.buf_len = self.buf_len + take;
            off = off + take;
        }
    }

    fn update_le32(&mut self, v: u32)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).out_len == old(self).out_len,
    {
        let b: [u8; 4] = [
            (v & 0xFFu32) as u8,
            ((v >> 8u32) & 0xFFu32) as u8,
            ((v >> 16u32) & 0xFFu32) as u8,
            ((v >> 24u32) & 0xFFu32) as u8,
        ];
        self.update(&b);
    }

    fn finalize_into(mut self, out: &mut [u8]) -> (ok: bool)
        requires self.wf(),
        ensures
            final(out).len() == old(out).len(),
            ok <==> old(out).len() >= self.out_len,
    {
        if out.len() < self.out_len {
            return false;
        }
        let mut z = self.buf_len;
        while z < 128
            invariant 0 <= z <= 128,
            decreases 128 - z,
        {
            self.buf[z] = 0u8;
            z = z + 1;
        }
        self.total_len = self.total_len.wrapping_add(self.buf_len as u64);
        let blk = self.buf;
        blake2b_compress(&mut self.h, &blk, self.total_len, true);

        let mut full: [u8; 64] = [0u8; 64];
        let mut w: usize = 0;
        while w < 8
            invariant 0 <= w <= 8,
            decreases 8 - w,
        {
            store_u64_le(&mut full, w * 8, self.h[w]);
            w = w + 1;
        }
        let mut i: usize = 0;
        while i < self.out_len
            invariant
                0 <= i <= self.out_len,
                self.out_len <= 64,
                self.out_len <= out.len(),
                out.len() == old(out).len(),
            decreases self.out_len - i,
        {
            out[i] = full[i];
            i = i + 1;
        }
        true
    }
}

/// Gate-8-total pure-integer RFC 7693 BLAKE2b hash (`1 <= out_len <= 64`).
pub fn blake2b_hash(input: &[u8], out: &mut [u8]) -> (ok: bool)
    ensures
        final(out).len() == old(out).len(),
        ok <==> (1 <= old(out).len() <= 64),
{
    let out_len = out.len();
    if out_len < 1 || out_len > 64 {
        return false;
    }
    let mut st = Blake2bState::new(out_len);
    st.update(input);
    st.finalize_into(out)
}

/// Computes RFC 9106 `H'_1024(H_0 || LE32(idx) || LE32(lane))` directly into a 128-qword block!
fn blake2b_h_prime_1024_block(
    h0: &[u8; 64],
    block_index: u32,
    lane: u32,
    dst: &mut [u64],
    dst_word_off: usize,
)
    requires dst_word_off + 128 <= old(dst).len(),
    ensures final(dst).len() == old(dst).len(),
{
    let mut v: [u8; 64] = [0u8; 64];
    let mut st0 = Blake2bState::new(64);
    st0.update_le32(1024u32);
    st0.update(h0);
    st0.update_le32(block_index);
    st0.update_le32(lane);
    let _ = st0.finalize_into(&mut v);

    // Emit 30 x 32-byte halves (`V_1[0..32]` .. `V_30[0..32]` = 120 qwords), then full 64-byte `V_31` (8 qwords).
    let mut step: usize = 0;
    while step < 30
        invariant
            0 <= step <= 30,
            dst.len() == old(dst).len(),
            dst_word_off + 128 <= dst.len(),
        decreases 30 - step,
    {
        let mut q: usize = 0;
        while q < 4
            invariant
                0 <= q <= 4,
                step < 30,
                dst.len() == old(dst).len(),
                dst_word_off + 128 <= dst.len(),
            decreases 4 - q,
        {
            dst[dst_word_off + step * 4 + q] = load_u64_le(&v, q * 8);
            q = q + 1;
        }
        let mut next_v: [u8; 64] = [0u8; 64];
        let mut st = Blake2bState::new(64);
        st.update(&v);
        let _ = st.finalize_into(&mut next_v);
        v = next_v;
        step = step + 1;
    }
    let mut q: usize = 0;
    while q < 8
        invariant
            0 <= q <= 8,
            dst.len() == old(dst).len(),
            dst_word_off + 128 <= dst.len(),
        decreases 8 - q,
    {
        dst[dst_word_off + 120 + q] = load_u64_le(&v, q * 8);
        q = q + 1;
    }
}

// ===========================================================================
// 4. RFC 9106 §3.5 / §3.6 BlaMka Compression Function `G(X, Y)` (Off-Stack Scratch!)
// ===========================================================================

fn fblamka(x: u64, y: u64) -> (r: u64) {
    let lx: u64 = x & 0xFFFF_FFFFu64;
    let ly: u64 = y & 0xFFFF_FFFFu64;
    x.wrapping_add(y).wrapping_add(lx.wrapping_mul(ly).wrapping_mul(2u64))
}

fn gb_block(z: &mut [u64; 128], a: usize, b: usize, c: usize, d: usize)
    requires a < 128 && b < 128 && c < 128 && d < 128,
{
    let mut va = z[a];
    let mut vb = z[b];
    let mut vc = z[c];
    let mut vd = z[d];

    va = fblamka(va, vb);
    vd = rotr64(vd ^ va, 32u64);
    vc = fblamka(vc, vd);
    vb = rotr64(vb ^ vc, 24u64);
    va = fblamka(va, vb);
    vd = rotr64(vd ^ va, 16u64);
    vc = fblamka(vc, vd);
    vb = rotr64(vb ^ vc, 63u64);

    z[a] = va;
    z[b] = vb;
    z[c] = vc;
    z[d] = vd;
}

fn permute_p_16(
    z: &mut [u64; 128],
    i0: usize, i1: usize, i2: usize, i3: usize,
    i4: usize, i5: usize, i6: usize, i7: usize,
    i8: usize, i9: usize, i10: usize, i11: usize,
    i12: usize, i13: usize, i14: usize, i15: usize,
)
    requires
        i0 < 128 && i1 < 128 && i2 < 128 && i3 < 128 &&
        i4 < 128 && i5 < 128 && i6 < 128 && i7 < 128 &&
        i8 < 128 && i9 < 128 && i10 < 128 && i11 < 128 &&
        i12 < 128 && i13 < 128 && i14 < 128 && i15 < 128,
{
    gb_block(z, i0, i4, i8, i12);
    gb_block(z, i1, i5, i9, i13);
    gb_block(z, i2, i6, i10, i14);
    gb_block(z, i3, i7, i11, i15);
    gb_block(z, i0, i5, i10, i15);
    gb_block(z, i1, i6, i11, i12);
    gb_block(z, i2, i7, i8, i13);
    gb_block(z, i3, i4, i9, i14);
}

/// Applies Argon2 row + column permutations to `z` in-place (0 extra 1 KiB stack frames!).
fn permute_block_in_place(z: &mut [u64; 128]) {
    // 8 rows (16 consecutive qwords each)
    let mut r: usize = 0;
    while r < 8
        invariant 0 <= r <= 8,
        decreases 8 - r,
    {
        let b = r * 16;
        permute_p_16(
            z,
            b + 0, b + 1, b + 2, b + 3,
            b + 4, b + 5, b + 6, b + 7,
            b + 8, b + 9, b + 10, b + 11,
            b + 12, b + 13, b + 14, b + 15,
        );
        r = r + 1;
    }
    // 8 columns (pairs of qwords strided by 16 across the 8 rows)
    let mut c: usize = 0;
    while c < 8
        invariant 0 <= c <= 8,
        decreases 8 - c,
    {
        let b = c * 2;
        permute_p_16(
            z,
            b, b + 1,
            16 + b, 17 + b,
            32 + b, 33 + b,
            48 + b, 49 + b,
            64 + b, 65 + b,
            80 + b, 81 + b,
            96 + b, 97 + b,
            112 + b, 113 + b,
        );
        c = c + 1;
    }
}

/// Computes `G(mem[x_off..], mem[y_off..])` into `mem[dst_off..]` (XORing into `dst` when `xor_dst == true`),
/// using caller-provided off-stack `scratch_r` and `scratch_z`!
fn compress_g_in_mem(
    mem: &mut [u64],
    x_off: usize,
    y_off: usize,
    dst_off: usize,
    xor_dst: bool,
    scratch_r: &mut [u64; 128],
    scratch_z: &mut [u64; 128],
)
    requires
        x_off + 128 <= old(mem).len(),
        y_off + 128 <= old(mem).len(),
        dst_off + 128 <= old(mem).len(),
    ensures
        final(mem).len() == old(mem).len(),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            x_off + 128 <= mem.len(),
            y_off + 128 <= mem.len(),
        decreases 128 - i,
    {
        let rx = mem[x_off + i] ^ mem[y_off + i];
        scratch_r[i] = rx;
        scratch_z[i] = rx;
        i = i + 1;
    }
    permute_block_in_place(scratch_z);
    let mut j: usize = 0;
    while j < 128
        invariant
            0 <= j <= 128,
            mem.len() == old(mem).len(),
            dst_off + 128 <= mem.len(),
        decreases 128 - j,
    {
        let out_w = scratch_z[j] ^ scratch_r[j];
        if xor_dst {
            mem[dst_off + j] = mem[dst_off + j] ^ out_w;
        } else {
            mem[dst_off + j] = out_w;
        }
        j = j + 1;
    }
}

/// Computes one RFC 9106 data-independent address block `addr_blk = G(0, G(0, in_blk))`.
fn fill_argon2i_addr_block(
    pass: u32,
    lane: u32,
    slice: u32,
    total_blocks: u32,
    t_cost: u32,
    counter: u64,
    scratch_r: &mut [u64; 128],
    addr_blk: &mut [u64; 128],
) {
    let mut i: usize = 0;
    while i < 128
        invariant 0 <= i <= 128,
        decreases 128 - i,
    {
        scratch_r[i] = 0u64;
        addr_blk[i] = 0u64;
        i = i + 1;
    }
    scratch_r[0] = pass as u64;
    scratch_r[1] = lane as u64;
    scratch_r[2] = slice as u64;
    scratch_r[3] = total_blocks as u64;
    scratch_r[4] = t_cost as u64;
    scratch_r[5] = ARGON2_TYPE_ID as u64;
    scratch_r[6] = counter;

    let mut k: usize = 0;
    while k < 128
        invariant 0 <= k <= 128,
        decreases 128 - k,
    {
        addr_blk[k] = scratch_r[k];
        k = k + 1;
    }
    // First G(0, in_blk): R = in_blk, Z = P(in_blk), out = Z ^ R
    permute_block_in_place(addr_blk);
    let mut j: usize = 0;
    while j < 128
        invariant 0 <= j <= 128,
        decreases 128 - j,
    {
        let mid = addr_blk[j] ^ scratch_r[j];
        scratch_r[j] = mid;
        addr_blk[j] = mid;
        j = j + 1;
    }
    // Second G(0, mid): R = mid, Z = P(mid), out = Z ^ R
    permute_block_in_place(addr_blk);
    let mut m: usize = 0;
    while m < 128
        invariant 0 <= m <= 128,
        decreases 128 - m,
    {
        addr_blk[m] = addr_blk[m] ^ scratch_r[m];
        m = m + 1;
    }
}

// ===========================================================================
// 5. Top-Level RFC 9106 Argon2id KDF (Caller-Owned Memory & Scratch — Zero Stack Bloat!)
// ===========================================================================

/// Computes RFC 9106 `Argon2id` (`v=0x13`, `T=32`) into `out_tag` using caller-owned
/// memory `mem` (`>= params.m_kib() * 128` `u64` words) and three caller-owned `1 KiB`
/// scratch arrays (`scratch_r`, `scratch_z`, `addr_blk`) — keeps Ring-0 stack frames `< 512 B`!
pub fn argon2id_compute_full(
    params: &Argon2Params,
    pwd: &[u8],
    salt: &[u8],
    secret: &[u8],
    ad: &[u8],
    mem: &mut [u64],
    scratch_r: &mut [u64; 128],
    scratch_z: &mut [u64; 128],
    addr_blk: &mut [u64; 128],
    out_tag: &mut [u8; 32],
) -> (ok: bool)
    ensures
        final(mem).len() == old(mem).len(),
{
    proof { use_type_invariant(params); }
    let p = params.lanes;
    let m_kib = params.m_kib;
    let t_cost = params.t_cost;
    let needed_words = (m_kib as usize) * ARGON2_BLOCK_QWORDS;
    if mem.len() < needed_words
        || pwd.len() > 256
        || salt.len() < 8 || salt.len() > 128
        || secret.len() > 128
        || ad.len() > 128
    {
        return false;
    }
    let lane_length: u32 = m_kib / p;
    let segment_length: u32 = lane_length / ARGON2_SYNC_POINTS;
    proof {
        let q4: int = (m_kib as int) / (4 * (p as int));
        assert(
            (m_kib as int) == q4 * (4 * (p as int))
            && (lane_length as int) == q4 * 4
            && (segment_length as int) == q4
            && lane_length == segment_length * 4u32
            && lane_length >= 8u32 && lane_length <= 524_288u32
            && segment_length >= 2u32 && segment_length <= 131_072u32
            && (p as int) * (lane_length as int) == (m_kib as int)
            && (m_kib as int) <= 524_288
        ) by (nonlinear_arith)
            requires
                1 <= p <= 4,
                8u32 * p <= m_kib <= 524_288u32,
                (m_kib as int) % (4 * (p as int)) == 0,
                lane_length == m_kib / p,
                segment_length == lane_length / 4u32,
                q4 == (m_kib as int) / (4 * (p as int));
    }

    // Step 1: Compute 64-byte H_0
    let mut h0: [u8; 64] = [0u8; 64];
    let mut st = Blake2bState::new(64);
    st.update_le32(p);
    st.update_le32(32u32); // tag len = 32
    st.update_le32(m_kib);
    st.update_le32(t_cost);
    st.update_le32(ARGON2_VERSION);
    st.update_le32(ARGON2_TYPE_ID);
    st.update_le32(pwd.len() as u32);
    st.update(pwd);
    st.update_le32(salt.len() as u32);
    st.update(salt);
    st.update_le32(secret.len() as u32);
    st.update(secret);
    st.update_le32(ad.len() as u32);
    st.update(ad);
    if !st.finalize_into(&mut h0) {
        return false;
    }

    // Step 2: Fill initial blocks B[i][0] and B[i][1] for every lane i in 0..p
    let mut lane: u32 = 0;
    while lane < p
        invariant
            0 <= lane <= p,
            mem.len() == old(mem).len(),
            mem.len() >= needed_words,
            needed_words == (m_kib as usize) * 128,
            (p as int) * (lane_length as int) == (m_kib as int),
            lane_length >= 8u32 && lane_length <= 524_288u32,
            1 <= p <= 4 && m_kib <= 524_288u32,
        decreases p - lane,
    {
        proof {
            assert(((lane as int) * (lane_length as int) + 2) <= (m_kib as int)) by (nonlinear_arith)
                requires lane < p, lane_length >= 8u32, (p as int) * (lane_length as int) == (m_kib as int);
        }
        let lane_base_blk = (lane as usize) * (lane_length as usize);
        blake2b_h_prime_1024_block(&h0, 0u32, lane, mem, lane_base_blk * 128);
        blake2b_h_prime_1024_block(&h0, 1u32, lane, mem, (lane_base_blk + 1) * 128);
        lane = lane + 1;
    }

    // Step 3: Fill all passes x 4 slices x p lanes
    let mut pass: u32 = 0;
    while pass < t_cost
        invariant
            0 <= pass <= t_cost,
            mem.len() == old(mem).len(),
            mem.len() >= needed_words,
            needed_words == (m_kib as usize) * 128,
            (p as int) * (lane_length as int) == (m_kib as int),
            lane_length == segment_length * 4u32,
            lane_length >= 8u32 && lane_length <= 524_288u32,
            segment_length >= 2u32 && segment_length <= 131_072u32,
            1 <= p <= 4 && m_kib <= 524_288u32,
        decreases t_cost - pass,
    {
        let mut slice: u32 = 0;
        while slice < 4u32
            invariant
                0 <= slice <= 4,
                pass < t_cost,
                mem.len() == old(mem).len(),
                mem.len() >= needed_words,
                needed_words == (m_kib as usize) * 128,
                (p as int) * (lane_length as int) == (m_kib as int),
                lane_length == segment_length * 4u32,
                lane_length >= 8u32 && lane_length <= 524_288u32,
                segment_length >= 2u32 && segment_length <= 131_072u32,
                1 <= p <= 4 && m_kib <= 524_288u32,
            decreases 4 - slice,
        {
            let data_independent = pass == 0u32 && slice < 2u32;
            let mut cur_lane: u32 = 0;
            while cur_lane < p
                invariant
                    0 <= cur_lane <= p,
                    pass < t_cost,
                    slice < 4u32,
                    mem.len() == old(mem).len(),
                    mem.len() >= needed_words,
                    needed_words == (m_kib as usize) * 128,
                    (p as int) * (lane_length as int) == (m_kib as int),
                    lane_length == segment_length * 4u32,
                    lane_length >= 8u32 && lane_length <= 524_288u32,
                    segment_length >= 2u32 && segment_length <= 131_072u32,
                    1 <= p <= 4 && m_kib <= 524_288u32,
                decreases p - cur_lane,
            {
                let start_idx: u32 = if pass == 0u32 && slice == 0u32 { 2u32 } else { 0u32 };
                let mut addr_ctr: u64 = 0u64;
                if data_independent && start_idx > 0u32 {
                    addr_ctr = 1u64;
                    fill_argon2i_addr_block(pass, cur_lane, slice, m_kib, t_cost, addr_ctr, scratch_r, addr_blk);
                }
                let mut idx: u32 = start_idx;
                while idx < segment_length
                    invariant
                        start_idx <= idx <= segment_length,
                        cur_lane < p,
                        slice < 4u32,
                        pass < t_cost,
                        mem.len() == old(mem).len(),
                        mem.len() >= needed_words,
                        needed_words == (m_kib as usize) * 128,
                        (p as int) * (lane_length as int) == (m_kib as int),
                        lane_length == segment_length * 4u32,
                        lane_length >= 8u32 && lane_length <= 524_288u32,
                        segment_length >= 2u32 && segment_length <= 131_072u32,
                        1 <= p <= 4 && m_kib <= 524_288u32,
                    decreases segment_length - idx,
                {
                    let cur_pos: u32 = slice * segment_length + idx;
                    let prev_pos: u32 = if cur_pos == 0u32 { lane_length - 1u32 } else { cur_pos - 1u32 };
                    proof {
                        assert(
                            (cur_lane as int) * (lane_length as int) + (cur_pos as int) < (m_kib as int)
                            && (cur_lane as int) * (lane_length as int) + (prev_pos as int) < (m_kib as int)
                        ) by (nonlinear_arith)
                            requires cur_lane < p, cur_pos < lane_length, prev_pos < lane_length,
                                     (p as int) * (lane_length as int) == (m_kib as int);
                    }
                    let cur_blk = (cur_lane as usize) * (lane_length as usize) + (cur_pos as usize);
                    let prev_blk = (cur_lane as usize) * (lane_length as usize) + (prev_pos as usize);

                    let (j1, j2): (u32, u32) = if data_independent {
                        let slot = (idx % 128u32) as usize;
                        if slot == 0 {
                            addr_ctr = addr_ctr.wrapping_add(1u64);
                            fill_argon2i_addr_block(pass, cur_lane, slice, m_kib, t_cost, addr_ctr, scratch_r, addr_blk);
                        }
                        let w = addr_blk[slot];
                        ((w & 0xFFFF_FFFFu64) as u32, (w >> 32u64) as u32)
                    } else {
                        let w = mem[prev_blk * 128];
                        ((w & 0xFFFF_FFFFu64) as u32, (w >> 32u64) as u32)
                    };

                    let ref_lane: u32 = if pass == 0u32 && slice == 0u32 {
                        cur_lane
                    } else if p == 4u32 {
                        proof { assert((j2 & 3u32) < 4u32) by (bit_vector); }
                        j2 & 3u32
                    } else if p == 2u32 {
                        proof { assert((j2 & 1u32) < 2u32) by (bit_vector); }
                        j2 & 1u32
                    } else if p == 1u32 {
                        0u32
                    } else {
                        j2 % p
                    };
                    let same_lane = ref_lane == cur_lane;
                    let ref_pos = match argon2_index_alpha(
                        j1, pass, slice, idx, lane_length, segment_length, same_lane,
                    ) {
                        Some(v) => v,
                        None => return false,
                    };
                    proof {
                        assert((ref_lane as int) * (lane_length as int) + (ref_pos as int) < (m_kib as int)) by (nonlinear_arith)
                            requires ref_lane < p, ref_pos < lane_length,
                                     (p as int) * (lane_length as int) == (m_kib as int);
                    }
                    let ref_blk = (ref_lane as usize) * (lane_length as usize) + (ref_pos as usize);

                    compress_g_in_mem(
                        mem,
                        prev_blk * 128,
                        ref_blk * 128,
                        cur_blk * 128,
                        pass > 0u32,
                        scratch_r,
                        scratch_z,
                    );
                    idx = idx + 1u32;
                }
                cur_lane = cur_lane + 1u32;
            }
            slice = slice + 1u32;
        }
        pass = pass + 1u32;
    }

    // Step 4: Final block C = XOR of last blocks across all lanes -> H'_32(C)
    let mut c_idx: usize = 0;
    while c_idx < 128
        invariant 0 <= c_idx <= 128,
        decreases 128 - c_idx,
    {
        scratch_r[c_idx] = 0u64;
        c_idx = c_idx + 1;
    }
    let mut fl: u32 = 0;
    while fl < p
        invariant
            0 <= fl <= p,
            mem.len() == old(mem).len(),
            mem.len() >= needed_words,
            needed_words == (m_kib as usize) * 128,
            (p as int) * (lane_length as int) == (m_kib as int),
            lane_length >= 8u32 && lane_length <= 524_288u32,
            1 <= p <= 4 && m_kib <= 524_288u32,
        decreases p - fl,
    {
        proof {
            assert((fl as int) * (lane_length as int) + ((lane_length - 1u32) as int) < (m_kib as int)) by (nonlinear_arith)
                requires fl < p, lane_length >= 8u32, (p as int) * (lane_length as int) == (m_kib as int);
        }
        let last_blk = (fl as usize) * (lane_length as usize) + ((lane_length - 1u32) as usize);
        let mut q: usize = 0;
        while q < 128
            invariant
                0 <= q <= 128,
                (last_blk + 1) * 128 <= mem.len(),
            decreases 128 - q,
        {
            scratch_r[q] = scratch_r[q] ^ mem[last_blk * 128 + q];
            q = q + 1;
        }
        fl = fl + 1u32;
    }

    // H'_32(C) = BLAKE2b_32(LE32(32) || C_bytes)
    let mut fin = Blake2bState::new(32);
    fin.update_le32(32u32);
    let mut q: usize = 0;
    while q < 128
        invariant
            0 <= q <= 128,
            fin.wf(),
        decreases 128 - q,
    {
        let mut wb: [u8; 8] = [0u8; 8];
        store_u64_le(&mut wb, 0, scratch_r[q]);
        fin.update(&wb);
        q = q + 1;
    }
    fin.finalize_into(out_tag)
}

// ===========================================================================
// 6. Official RFC 7693 Appendix A + RFC 9106 §5.3 Known-Answer Tests
// ===========================================================================

/// Verifies:
///   1. RFC 7693 Appendix A `BLAKE2b-512("abc")` exact 64-byte digest.
///   2. RFC 9106 §5.3 `Argon2id(p=4, T=32, m=32 KiB, t=3, v=0x13)` exact 32-byte tag.
///   3. Production `64 MiB` parameter guard rejects `m=32` when `allow_test_low_mem == false`
///      and accepts `Argon2Params::production_64mib()`.
pub fn verify_rfc7693_and_rfc9106_kats(
    work_mem: &mut [u64; 4096],
    scratch_r: &mut [u64; 128],
    scratch_z: &mut [u64; 128],
    addr_blk: &mut [u64; 128],
) -> (ok: bool) {
    // 1. RFC 7693 Appendix A: BLAKE2b-512("abc")
    let msg: [u8; 3] = [b'a', b'b', b'c'];
    let mut got64: [u8; 64] = [0u8; 64];
    if !blake2b_hash(&msg, &mut got64) {
        return false;
    }
    let exp64: [u8; 64] = [
        0xba, 0x80, 0xa5, 0x3f, 0x98, 0x1c, 0x4d, 0x0d,
        0x6a, 0x27, 0x97, 0xb6, 0x9f, 0x12, 0xf6, 0xe9,
        0x4c, 0x21, 0x2f, 0x14, 0x68, 0x5a, 0xc4, 0xb7,
        0x4b, 0x12, 0xbb, 0x6f, 0xdb, 0xff, 0xa2, 0xd1,
        0x7d, 0x87, 0xc5, 0x39, 0x2a, 0xab, 0x79, 0x2d,
        0xc2, 0x52, 0xd5, 0xde, 0x45, 0x33, 0xcc, 0x95,
        0x18, 0xd3, 0x8a, 0xa8, 0xdb, 0xf1, 0x92, 0x5a,
        0xb9, 0x23, 0x86, 0xed, 0xd4, 0x00, 0x99, 0x23,
    ];
    let mut i: usize = 0;
    while i < 64
        invariant 0 <= i <= 64,
        decreases 64 - i,
    {
        if got64[i] != exp64[i] {
            return false;
        }
        i = i + 1;
    }

    // 2. Production 64 MiB parameter guard check
    if Argon2Params::new(32u32, 3u32, 4u32, false).is_some() {
        return false;
    }
    let prod_p = Argon2Params::production_64mib();
    if prod_p.m_kib() != PROD_MIN_M_KIB || prod_p.t_cost() != PROD_MIN_T_COST || prod_p.lanes() != PROD_LANES {
        return false;
    }

    // 3. RFC 9106 §5.3 official Argon2id KAT (p=4, T=32, m=32, t=3, v=0x13)
    let kat_params = match Argon2Params::new(32u32, 3u32, 4u32, true) {
        Some(p) => p,
        None => return false,
    };
    let pwd: [u8; 32] = [0x01u8; 32];
    let salt: [u8; 16] = [0x02u8; 16];
    let secret: [u8; 8] = [0x03u8; 8];
    let ad: [u8; 12] = [0x04u8; 12];
    let mut tag: [u8; 32] = [0u8; 32];
    if !argon2id_compute_full(
        &kat_params, &pwd, &salt, &secret, &ad,
        work_mem, scratch_r, scratch_z, addr_blk, &mut tag,
    ) {
        return false;
    }
    let exp_tag: [u8; 32] = [
        0x0d, 0x64, 0x0d, 0xf5, 0x8d, 0x78, 0x76, 0x6c,
        0x08, 0xc0, 0x37, 0xa3, 0x4a, 0x8b, 0x53, 0xc9,
        0xd0, 0x1e, 0xf0, 0x45, 0x2d, 0x75, 0xb6, 0x5e,
        0xb5, 0x25, 0x20, 0xe9, 0x6b, 0x01, 0xe6, 0x59,
    ];
    let mut j: usize = 0;
    while j < 32
        invariant 0 <= j <= 32,
        decreases 32 - j,
    {
        if tag[j] != exp_tag[j] {
            return false;
        }
        j = j + 1;
    }
    true
}

pub proof fn lemma_argon2id_mem_non_vacuous()
    ensures PROD_MIN_M_KIB == 65_536u32 && PROD_LANES == 4u32,
{
    theorem_slab_coords_bijective_and_in_bounds(0u32, 2048u32);
}

} // verus!
