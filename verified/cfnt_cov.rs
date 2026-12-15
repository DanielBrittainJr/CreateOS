//! CreateOS Native Font Format (`CFNT-COV8` Rev 2) — Verus-Verified `#![no_std]` Kernel Core.
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant across the entire file: ZERO bare `pub fn` with `requires`.
//!
//! Verified properties:
//!   1. `iec_spec` + `lut_s2l` + `lut_b0..lut_b15`: Compile-time pure-integer (`2.4 = 12/5`)
//!      IEC 61966-2-1 accuracy (`<= 0.5` ULP on all 256 `s2l` and all 4,096 `l2s` entries),
//!      non-decreasing monotonicity across all 4,096 entries + 15 seams, and 256/256 zero-error round-trip.
//!   2. `ValidatedCovHeader`: Private-field `#[verifier::type_invariant]` typestate parsed once
//!      by `<==>` complete `parse_cov` (excluding UTF-16 surrogates). Zero per-glyph re-validation.
//!   3. `blend_ch` + `fill_ramp`: Exact endpoints, range containment, coverage monotonicity,
//!      and BGRX/RGBX packing matching `F:/CreateOS/kernel/core/src/console.rs`.
//!   4. `draw_glyph_band` + `draw_row_band`: `<==>` complete, overflow-free, strict frame-preserving
//!      band painters with running row pointers (zero `imulq` per scanline) and blank-cell skip.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

pub mod iec_spec {
    use vstd::prelude::*;
    verus! {
    pub open spec fn pow5(x: int) -> int {
        let x2 = x * x;
        x2 * x2 * x
    }

    pub open spec fn pow12(x: int) -> int {
        let x2 = x * x;
        let x4 = x2 * x2;
        x4 * x4 * x4
    }

    /// Exact pure-integer rational-exponent (`2.4 = 12/5`) <= 0.5 ULP bracket for
    /// `t == round(65535 * srgb_to_lin(c / 255))` (IEC 61966-2-1) on finite domain `0 <= c <= 255`, `0 <= t <= 65535`.
    #[verifier::opaque]
    pub open spec fn s2l_within_half_ulp(c: int, t: int) -> bool {
        if !(0 <= c <= 255 && 0 <= t <= 65535) {
            false
        } else if c <= 10 {
            let diff = 2 * 329_460 * t - 2 * 6_553_500 * c;
            -329_460 <= diff && diff <= 329_460
        } else {
            let lo_t = if 2 * t > 1 { 2 * t - 1 } else { 0 };
            let p269 = pow12(269_025);
            let mid = pow5(131_070) * pow12(1000 * c + 14_025);
            pow5(lo_t) * p269 <= mid && mid <= pow5(2 * t + 1) * p269
        }
    }

    /// Exact pure-integer rational-exponent (`1/2.4 = 5/12`) <= 0.5 ULP bracket for
    /// `s == round(255 * lin_to_srgb(q / 4095))` (IEC 61966-2-1) on finite domain `0 <= q <= 4095`, `0 <= s <= 255`.
    #[verifier::opaque]
    pub open spec fn l2s_within_half_ulp(q: int, s: int) -> bool {
        if !(0 <= q <= 4095 && 0 <= s <= 255) {
            false
        } else if q <= 12 {
            let diff = 2 * 409_500 * s - 2 * 329_460 * q;
            -409_500 <= diff && diff <= 409_500
        } else {
            let lo_s = if 40 * s + 541 > 0 { 40 * s + 541 } else { 0 };
            let p4095 = pow5(4095);
            let mid = pow5(q) * pow12(10_761);
            pow12(lo_s) * p4095 <= mid && mid <= pow12(40 * s + 581) * p4095
        }
    }

    /// Monotone interval interpolation for flat runs of `l2s` on the power segment (`q >= 13`).
    pub proof fn lemma_l2s_interval(q_lo: int, q: int, q_hi: int, s: int)
        requires
            13 <= q_lo <= q <= q_hi <= 4095,
            0 <= s <= 255,
            l2s_within_half_ulp(q_lo, s),
            l2s_within_half_ulp(q_hi, s),
        ensures
            l2s_within_half_ulp(q, s),
    {
        reveal(l2s_within_half_ulp);
        assert(pow5(q_lo) <= pow5(q) && pow5(q) <= pow5(q_hi)) by (nonlinear_arith)
            requires 13 <= q_lo <= q <= q_hi <= 4095;
        let k = pow12(10_761);
        assert(k >= 0) by (nonlinear_arith) requires k == pow12(10_761);
        assert(pow5(q_lo) * k <= pow5(q) * k && pow5(q) * k <= pow5(q_hi) * k) by (nonlinear_arith)
            requires pow5(q_lo) <= pow5(q), pow5(q) <= pow5(q_hi), k >= 0;
    }

    pub proof fn lemma_l2s_rejects_neg()
        ensures !l2s_within_half_ulp(13, -1000),
    {
        reveal(l2s_within_half_ulp);
    }
    }
}

// ============================================================================
// Shared Quantifier-Free Tree-Induction Helpers (ZERO const arrays in module!)
// ============================================================================

mod lut_util {
    use vstd::prelude::*;
    use crate::iec_spec::{s2l_within_half_ulp, l2s_within_half_ulp, lemma_l2s_interval};
    verus! {
    pub open spec fn unpack_u16(w: Seq<u64>, i: int) -> u16 {
        ((w[i / 4] >> (((i % 4) * 16) as u64)) & 0xFFFFu64) as u16
    }

    pub open spec fn unpack_u8(w: Seq<u64>, i: int) -> u8 {
        ((w[i / 8] >> (((i % 8) * 8) as u64)) & 0xFFu64) as u8
    }

    pub open spec fn seq_check_mono_u16(w: Seq<u64>, lo: nat, hi: nat) -> bool
        decreases hi - lo,
    {
        if lo >= hi { true }
        else if lo + 1 == hi { unpack_u16(w, lo as int) <= unpack_u16(w, hi as int) }
        else {
            let mid: nat = (lo + hi) / 2;
            seq_check_mono_u16(w, lo, mid) && seq_check_mono_u16(w, mid, hi)
        }
    }

    pub proof fn lemma_seq_extract_mono_u16(w: Seq<u64>, lo: nat, hi: nat, i: int)
        requires seq_check_mono_u16(w, lo, hi), lo <= i < hi,
        ensures unpack_u16(w, i) <= unpack_u16(w, i + 1),
        decreases hi - lo,
    {
        if lo + 1 < hi {
            let mid: nat = (lo + hi) / 2;
            if i < mid { lemma_seq_extract_mono_u16(w, lo, mid, i); }
            else { lemma_seq_extract_mono_u16(w, mid, hi, i); }
        }
    }

    pub open spec fn seq_check_s2l_iec(w: Seq<u64>, lo: nat, hi: nat) -> bool
        decreases hi - lo,
    {
        if lo > hi { true }
        else if lo == hi { s2l_within_half_ulp(lo as int, unpack_u16(w, lo as int) as int) }
        else {
            let mid: nat = (lo + hi) / 2;
            seq_check_s2l_iec(w, lo, mid) && seq_check_s2l_iec(w, mid + 1, hi)
        }
    }

    pub proof fn lemma_seq_extract_s2l_iec(w: Seq<u64>, lo: nat, hi: nat, c: int)
        requires seq_check_s2l_iec(w, lo, hi), lo <= c <= hi,
        ensures s2l_within_half_ulp(c, unpack_u16(w, c) as int),
        decreases hi - lo,
    {
        if lo < hi {
            let mid: nat = (lo + hi) / 2;
            if c <= mid { lemma_seq_extract_s2l_iec(w, lo, mid, c); }
            else { lemma_seq_extract_s2l_iec(w, mid + 1, hi, c); }
        }
    }

    pub open spec fn seq_check_mono_u8(w: Seq<u64>, lo: nat, hi: nat) -> bool
        decreases hi - lo,
    {
        if lo >= hi { true }
        else if lo + 1 == hi { unpack_u8(w, lo as int) <= unpack_u8(w, hi as int) }
        else {
            let mid: nat = (lo + hi) / 2;
            seq_check_mono_u8(w, lo, mid) && seq_check_mono_u8(w, mid, hi)
        }
    }

    pub proof fn lemma_seq_extract_mono_u8(w: Seq<u64>, lo: nat, hi: nat, i: int)
        requires seq_check_mono_u8(w, lo, hi), lo <= i < hi,
        ensures unpack_u8(w, i) <= unpack_u8(w, i + 1),
        decreases hi - lo,
    {
        if lo + 1 < hi {
            let mid: nat = (lo + hi) / 2;
            if i < mid { lemma_seq_extract_mono_u8(w, lo, mid, i); }
            else { lemma_seq_extract_mono_u8(w, mid, hi, i); }
        }
    }

    pub proof fn lemma_seq_mono_le_u8(w: Seq<u64>, n: nat, a: int, b: int)
        requires 0 <= a <= b < n, seq_check_mono_u8(w, 0, (n - 1) as nat),
        ensures unpack_u8(w, a) <= unpack_u8(w, b),
        decreases b - a,
    {
        if a < b {
            lemma_seq_mono_le_u8(w, n, a, b - 1);
            lemma_seq_extract_mono_u8(w, 0, (n - 1) as nat, b - 1);
        }
    }

    pub open spec fn seq_check_l2s_iec(w: Seq<u64>, base: int, lo: nat, hi: nat) -> bool
        decreases hi - lo,
    {
        if lo > hi { true }
        else if lo == hi { l2s_within_half_ulp(base + lo as int, unpack_u8(w, lo as int) as int) }
        else if base + lo as int >= 13 && unpack_u8(w, lo as int) == unpack_u8(w, hi as int) {
            l2s_within_half_ulp(base + lo as int, unpack_u8(w, lo as int) as int)
            && l2s_within_half_ulp(base + hi as int, unpack_u8(w, hi as int) as int)
        } else {
            let mid: nat = (lo + hi) / 2;
            seq_check_l2s_iec(w, base, lo, mid) && seq_check_l2s_iec(w, base, mid + 1, hi)
        }
    }

    pub proof fn lemma_seq_extract_l2s_iec(w: Seq<u64>, base: int, n: nat, lo: nat, hi: nat, i: int)
        requires
            n > 0,
            0 <= base, base + (n as int) - 1 <= 4095,
            seq_check_l2s_iec(w, base, lo, hi),
            seq_check_mono_u8(w, 0, (n - 1) as nat),
            lo <= i <= hi,
            hi < n,
        ensures l2s_within_half_ulp(base + i, unpack_u8(w, i) as int),
        decreases hi - lo,
    {
        if lo < hi {
            if base + lo as int >= 13 && unpack_u8(w, lo as int) == unpack_u8(w, hi as int) {
                lemma_seq_mono_le_u8(w, n, lo as int, i);
                lemma_seq_mono_le_u8(w, n, i, hi as int);
                assert(unpack_u8(w, i) == unpack_u8(w, lo as int));
                lemma_l2s_interval(base + lo as int, base + i, base + hi as int, unpack_u8(w, i) as int);
            } else {
                let mid: nat = (lo + hi) / 2;
                if i <= mid { lemma_seq_extract_l2s_iec(w, base, n, lo, mid, i); }
                else { lemma_seq_extract_l2s_iec(w, base, n, mid + 1, hi, i); }
            }
        }
    }
    }
}

// ============================================================================
// Packed 64-Element u64 LUT Submodules (8x smaller const arrays -> ~5x faster Z3!)
// ============================================================================

mod lut_s2l {
    use vstd::prelude::*;
    use crate::iec_spec::s2l_within_half_ulp;
    use crate::lut_util::{unpack_u16, seq_check_mono_u16, lemma_seq_extract_mono_u16, seq_check_s2l_iec, lemma_seq_extract_s2l_iec};
    verus! {
    pub const W: [u64; 64] = [
        0x003c002800140000u64, 0x008b007700630050u64, 0x00db00c700b3009fu64, 0x01390120010800f1u64,
        0x01ab018c016f0154u64, 0x0232020e01eb01cau64, 0x02ce02a5027d0257u64, 0x03820353032502f9u64,
        0x044d041803e503b3u64, 0x053204f604bc0484u64, 0x062f05ed05ad056fu64, 0x074706fe06b80673u64,
        0x087a082a07dd0791u64, 0x09c80972091d08cau64, 0x0b320ad50a790a20u64, 0x0cba0c550bf20b91u64,
        0x0e5e0df20d880d20u64, 0x10210fae0f3c0eccu64, 0x12031188110e1097u64, 0x1404138113001280u64,
        0x1625159a15101489u64, 0x186617d3174116b2u64, 0x1ac81a2c199318fbu64, 0x1d4c1ca71c061b66u64,
        0x1ff11f441e9a1df2u64, 0x22b92204215020a0u64, 0x25a324e5242a2370u64, 0x28b127eb27262664u64,
        0x2be32b142a46297bu64, 0x2f3a2e612d8a2cb6u64, 0x32b431d230f23015u64, 0x3655356934803399u64,
        0x3a1a392538333742u64, 0x3e063d073c0b3b12u64, 0x42184110400a3f07u64, 0x4651453f44304323u64,
        0x4ab14995487c4765u64, 0x4f394e134cf04bcfu64, 0x53e952b9518c5061u64, 0x58c157875650551bu64,
        0x5dc25c7e5b3d59feu64, 0x62ed619e60525f09u64, 0x684066e86591643eu64, 0x6dbe6c5b6afa699cu64,
        0x736671f8708d6f24u64, 0x793977c0764a74d7u64, 0x7f377db37c327ab4u64, 0x855f83d1824680bdu64,
        0x8bb48a1b888486f0u64, 0x923590908eef8d50u64, 0x98e29732958693dcu64, 0x9fbb9e019c499a94u64,
        0xa6c2a4fca339a179u64, 0xadf6ac25aa56a88bu64, 0xb557b37bb1a1afcau64, 0xbce7baffb919b737u64,
        0xc4a5c2b1c0c0bed2u64, 0xcc91ca92c895c69cu64, 0xd4add2a1d099ce94u64, 0xdcf7dae0d8ccd6bbu64,
        0xe571e34ee12edf11u64, 0xee1bebece9c0e797u64, 0xf6f5f4baf282f04du64, 0xfffffdb8fb74f933u64,
    ];

    pub open spec fn spec_round_shift4(lin: int) -> int {
        if lin >= 65528 { 4095 } else { (lin + 8) / 16 }
    }

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u16
        recommends 0 <= i < 256,
    {
        unpack_u16(W@, i)
    }

    pub(super) fn get(i: u8) -> (v: u16)
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = (i >> 2u8) as usize;
        let sh: u64 = ((i & 3u8) << 4u8) as u64;
        proof {
            assert((i >> 2u8) == i / 4u8 && ((i & 3u8) << 4u8) == (i % 4u8) * 16u8 && (i >> 2u8) < 64u8) by (bit_vector);
        }
        ((W[idx] >> sh) & 0xFFFFu64) as u16
    }

    pub proof fn lemma_s2l_facts()
        ensures
            spec_get(0) == 0u16,
            spec_get(255) == 65535u16,
            forall|i: int| 0 <= i < 255 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|c: int| 0 <= c < 256 ==> #[trigger] s2l_within_half_ulp(c, spec_get(c) as int),
    {
        reveal(spec_get);
        assert(unpack_u16(W@, 0) == 0u16 && unpack_u16(W@, 255) == 65535u16 && seq_check_mono_u16(W@, 0, 255)) by (compute_only);
        assert(seq_check_s2l_iec(W@, 0, 255)) by {
            reveal(s2l_within_half_ulp);
            assert(seq_check_s2l_iec(W@, 0, 255)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 255 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u16(W@, 0, 255, i);
        }
        assert forall|c: int| 0 <= c < 256 implies #[trigger] s2l_within_half_ulp(c, spec_get(c) as int) by {
            lemma_seq_extract_s2l_iec(W@, 0, 255, c);
        }
    }
    }
}

mod lut_b0 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0x0605040302020100u64, 0x0c0b0a0a09080706u64, 0x1110100f0f0e0d0du64, 0x1515141413131212u64,
        0x1918181717171616u64, 0x1c1b1b1b1a1a1919u64, 0x1f1e1e1e1d1d1d1cu64, 0x2121212020201f1fu64,
        0x2423232322222222u64, 0x2626252525252424u64, 0x2828282727272626u64, 0x2a2a2a2929292928u64,
        0x2c2c2b2b2b2b2b2au64, 0x2e2e2d2d2d2d2c2cu64, 0x302f2f2f2f2e2e2eu64, 0x3131313130303030u64,
        0x3333323232323231u64, 0x3434343434333333u64, 0x3636363535353535u64, 0x3737373737373636u64,
        0x3939393838383838u64, 0x3a3a3a3a3a393939u64, 0x3c3b3b3b3b3b3b3au64, 0x3d3d3d3c3c3c3c3cu64,
        0x3e3e3e3e3e3d3d3du64, 0x403f3f3f3f3f3f3eu64, 0x4141404040404040u64, 0x4242424241414141u64,
        0x4343434343424242u64, 0x4444444444444343u64, 0x4545454545454544u64, 0x4746464646464646u64,
        0x4848474747474747u64, 0x4949484848484848u64, 0x4a4a4a4949494949u64, 0x4b4b4b4a4a4a4a4au64,
        0x4c4c4c4b4b4b4b4bu64, 0x4d4d4d4d4c4c4c4cu64, 0x4e4e4e4e4d4d4d4du64, 0x4f4f4f4e4e4e4e4eu64,
        0x5050504f4f4f4f4fu64, 0x5151515050505050u64, 0x5252515151515151u64, 0x5353525252525252u64,
        0x5453535353535353u64, 0x5454545454545454u64, 0x5555555555555555u64, 0x5656565656565655u64,
        0x5757575757575656u64, 0x5858585858575757u64, 0x5959595858585858u64, 0x5a5a595959595959u64,
        0x5a5a5a5a5a5a5a5au64, 0x5b5b5b5b5b5b5b5bu64, 0x5c5c5c5c5c5c5b5bu64, 0x5d5d5d5d5c5c5c5cu64,
        0x5e5e5d5d5d5d5d5du64, 0x5e5e5e5e5e5e5e5eu64, 0x5f5f5f5f5f5f5f5fu64, 0x6060606060605f5fu64,
        0x6161616060606060u64, 0x6261616161616161u64, 0x6262626262626262u64, 0x6363636363636262u64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 0u8,
            spec_get(511) == 99u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(0 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 0u8 && unpack_u8(W@, 511) == 99u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 0, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 0, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(0 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 0, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b1 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0x6464646363636363u64, 0x6464646464646464u64, 0x6565656565656565u64, 0x6666666666656565u64,
        0x6767666666666666u64, 0x6767676767676767u64, 0x6868686868686767u64, 0x6969696868686868u64,
        0x6969696969696969u64, 0x6a6a6a6a6a6a6a69u64, 0x6b6b6b6a6a6a6a6au64, 0x6b6b6b6b6b6b6b6bu64,
        0x6c6c6c6c6c6c6c6bu64, 0x6d6d6d6c6c6c6c6cu64, 0x6d6d6d6d6d6d6d6du64, 0x6e6e6e6e6e6e6e6du64,
        0x6f6f6f6e6e6e6e6eu64, 0x6f6f6f6f6f6f6f6fu64, 0x7070707070706f6fu64, 0x7171707070707070u64,
        0x7171717171717171u64, 0x7272727272717171u64, 0x7272727272727272u64, 0x7373737373737373u64,
        0x7474747373737373u64, 0x7474747474747474u64, 0x7575757575757474u64, 0x7575757575757575u64,
        0x7676767676767676u64, 0x7777777676767676u64, 0x7777777777777777u64, 0x7878787878777777u64,
        0x7878787878787878u64, 0x7979797979797978u64, 0x7a7a797979797979u64, 0x7a7a7a7a7a7a7a7au64,
        0x7b7b7b7a7a7a7a7au64, 0x7b7b7b7b7b7b7b7bu64, 0x7c7c7c7c7c7b7b7bu64, 0x7c7c7c7c7c7c7c7cu64,
        0x7d7d7d7d7d7d7d7cu64, 0x7d7d7d7d7d7d7d7du64, 0x7e7e7e7e7e7e7e7eu64, 0x7f7f7e7e7e7e7e7eu64,
        0x7f7f7f7f7f7f7f7fu64, 0x8080807f7f7f7f7fu64, 0x8080808080808080u64, 0x8181818180808080u64,
        0x8181818181818181u64, 0x8282828282818181u64, 0x8282828282828282u64, 0x8383838383838282u64,
        0x8383838383838383u64, 0x8484848484848383u64, 0x8484848484848484u64, 0x8585858585858584u64,
        0x8585858585858585u64, 0x8686868686868685u64, 0x8686868686868686u64, 0x8787878787878786u64,
        0x8787878787878787u64, 0x8888888888888887u64, 0x8888888888888888u64, 0x8989898989898988u64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 99u8,
            spec_get(511) == 137u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(512 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 99u8 && unpack_u8(W@, 511) == 137u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 512, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 512, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(512 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 512, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b2 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0x8989898989898989u64, 0x8a8a8a8a8a8a8a89u64, 0x8a8a8a8a8a8a8a8au64, 0x8b8b8b8b8b8b8b8au64,
        0x8b8b8b8b8b8b8b8bu64, 0x8c8c8c8c8c8c8b8bu64, 0x8c8c8c8c8c8c8c8cu64, 0x8d8d8d8d8d8c8c8cu64,
        0x8d8d8d8d8d8d8d8du64, 0x8e8e8e8e8d8d8d8du64, 0x8e8e8e8e8e8e8e8eu64, 0x8f8f8f8e8e8e8e8eu64,
        0x8f8f8f8f8f8f8f8fu64, 0x90908f8f8f8f8f8fu64, 0x9090909090909090u64, 0x9190909090909090u64,
        0x9191919191919191u64, 0x9191919191919191u64, 0x9292929292929291u64, 0x9292929292929292u64,
        0x9393939393939292u64, 0x9393939393939393u64, 0x9494949493939393u64, 0x9494949494949494u64,
        0x9595949494949494u64, 0x9595959595959595u64, 0x9595959595959595u64, 0x9696969696969696u64,
        0x9696969696969696u64, 0x9797979797969696u64, 0x9797979797979797u64, 0x9898989797979797u64,
        0x9898989898989898u64, 0x9898989898989898u64, 0x9999999999999999u64, 0x9999999999999999u64,
        0x9a9a9a9a9a9a9999u64, 0x9a9a9a9a9a9a9a9au64, 0x9b9b9b9a9a9a9a9au64, 0x9b9b9b9b9b9b9b9bu64,
        0x9b9b9b9b9b9b9b9bu64, 0x9c9c9c9c9c9c9c9cu64, 0x9c9c9c9c9c9c9c9cu64, 0x9d9d9d9d9c9c9c9cu64,
        0x9d9d9d9d9d9d9d9du64, 0x9e9d9d9d9d9d9d9du64, 0x9e9e9e9e9e9e9e9eu64, 0x9e9e9e9e9e9e9e9eu64,
        0x9f9f9f9f9f9f9e9eu64, 0x9f9f9f9f9f9f9f9fu64, 0xa0a09f9f9f9f9f9fu64, 0xa0a0a0a0a0a0a0a0u64,
        0xa0a0a0a0a0a0a0a0u64, 0xa1a1a1a1a1a1a0a0u64, 0xa1a1a1a1a1a1a1a1u64, 0xa2a2a1a1a1a1a1a1u64,
        0xa2a2a2a2a2a2a2a2u64, 0xa2a2a2a2a2a2a2a2u64, 0xa3a3a3a3a3a3a2a2u64, 0xa3a3a3a3a3a3a3a3u64,
        0xa4a4a3a3a3a3a3a3u64, 0xa4a4a4a4a4a4a4a4u64, 0xa4a4a4a4a4a4a4a4u64, 0xa5a5a5a5a5a4a4a4u64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 137u8,
            spec_get(511) == 165u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(1024 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 137u8 && unpack_u8(W@, 511) == 165u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 1024, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 1024, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(1024 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 1024, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b3 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0xa5a5a5a5a5a5a5a5u64, 0xa5a5a5a5a5a5a5a5u64, 0xa6a6a6a6a6a6a6a6u64, 0xa6a6a6a6a6a6a6a6u64,
        0xa7a7a7a7a6a6a6a6u64, 0xa7a7a7a7a7a7a7a7u64, 0xa7a7a7a7a7a7a7a7u64, 0xa8a8a8a8a8a8a8a7u64,
        0xa8a8a8a8a8a8a8a8u64, 0xa9a8a8a8a8a8a8a8u64, 0xa9a9a9a9a9a9a9a9u64, 0xa9a9a9a9a9a9a9a9u64,
        0xaaaaaaaaa9a9a9a9u64, 0xaaaaaaaaaaaaaaaau64, 0xaaaaaaaaaaaaaaaau64, 0xabababababababaau64,
        0xababababababababu64, 0xacabababababababu64, 0xacacacacacacacacu64, 0xacacacacacacacacu64,
        0xadadadacacacacacu64, 0xadadadadadadadadu64, 0xadadadadadadadadu64, 0xaeaeaeaeaeadadadu64,
        0xaeaeaeaeaeaeaeaeu64, 0xaeaeaeaeaeaeaeaeu64, 0xafafafafafafafaeu64, 0xafafafafafafafafu64,
        0xb0afafafafafafafu64, 0xb0b0b0b0b0b0b0b0u64, 0xb0b0b0b0b0b0b0b0u64, 0xb1b1b0b0b0b0b0b0u64,
        0xb1b1b1b1b1b1b1b1u64, 0xb1b1b1b1b1b1b1b1u64, 0xb2b2b2b2b1b1b1b1u64, 0xb2b2b2b2b2b2b2b2u64,
        0xb2b2b2b2b2b2b2b2u64, 0xb3b3b3b3b3b2b2b2u64, 0xb3b3b3b3b3b3b3b3u64, 0xb3b3b3b3b3b3b3b3u64,
        0xb4b4b4b4b4b4b3b3u64, 0xb4b4b4b4b4b4b4b4u64, 0xb4b4b4b4b4b4b4b4u64, 0xb5b5b5b5b5b5b5b4u64,
        0xb5b5b5b5b5b5b5b5u64, 0xb5b5b5b5b5b5b5b5u64, 0xb6b6b6b6b6b6b6b6u64, 0xb6b6b6b6b6b6b6b6u64,
        0xb6b6b6b6b6b6b6b6u64, 0xb7b7b7b7b7b7b7b7u64, 0xb7b7b7b7b7b7b7b7u64, 0xb8b7b7b7b7b7b7b7u64,
        0xb8b8b8b8b8b8b8b8u64, 0xb8b8b8b8b8b8b8b8u64, 0xb9b8b8b8b8b8b8b8u64, 0xb9b9b9b9b9b9b9b9u64,
        0xb9b9b9b9b9b9b9b9u64, 0xbab9b9b9b9b9b9b9u64, 0xbabababababababau64, 0xbabababababababau64,
        0xbbbababababababau64, 0xbbbbbbbbbbbbbbbbu64, 0xbbbbbbbbbbbbbbbbu64, 0xbbbbbbbbbbbbbbbbu64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 165u8,
            spec_get(511) == 187u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(1536 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 165u8 && unpack_u8(W@, 511) == 187u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 1536, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 1536, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(1536 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 1536, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b4 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0xbcbcbcbcbcbcbcbcu64, 0xbcbcbcbcbcbcbcbcu64, 0xbcbcbcbcbcbcbcbcu64, 0xbdbdbdbdbdbdbdbdu64,
        0xbdbdbdbdbdbdbdbdu64, 0xbdbdbdbdbdbdbdbdu64, 0xbebebebebebebebdu64, 0xbebebebebebebebeu64,
        0xbebebebebebebebeu64, 0xbfbfbfbfbfbfbebeu64, 0xbfbfbfbfbfbfbfbfu64, 0xbfbfbfbfbfbfbfbfu64,
        0xc0c0c0c0c0c0bfbfu64, 0xc0c0c0c0c0c0c0c0u64, 0xc0c0c0c0c0c0c0c0u64, 0xc1c1c1c1c0c0c0c0u64,
        0xc1c1c1c1c1c1c1c1u64, 0xc1c1c1c1c1c1c1c1u64, 0xc2c2c2c1c1c1c1c1u64, 0xc2c2c2c2c2c2c2c2u64,
        0xc2c2c2c2c2c2c2c2u64, 0xc3c3c2c2c2c2c2c2u64, 0xc3c3c3c3c3c3c3c3u64, 0xc3c3c3c3c3c3c3c3u64,
        0xc3c3c3c3c3c3c3c3u64, 0xc4c4c4c4c4c4c4c4u64, 0xc4c4c4c4c4c4c4c4u64, 0xc4c4c4c4c4c4c4c4u64,
        0xc5c5c5c5c5c5c4c4u64, 0xc5c5c5c5c5c5c5c5u64, 0xc5c5c5c5c5c5c5c5u64, 0xc6c6c6c6c5c5c5c5u64,
        0xc6c6c6c6c6c6c6c6u64, 0xc6c6c6c6c6c6c6c6u64, 0xc7c7c6c6c6c6c6c6u64, 0xc7c7c7c7c7c7c7c7u64,
        0xc7c7c7c7c7c7c7c7u64, 0xc7c7c7c7c7c7c7c7u64, 0xc8c8c8c8c8c8c8c8u64, 0xc8c8c8c8c8c8c8c8u64,
        0xc8c8c8c8c8c8c8c8u64, 0xc9c9c9c9c9c8c8c8u64, 0xc9c9c9c9c9c9c9c9u64, 0xc9c9c9c9c9c9c9c9u64,
        0xcacac9c9c9c9c9c9u64, 0xcacacacacacacacau64, 0xcacacacacacacacau64, 0xcacacacacacacacau64,
        0xcbcbcbcbcbcbcbcau64, 0xcbcbcbcbcbcbcbcbu64, 0xcbcbcbcbcbcbcbcbu64, 0xcccccccccbcbcbcbu64,
        0xccccccccccccccccu64, 0xccccccccccccccccu64, 0xcdccccccccccccccu64, 0xcdcdcdcdcdcdcdcdu64,
        0xcdcdcdcdcdcdcdcdu64, 0xcdcdcdcdcdcdcdcdu64, 0xcececececececdcdu64, 0xcecececececececeu64,
        0xcecececececececeu64, 0xcfcfcecececececeu64, 0xcfcfcfcfcfcfcfcfu64, 0xcfcfcfcfcfcfcfcfu64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 188u8,
            spec_get(511) == 207u8,
            spec_get(8) == 188u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(2048 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 188u8 && unpack_u8(W@, 511) == 207u8 && unpack_u8(W@, 8) == 188u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 2048, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 2048, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(2048 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 2048, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b5 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0xcfcfcfcfcfcfcfcfu64, 0xd0d0d0d0d0d0cfcfu64, 0xd0d0d0d0d0d0d0d0u64, 0xd0d0d0d0d0d0d0d0u64,
        0xd1d1d1d0d0d0d0d0u64, 0xd1d1d1d1d1d1d1d1u64, 0xd1d1d1d1d1d1d1d1u64, 0xd1d1d1d1d1d1d1d1u64,
        0xd2d2d2d2d2d2d1d1u64, 0xd2d2d2d2d2d2d2d2u64, 0xd2d2d2d2d2d2d2d2u64, 0xd3d3d2d2d2d2d2d2u64,
        0xd3d3d3d3d3d3d3d3u64, 0xd3d3d3d3d3d3d3d3u64, 0xd3d3d3d3d3d3d3d3u64, 0xd4d4d4d4d4d4d3d3u64,
        0xd4d4d4d4d4d4d4d4u64, 0xd4d4d4d4d4d4d4d4u64, 0xd5d4d4d4d4d4d4d4u64, 0xd5d5d5d5d5d5d5d5u64,
        0xd5d5d5d5d5d5d5d5u64, 0xd5d5d5d5d5d5d5d5u64, 0xd6d6d6d6d5d5d5d5u64, 0xd6d6d6d6d6d6d6d6u64,
        0xd6d6d6d6d6d6d6d6u64, 0xd6d6d6d6d6d6d6d6u64, 0xd7d7d7d7d7d7d7d6u64, 0xd7d7d7d7d7d7d7d7u64,
        0xd7d7d7d7d7d7d7d7u64, 0xd8d8d7d7d7d7d7d7u64, 0xd8d8d8d8d8d8d8d8u64, 0xd8d8d8d8d8d8d8d8u64,
        0xd8d8d8d8d8d8d8d8u64, 0xd9d9d9d9d9d8d8d8u64, 0xd9d9d9d9d9d9d9d9u64, 0xd9d9d9d9d9d9d9d9u64,
        0xd9d9d9d9d9d9d9d9u64, 0xdadadadadadadad9u64, 0xdadadadadadadadau64, 0xdadadadadadadadau64,
        0xdbdbdadadadadadau64, 0xdbdbdbdbdbdbdbdbu64, 0xdbdbdbdbdbdbdbdbu64, 0xdbdbdbdbdbdbdbdbu64,
        0xdcdcdcdcdbdbdbdbu64, 0xdcdcdcdcdcdcdcdcu64, 0xdcdcdcdcdcdcdcdcu64, 0xdcdcdcdcdcdcdcdcu64,
        0xdddddddddddddcdcu64, 0xddddddddddddddddu64, 0xddddddddddddddddu64, 0xddddddddddddddddu64,
        0xdedededededededdu64, 0xdedededededededeu64, 0xdedededededededeu64, 0xdfdededededededeu64,
        0xdfdfdfdfdfdfdfdfu64, 0xdfdfdfdfdfdfdfdfu64, 0xdfdfdfdfdfdfdfdfu64, 0xe0e0dfdfdfdfdfdfu64,
        0xe0e0e0e0e0e0e0e0u64, 0xe0e0e0e0e0e0e0e0u64, 0xe0e0e0e0e0e0e0e0u64, 0xe1e1e1e1e0e0e0e0u64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 207u8,
            spec_get(511) == 225u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(2560 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 207u8 && unpack_u8(W@, 511) == 225u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 2560, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 2560, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(2560 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 2560, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b6 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0xe1e1e1e1e1e1e1e1u64, 0xe1e1e1e1e1e1e1e1u64, 0xe1e1e1e1e1e1e1e1u64, 0xe2e2e2e2e2e1e1e1u64,
        0xe2e2e2e2e2e2e2e2u64, 0xe2e2e2e2e2e2e2e2u64, 0xe2e2e2e2e2e2e2e2u64, 0xe3e3e3e3e3e3e2e2u64,
        0xe3e3e3e3e3e3e3e3u64, 0xe3e3e3e3e3e3e3e3u64, 0xe3e3e3e3e3e3e3e3u64, 0xe4e4e4e4e4e4e3e3u64,
        0xe4e4e4e4e4e4e4e4u64, 0xe4e4e4e4e4e4e4e4u64, 0xe4e4e4e4e4e4e4e4u64, 0xe5e5e5e5e5e5e5e4u64,
        0xe5e5e5e5e5e5e5e5u64, 0xe5e5e5e5e5e5e5e5u64, 0xe5e5e5e5e5e5e5e5u64, 0xe6e6e6e6e6e6e6e5u64,
        0xe6e6e6e6e6e6e6e6u64, 0xe6e6e6e6e6e6e6e6u64, 0xe6e6e6e6e6e6e6e6u64, 0xe7e7e7e7e7e7e7e6u64,
        0xe7e7e7e7e7e7e7e7u64, 0xe7e7e7e7e7e7e7e7u64, 0xe7e7e7e7e7e7e7e7u64, 0xe8e8e8e8e8e8e8e7u64,
        0xe8e8e8e8e8e8e8e8u64, 0xe8e8e8e8e8e8e8e8u64, 0xe8e8e8e8e8e8e8e8u64, 0xe9e9e9e9e9e9e9e8u64,
        0xe9e9e9e9e9e9e9e9u64, 0xe9e9e9e9e9e9e9e9u64, 0xe9e9e9e9e9e9e9e9u64, 0xeaeaeaeaeaeae9e9u64,
        0xeaeaeaeaeaeaeaeau64, 0xeaeaeaeaeaeaeaeau64, 0xeaeaeaeaeaeaeaeau64, 0xebebebebebebeaeau64,
        0xebebebebebebebebu64, 0xebebebebebebebebu64, 0xebebebebebebebebu64, 0xecececececebebebu64,
        0xececececececececu64, 0xececececececececu64, 0xececececececececu64, 0xededededececececu64,
        0xededededededededu64, 0xededededededededu64, 0xededededededededu64, 0xeeeeeeedededededu64,
        0xeeeeeeeeeeeeeeeeu64, 0xeeeeeeeeeeeeeeeeu64, 0xeeeeeeeeeeeeeeeeu64, 0xefefeeeeeeeeeeeeu64,
        0xefefefefefefefefu64, 0xefefefefefefefefu64, 0xefefefefefefefefu64, 0xefefefefefefefefu64,
        0xf0f0f0f0f0f0f0f0u64, 0xf0f0f0f0f0f0f0f0u64, 0xf0f0f0f0f0f0f0f0u64, 0xf0f0f0f0f0f0f0f0u64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 225u8,
            spec_get(511) == 240u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(3072 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 225u8 && unpack_u8(W@, 511) == 240u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 3072, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 3072, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(3072 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 3072, 512, 0, 511, i);
        }
    }
    }
}

mod lut_b7 {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_util::{unpack_u8, seq_check_mono_u8, lemma_seq_extract_mono_u8, seq_check_l2s_iec, lemma_seq_extract_l2s_iec};
    verus! {
    pub const W: [u64; 64] = [
        0xf1f1f1f1f1f1f0f0u64, 0xf1f1f1f1f1f1f1f1u64, 0xf1f1f1f1f1f1f1f1u64, 0xf1f1f1f1f1f1f1f1u64,
        0xf2f2f2f2f1f1f1f1u64, 0xf2f2f2f2f2f2f2f2u64, 0xf2f2f2f2f2f2f2f2u64, 0xf2f2f2f2f2f2f2f2u64,
        0xf3f3f2f2f2f2f2f2u64, 0xf3f3f3f3f3f3f3f3u64, 0xf3f3f3f3f3f3f3f3u64, 0xf3f3f3f3f3f3f3f3u64,
        0xf3f3f3f3f3f3f3f3u64, 0xf4f4f4f4f4f4f4f4u64, 0xf4f4f4f4f4f4f4f4u64, 0xf4f4f4f4f4f4f4f4u64,
        0xf4f4f4f4f4f4f4f4u64, 0xf5f5f5f5f5f5f4f4u64, 0xf5f5f5f5f5f5f5f5u64, 0xf5f5f5f5f5f5f5f5u64,
        0xf5f5f5f5f5f5f5f5u64, 0xf6f6f6f5f5f5f5f5u64, 0xf6f6f6f6f6f6f6f6u64, 0xf6f6f6f6f6f6f6f6u64,
        0xf6f6f6f6f6f6f6f6u64, 0xf6f6f6f6f6f6f6f6u64, 0xf7f7f7f7f7f7f7f7u64, 0xf7f7f7f7f7f7f7f7u64,
        0xf7f7f7f7f7f7f7f7u64, 0xf7f7f7f7f7f7f7f7u64, 0xf8f8f8f8f8f7f7f7u64, 0xf8f8f8f8f8f8f8f8u64,
        0xf8f8f8f8f8f8f8f8u64, 0xf8f8f8f8f8f8f8f8u64, 0xf9f9f8f8f8f8f8f8u64, 0xf9f9f9f9f9f9f9f9u64,
        0xf9f9f9f9f9f9f9f9u64, 0xf9f9f9f9f9f9f9f9u64, 0xf9f9f9f9f9f9f9f9u64, 0xfafafafafafafaf9u64,
        0xfafafafafafafafau64, 0xfafafafafafafafau64, 0xfafafafafafafafau64, 0xfbfbfbfafafafafau64,
        0xfbfbfbfbfbfbfbfbu64, 0xfbfbfbfbfbfbfbfbu64, 0xfbfbfbfbfbfbfbfbu64, 0xfbfbfbfbfbfbfbfbu64,
        0xfcfcfcfcfcfcfcfbu64, 0xfcfcfcfcfcfcfcfcu64, 0xfcfcfcfcfcfcfcfcu64, 0xfcfcfcfcfcfcfcfcu64,
        0xfdfdfdfcfcfcfcfcu64, 0xfdfdfdfdfdfdfdfdu64, 0xfdfdfdfdfdfdfdfdu64, 0xfdfdfdfdfdfdfdfdu64,
        0xfdfdfdfdfdfdfdfdu64, 0xfefefefefefefefdu64, 0xfefefefefefefefeu64, 0xfefefefefefefefeu64,
        0xfefefefefefefefeu64, 0xfffffffefefefefeu64, 0xffffffffffffffffu64, 0xffffffffffffffffu64,
    ];

    #[verifier::opaque]
    pub open spec fn spec_get(i: int) -> u8
        recommends 0 <= i < 512,
    {
        unpack_u8(W@, i)
    }

    pub(super) fn get(i: usize) -> (v: u8)
        requires i < 512,
        ensures v == spec_get(i as int),
    {
        proof { reveal(spec_get); }
        let idx: usize = i >> 3;
        let sh: u64 = ((i & 7) << 3) as u64;
        proof {
            assert((i >> 3usize) == i / 8usize && ((i & 7usize) << 3usize) == (i % 8usize) * 8usize && (i >> 3usize) < 64usize) by (bit_vector)
                requires i < 512usize;
        }
        ((W[idx] >> sh) & 0xFFu64) as u8
    }

    pub proof fn lemma_block_facts()
        ensures
            spec_get(0) == 240u8,
            spec_get(511) == 255u8,
            forall|i: int| 0 <= i < 511 ==> #[trigger] spec_get(i) <= spec_get(i + 1),
            forall|i: int| 0 <= i < 512 ==> l2s_within_half_ulp(3584 + i, #[trigger] spec_get(i) as int),
    {
        reveal(spec_get);
        assert(unpack_u8(W@, 0) == 240u8 && unpack_u8(W@, 511) == 255u8 && seq_check_mono_u8(W@, 0, 511)) by (compute_only);
        assert(seq_check_l2s_iec(W@, 3584, 0, 511)) by {
            reveal(l2s_within_half_ulp);
            assert(seq_check_l2s_iec(W@, 3584, 0, 511)) by (compute_only);
        }
        assert forall|i: int| 0 <= i < 511 implies #[trigger] spec_get(i) <= spec_get(i + 1) by {
            lemma_seq_extract_mono_u8(W@, 0, 511, i);
        }
        assert forall|i: int| 0 <= i < 512 implies l2s_within_half_ulp(3584 + i, #[trigger] spec_get(i) as int) by {
            lemma_seq_extract_l2s_iec(W@, 3584, 512, 0, 511, i);
        }
    }
    }
}

mod lut_rt {
    use vstd::prelude::*;
    use crate::iec_spec::l2s_within_half_ulp;
    use crate::lut_s2l;
    use crate::{lut_b0, lut_b1, lut_b2, lut_b3, lut_b4, lut_b5, lut_b6, lut_b7};

    verus! {
    #[verifier::opaque]
    pub open spec fn spec_l2s(q: int) -> u8
        recommends 0 <= q < 4096,
    {
        if q < 512 { lut_b0::spec_get(q) }
        else if q < 1024 { lut_b1::spec_get(q - 512) }
        else if q < 1536 { lut_b2::spec_get(q - 1024) }
        else if q < 2048 { lut_b3::spec_get(q - 1536) }
        else if q < 2560 { lut_b4::spec_get(q - 2048) }
        else if q < 3072 { lut_b5::spec_get(q - 2560) }
        else if q < 3584 { lut_b6::spec_get(q - 3072) }
        else { lut_b7::spec_get(q - 3584) }
    }

    pub(super) fn l2s_get(q: usize) -> (v: u8)
        requires q < 4096,
        ensures v == spec_l2s(q as int),
    {
        proof { reveal(spec_l2s); }
        let blk = q >> 9;
        let off = q & 511;
        proof {
            assert(blk == q / 512 && off == q % 512 && q == blk * 512 + off && blk < 8 && off < 512) by (bit_vector)
                requires q < 4096usize, blk == (q >> 9usize), off == (q & 511usize);
        }
        match blk {
            0 => lut_b0::get(off),
            1 => lut_b1::get(off),
            2 => lut_b2::get(off),
            3 => lut_b3::get(off),
            4 => lut_b4::get(off),
            5 => lut_b5::get(off),
            6 => lut_b6::get(off),
            _ => lut_b7::get(off),
        }
    }

    pub proof fn lemma_l2s_step(q: int)
        requires 0 <= q < 4095,
        ensures spec_l2s(q) <= spec_l2s(q + 1),
    {
        reveal(spec_l2s);
        if q < 511 { lut_b0::lemma_block_facts(); }
        else if q == 511 { lut_b0::lemma_block_facts(); lut_b1::lemma_block_facts(); }
        else if q < 1023 { lut_b1::lemma_block_facts(); }
        else if q == 1023 { lut_b1::lemma_block_facts(); lut_b2::lemma_block_facts(); }
        else if q < 1535 { lut_b2::lemma_block_facts(); }
        else if q == 1535 { lut_b2::lemma_block_facts(); lut_b3::lemma_block_facts(); }
        else if q < 2047 { lut_b3::lemma_block_facts(); }
        else if q == 2047 { lut_b3::lemma_block_facts(); lut_b4::lemma_block_facts(); }
        else if q < 2559 { lut_b4::lemma_block_facts(); }
        else if q == 2559 { lut_b4::lemma_block_facts(); lut_b5::lemma_block_facts(); }
        else if q < 3071 { lut_b5::lemma_block_facts(); }
        else if q == 3071 { lut_b5::lemma_block_facts(); lut_b6::lemma_block_facts(); }
        else if q < 3583 { lut_b6::lemma_block_facts(); }
        else if q == 3583 { lut_b6::lemma_block_facts(); lut_b7::lemma_block_facts(); }
        else { lut_b7::lemma_block_facts(); }
    }

    pub proof fn lemma_l2s_iec61966(q: int)
        requires 0 <= q < 4096,
        ensures l2s_within_half_ulp(q, spec_l2s(q) as int),
    {
        reveal(spec_l2s);
        if q < 512 { lut_b0::lemma_block_facts(); }
        else if q < 1024 { lut_b1::lemma_block_facts(); }
        else if q < 1536 { lut_b2::lemma_block_facts(); }
        else if q < 2048 { lut_b3::lemma_block_facts(); }
        else if q < 2560 { lut_b4::lemma_block_facts(); }
        else if q < 3072 { lut_b5::lemma_block_facts(); }
        else if q < 3584 { lut_b6::lemma_block_facts(); }
        else { lut_b7::lemma_block_facts(); }
    }

    pub proof fn lemma_l2s_mid_witness()
        ensures spec_l2s(2056) == 188u8,
    {
        reveal(spec_l2s);
        lut_b4::lemma_block_facts();
    }

    pub open spec fn check_rt(lo: nat, hi: nat) -> bool
        decreases hi - lo,
    {
        if lo > hi { true }
        else if lo == hi { spec_l2s(lut_s2l::spec_round_shift4(lut_s2l::spec_get(lo as int) as int)) == lo as u8 }
        else {
            let mid: nat = (lo + hi) / 2;
            check_rt(lo, mid) && check_rt(mid + 1, hi)
        }
    }

    proof fn extract_rt(lo: nat, hi: nat, c: int)
        requires check_rt(lo, hi), lo <= c <= hi,
        ensures spec_l2s(lut_s2l::spec_round_shift4(lut_s2l::spec_get(c) as int)) == c as u8,
        decreases hi - lo,
    {
        if lo < hi {
            let mid: nat = (lo + hi) / 2;
            if c <= mid { extract_rt(lo, mid, c); } else { extract_rt(mid + 1, hi, c); }
        }
    }

    pub proof fn lemma_roundtrip(c: u8)
        ensures spec_l2s(lut_s2l::spec_round_shift4(lut_s2l::spec_get(c as int) as int)) == c,
    {
        crate::lut_rt_compute::lemma_check_rt();
        extract_rt(0, 255, c as int);
    }
    }
}

mod lut_rt_compute {
    use vstd::prelude::*;
    use crate::lut_s2l;
    use crate::lut_rt::{spec_l2s, check_rt};
    use crate::{lut_b0, lut_b1, lut_b2, lut_b3, lut_b4, lut_b5, lut_b6, lut_b7};
    verus! {
    pub proof fn lemma_check_rt()
        ensures check_rt(0, 255),
    {
        reveal(spec_l2s);
        reveal(lut_s2l::spec_get);
        reveal(lut_b0::spec_get); reveal(lut_b1::spec_get); reveal(lut_b2::spec_get); reveal(lut_b3::spec_get);
        reveal(lut_b4::spec_get); reveal(lut_b5::spec_get); reveal(lut_b6::spec_get); reveal(lut_b7::spec_get);
        assert(check_rt(0, 255)) by (compute_only);
    }
    }
}

// ============================================================================
// Core Verified CFNT-COV8 Typestate Parser, Linear-Light Ramp & Band Painters
// ============================================================================

verus! {

pub const MAGIC_0: u32 = 0x4145_5243;      // "CREA"
pub const MAGIC_1: u32 = 0x534f_4554;      // "TEOS"
pub const MAGIC_2_V1: u32 = 0x0001_4e46;   // "FN" + version 1
pub const KIND_COV8: u16 = 1;

pub const FLAG_LINEAR_LIGHT_COV: u16 = 0x0001;
pub const FLAG_MONOSPACE_FIXED: u16 = 0x0002;

pub const MAX_GLYPHS: u16 = 512;
pub const MAX_CELL_W: u8 = 32;   // matches term_fb::FbSync 0 < dx <= 32
pub const MAX_CELL_H: u8 = 40;   // matches ConsoleMemory.band [u32; 3840 * 40]
pub const MAX_EM_PX: u8 = 64;
pub const MAX_COV_PAYLOAD_BYTES: u32 = 655_360;   // 512 * 32 * 40

pub open spec fn spec_u16(b: Seq<u8>, i: int) -> u16 {
    (b[i] as u16) | ((b[i + 1] as u16) << 8)
}

pub open spec fn spec_u32(b: Seq<u8>, i: int) -> u32 {
    (b[i] as u32)
        | ((b[i + 1] as u32) << 8)
        | ((b[i + 2] as u32) << 16)
        | ((b[i + 3] as u32) << 24)
}

fn le16(b: &[u8; 64], i: usize) -> (n: u16)
    requires i <= 62,
    ensures n == spec_u16(b@, i as int),
{
    (b[i] as u16) | ((b[i + 1] as u16) << 8)
}

fn le32(b: &[u8; 64], i: usize) -> (n: u32)
    requires i <= 60,
    ensures n == spec_u32(b@, i as int),
{
    (b[i] as u32)
        | ((b[i + 1] as u32) << 8)
        | ((b[i + 2] as u32) << 16)
        | ((b[i + 3] as u32) << 24)
}

pub open spec fn digest_at(b: Seq<u8>, d: [u32; 8]) -> bool {
    forall|i: int| 0 <= i < 8 ==> #[trigger] d@[i] == spec_u32(b, 32 + 4 * i)
}

pub open spec fn digest_nonzero_spec(d: [u32; 8]) -> bool {
    exists|i: int| 0 <= i < 8 && d@[i] != 0u32
}

pub open spec fn wire_digest_nonzero(b: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < 8 && #[trigger] spec_u32(b, 32 + 4 * i) != 0u32
}

fn digest_nonzero(d: &[u32; 8]) -> (ok: bool)
    ensures ok == digest_nonzero_spec(*d),
{
    let mut i: usize = 0;
    while i < 8
        invariant
            i <= 8,
            forall|j: int| 0 <= j < i ==> d@[j] == 0u32,
        decreases 8 - i,
    {
        if d[i] != 0 { return true; }
        i += 1;
    }
    false
}

fn hash_field(b: &[u8; 64]) -> (d: [u32; 8])
    ensures
        digest_at(b@, d),
        digest_nonzero_spec(d) == wire_digest_nonzero(b@),
{
    let mut w = [0u32; 8];
    let mut i: usize = 0;
    while i < 8
        invariant
            i <= 8,
            forall|j: int| 0 <= j < i ==> w@[j] == spec_u32(b@, 32 + 4 * j),
        decreases 8 - i,
    {
        w[i] = le32(b, 32 + 4 * i);
        i += 1;
    }
    proof {
        if digest_nonzero_spec(w) {
            let k = choose|k: int| 0 <= k < 8 && w@[k] != 0u32;
            assert(spec_u32(b@, 32 + 4 * k) != 0u32);
        }
        if wire_digest_nonzero(b@) {
            let k = choose|k: int| 0 <= k < 8 && #[trigger] spec_u32(b@, 32 + 4 * k) != 0u32;
            assert(w@[k] != 0u32);
        }
    }
    w
}

/// Exact Unicode scalar-value range check (excludes UTF-16 surrogates 0xD800..=0xDFFF).
pub open spec fn valid_scalar_range(first_cp: u32, gc: u16) -> bool {
    let end_cp = (first_cp as int) + (gc as int);
    &&& 1 <= gc <= MAX_GLYPHS
    &&& first_cp <= 0x10_FFFFu32
    &&& end_cp <= 0x11_0000
    &&& (end_cp <= 0xD800 || first_cp >= 0xE000u32)
}

/// Exact `<==>` wire validity predicate for a 64-byte `CFNT-COV8` header.
pub open spec fn spec_valid_cov_wire(b: Seq<u8>) -> bool {
    let kind = spec_u16(b, 12);
    let flags = spec_u16(b, 14);
    let first_cp = spec_u32(b, 16);
    let gc = spec_u16(b, 20);
    let cw = b[22];
    let ch = b[23];
    let base_y = b[24];
    let em_px = b[25];
    let wt = b[26];
    let pbytes = spec_u32(b, 28);
    &&& b.len() == 64
    &&& spec_u32(b, 0) == MAGIC_0
    &&& spec_u32(b, 4) == MAGIC_1
    &&& spec_u32(b, 8) == MAGIC_2_V1
    &&& b[27] == 0u8
    &&& kind == KIND_COV8
    &&& (flags & FLAG_LINEAR_LIGHT_COV) == FLAG_LINEAR_LIGHT_COV
    &&& (flags & !0x0003u16) == 0u16
    &&& valid_scalar_range(first_cp, gc)
    &&& 1 <= cw <= MAX_CELL_W
    &&& 1 <= ch <= MAX_CELL_H
    &&& 1 <= base_y <= ch
    &&& 1 <= em_px <= MAX_EM_PX
    &&& 1 <= wt <= 9
    &&& pbytes as int == (gc as int) * ((cw as int) * (ch as int))
    &&& wire_digest_nonzero(b)
}

proof fn lemma_cov_stride_bound(cw: int, ch: int, gc: int) by (nonlinear_arith)
    requires 1 <= cw <= 32, 1 <= ch <= 40, 1 <= gc <= 512,
    ensures
        1 <= cw * ch <= 1280,
        1 <= gc * (cw * ch) <= 655_360,
        gc * (cw * ch) == (gc * cw) * ch,
{}

/// Opaque private-field typestate header (parsed once, zero per-glyph re-validation!).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ValidatedCovHeader {
    flags: u16,
    first_cp: u32,
    glyph_count: u16,
    cell_w: u8,
    cell_h: u8,
    baseline_y: u8,
    em_px: u8,
    weight_class: u8,
    stride: u16,
    payload_bytes: u32,
    payload_sha256: [u32; 8],
}

impl ValidatedCovHeader {
    pub closed spec fn flags_spec(self) -> u16 { self.flags }
    pub closed spec fn first_cp_spec(self) -> u32 { self.first_cp }
    pub closed spec fn glyph_count_spec(self) -> u16 { self.glyph_count }
    pub closed spec fn cell_w_spec(self) -> int { self.cell_w as int }
    pub closed spec fn cell_h_spec(self) -> int { self.cell_h as int }
    pub closed spec fn baseline_y_spec(self) -> u8 { self.baseline_y }
    pub closed spec fn em_px_spec(self) -> u8 { self.em_px }
    pub closed spec fn weight_class_spec(self) -> u8 { self.weight_class }
    pub closed spec fn stride_spec(self) -> int { self.cell_w_spec() * self.cell_h_spec() }
    pub closed spec fn payload_bytes_spec(self) -> int { self.payload_bytes as int }
    pub closed spec fn payload_sha256_spec(self) -> [u32; 8] { self.payload_sha256 }

    pub open spec fn valid_cov(self) -> bool {
        &&& (self.flags_spec() & FLAG_LINEAR_LIGHT_COV) == FLAG_LINEAR_LIGHT_COV
        &&& (self.flags_spec() & !0x0003u16) == 0u16
        &&& valid_scalar_range(self.first_cp_spec(), self.glyph_count_spec())
        &&& 1 <= self.cell_w_spec() <= MAX_CELL_W
        &&& 1 <= self.cell_h_spec() <= MAX_CELL_H
        &&& 1 <= self.baseline_y_spec() <= self.cell_h_spec()
        &&& 1 <= self.em_px_spec() <= MAX_EM_PX
        &&& 1 <= self.weight_class_spec() <= 9
        &&& self.stride_spec() == self.cell_w_spec() * self.cell_h_spec()
        &&& self.payload_bytes_spec() == (self.glyph_count_spec() as int) * self.stride_spec()
        &&& 1 <= self.payload_bytes_spec() <= MAX_COV_PAYLOAD_BYTES
        &&& digest_nonzero_spec(self.payload_sha256_spec())
    }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.valid_cov() && self.stride as int == self.stride_spec()
    }

    pub open spec fn wire_matches(self, b: Seq<u8>) -> bool {
        &&& spec_valid_cov_wire(b)
        &&& self.flags_spec() == spec_u16(b, 14)
        &&& self.first_cp_spec() == spec_u32(b, 16)
        &&& self.glyph_count_spec() == spec_u16(b, 20)
        &&& self.cell_w_spec() == b[22] as int
        &&& self.cell_h_spec() == b[23] as int
        &&& self.baseline_y_spec() == b[24]
        &&& self.em_px_spec() == b[25]
        &&& self.weight_class_spec() == b[26]
        &&& self.payload_bytes_spec() == spec_u32(b, 28) as int
        &&& digest_at(b, self.payload_sha256_spec())
    }

    /// Gate 8 total, `<==>` complete parser for 64-byte `CFNT-COV8` headers.
    pub fn parse_cov(b: &[u8; 64]) -> (r: Option<Self>)
        ensures
            r.is_some() == spec_valid_cov_wire(b@),
            r matches Some(h) ==> h.wire_matches(b@) && h.valid_cov(),
    {
        if le32(b, 0) != MAGIC_0 || le32(b, 4) != MAGIC_1 || le32(b, 8) != MAGIC_2_V1 || b[27] != 0 {
            return None;
        }
        let kind = le16(b, 12);
        let flags = le16(b, 14);
        let first_cp = le32(b, 16);
        let glyph_count = le16(b, 20);
        let cell_w = b[22];
        let cell_h = b[23];
        let baseline_y = b[24];
        let em_px = b[25];
        let weight_class = b[26];
        let payload_bytes = le32(b, 28);
        let payload_sha256 = hash_field(b);

        if kind != KIND_COV8
            || (flags & FLAG_LINEAR_LIGHT_COV) != FLAG_LINEAR_LIGHT_COV
            || (flags & !0x0003u16) != 0
            || glyph_count == 0 || glyph_count > MAX_GLYPHS
            || first_cp > 0x10_FFFFu32
            || first_cp + glyph_count as u32 > 0x11_0000u32
            || (first_cp + glyph_count as u32 > 0xD800u32 && first_cp < 0xE000u32)
            || cell_w == 0 || cell_w > MAX_CELL_W
            || cell_h == 0 || cell_h > MAX_CELL_H
            || baseline_y == 0 || baseline_y > cell_h
            || em_px == 0 || em_px > MAX_EM_PX
            || weight_class == 0 || weight_class > 9
            || !digest_nonzero(&payload_sha256)
        {
            return None;
        }
        proof {
            lemma_cov_stride_bound(cell_w as int, cell_h as int, glyph_count as int);
        }
        let stride_u16: u16 = (cell_w as u16) * (cell_h as u16);
        let expected: u32 = (glyph_count as u32) * (stride_u16 as u32);
        if payload_bytes != expected {
            return None;
        }
        Some(Self {
            flags, first_cp, glyph_count, cell_w, cell_h, baseline_y, em_px, weight_class,
            stride: stride_u16, payload_bytes, payload_sha256,
        })
    }

    pub fn cell_w(&self) -> (v: u8) ensures v as int == self.cell_w_spec() { self.cell_w }
    pub fn cell_h(&self) -> (v: u8) ensures v as int == self.cell_h_spec() { self.cell_h }
    pub fn baseline_y(&self) -> (v: u8) ensures v == self.baseline_y_spec() { self.baseline_y }
    pub fn em_px(&self) -> (v: u8) ensures v == self.em_px_spec() { self.em_px }
    pub fn weight_class(&self) -> (v: u8) ensures v == self.weight_class_spec() { self.weight_class }
    pub fn first_cp(&self) -> (v: u32) ensures v == self.first_cp_spec() { self.first_cp }
    pub fn glyph_count(&self) -> (v: u16) ensures v == self.glyph_count_spec() { self.glyph_count }
    pub fn payload_bytes(&self) -> (v: u32) ensures v as int == self.payload_bytes_spec() { self.payload_bytes }
    pub fn payload_sha256(&self) -> (v: [u32; 8]) ensures v == self.payload_sha256_spec() { self.payload_sha256 }

    /// Zero-validation O(1) slice range lookup (uses type invariant, 0 digest checks!).
    pub fn glyph_slice_range(&self, cp: u32) -> (r: Option<(usize, usize)>)
        ensures
            r.is_some() == (self.first_cp_spec() <= cp
                && (cp as int) < (self.first_cp_spec() as int) + (self.glyph_count_spec() as int)),
            r matches Some(p) ==> {
                let idx = (cp - self.first_cp_spec()) as int;
                &&& p.0 == idx * self.stride_spec()
                &&& p.1 == p.0 + self.stride_spec()
                &&& p.1 <= self.payload_bytes_spec() <= MAX_COV_PAYLOAD_BYTES
            },
    {
        proof { use_type_invariant(self); }
        let end_cp: u32 = self.first_cp + self.glyph_count as u32;
        if cp < self.first_cp || cp >= end_cp {
            return None;
        }
        let idx: usize = (cp - self.first_cp) as usize;
        proof {
            lemma_cov_stride_bound(self.cell_w as int, self.cell_h as int, self.glyph_count as int);
            lemma_slice_in_bounds(idx as int, self.glyph_count as int, self.stride_spec());
        }
        let stride: usize = self.stride as usize;
        let start: usize = idx * stride;
        Some((start, start + stride))
    }

    /// Zero-validation infallible O(1) glyph start with deterministic fallback (`cp` -> `'?'` -> `first_cp`).
    pub fn glyph_start_or_fallback(&self, cp: u32) -> (start: usize)
        ensures
            start == spec_glyph_start(*self, cp),
            start + self.stride_spec() <= self.payload_bytes_spec() <= MAX_COV_PAYLOAD_BYTES,
    {
        proof { use_type_invariant(self); }
        let end_cp: u32 = self.first_cp + self.glyph_count as u32;
        let idx: usize = if cp >= self.first_cp && cp < end_cp {
            (cp - self.first_cp) as usize
        } else if 63u32 >= self.first_cp && 63u32 < end_cp {
            (63u32 - self.first_cp) as usize
        } else {
            0usize
        };
        proof {
            lemma_cov_stride_bound(self.cell_w as int, self.cell_h as int, self.glyph_count as int);
            lemma_slice_in_bounds(idx as int, self.glyph_count as int, self.stride_spec());
        }
        idx * (self.stride as usize)
    }
}

proof fn lemma_slice_in_bounds(idx: int, gc: int, stride: int) by (nonlinear_arith)
    requires 0 <= idx < gc, 1 <= gc <= 512, 1 <= stride <= 1280,
    ensures
        0 <= idx * stride,
        (idx + 1) * stride == idx * stride + stride,
        idx * stride + stride <= gc * stride <= 655_360,
{}

pub open spec fn spec_glyph_start(h: ValidatedCovHeader, cp: u32) -> int {
    if h.first_cp_spec() <= cp && (cp as int) < (h.first_cp_spec() as int) + (h.glyph_count_spec() as int) {
        ((cp - h.first_cp_spec()) as int) * h.stride_spec()
    } else if h.first_cp_spec() <= 63u32 && 63 < (h.first_cp_spec() as int) + (h.glyph_count_spec() as int) {
        ((63u32 - h.first_cp_spec()) as int) * h.stride_spec()
    } else {
        0
    }
}

// ============================================================================
// Pure-Integer Linear-Light Blending + IEC 61966-2-1 12/5 Proof Theorems
// ============================================================================

pub open spec fn spec_lerp_lin(b: int, f: int, a: int) -> int {
    (b * (255 - a) + f * a + 127) / 255
}

pub open spec fn spec_blend_ch(bg: u8, fg: u8, cov: u8) -> u8 {
    let lin = spec_lerp_lin(lut_s2l::spec_get(bg as int) as int, lut_s2l::spec_get(fg as int) as int, cov as int);
    lut_rt::spec_l2s(lut_s2l::spec_round_shift4(lin))
}

/// Theorem (Closes B6): Every entry of `SRGB_TO_LIN_U16` matches true IEC 61966-2-1 (`2.4 = 12/5`) to <= 0.5 ULP.
pub proof fn lemma_s2l_iec61966(c: u8)
    ensures iec_spec::s2l_within_half_ulp(c as int, lut_s2l::spec_get(c as int) as int),
{
    lut_s2l::lemma_s2l_facts();
}

/// Theorem (Closes B6): Every entry of `LIN_TO_SRGB_U8` matches true IEC 61966-2-1 (`1/2.4 = 5/12`) to <= 0.5 ULP.
pub proof fn lemma_l2s_iec61966(q: int)
    requires 0 <= q < 4096,
    ensures iec_spec::l2s_within_half_ulp(q, lut_rt::spec_l2s(q) as int),
{
    lut_rt::lemma_l2s_iec61966(q);
}

pub proof fn lemma_s2l_monotone(a: int, b: int)
    requires 0 <= a <= b < 256,
    ensures lut_s2l::spec_get(a) <= lut_s2l::spec_get(b),
    decreases b - a,
{
    if a < b {
        lut_s2l::lemma_s2l_facts();
        lemma_s2l_monotone(a, b - 1);
    }
}

pub proof fn lemma_l2s_monotone(q1: int, q2: int)
    requires 0 <= q1 <= q2 < 4096,
    ensures lut_rt::spec_l2s(q1) <= lut_rt::spec_l2s(q2),
    decreases q2 - q1,
{
    if q1 < q2 {
        lut_rt::lemma_l2s_step(q2 - 1);
        lemma_l2s_monotone(q1, q2 - 1);
    }
}

proof fn lemma_lerp_bounds_and_order(b: int, f: int, a1: int, a2: int) by (nonlinear_arith)
    requires 0 <= b <= 65535, 0 <= f <= 65535, 0 <= a1 <= a2 <= 255,
    ensures
        0 <= b * (255 - a1) + f * a1 + 127 <= 16_711_552,
        0 <= spec_lerp_lin(b, f, a1) <= 65535,
        0 <= spec_lerp_lin(b, f, a2) <= 65535,
        spec_lerp_lin(b, f, 0) == b,
        spec_lerp_lin(b, f, 255) == f,
        spec_lerp_lin(b, b, a1) == b,
        b <= f ==> b <= spec_lerp_lin(b, f, a1) <= spec_lerp_lin(b, f, a2) <= f,
        f <= b ==> f <= spec_lerp_lin(b, f, a2) <= spec_lerp_lin(b, f, a1) <= b,
{}

proof fn lemma_round_shift4_mono(x: int, y: int)
    requires 0 <= x <= y <= 65535,
    ensures 0 <= lut_s2l::spec_round_shift4(x) <= lut_s2l::spec_round_shift4(y) <= 4095,
{}

pub proof fn lemma_blend_properties(bg: u8, fg: u8, cov: u8)
    ensures
        cov == 0 ==> spec_blend_ch(bg, fg, cov) == bg,
        cov == 255 ==> spec_blend_ch(bg, fg, cov) == fg,
        bg == fg ==> spec_blend_ch(bg, fg, cov) == bg,
        bg <= fg ==> bg <= spec_blend_ch(bg, fg, cov) <= fg,
        fg <= bg ==> fg <= spec_blend_ch(bg, fg, cov) <= bg,
{
    let b = lut_s2l::spec_get(bg as int) as int;
    let f = lut_s2l::spec_get(fg as int) as int;
    let lin = spec_lerp_lin(b, f, cov as int);
    lemma_lerp_bounds_and_order(b, f, cov as int, cov as int);
    lut_rt::lemma_roundtrip(bg);
    lut_rt::lemma_roundtrip(fg);
    if bg <= fg {
        lemma_s2l_monotone(bg as int, fg as int);
        lemma_round_shift4_mono(b, lin);
        lemma_round_shift4_mono(lin, f);
        lemma_l2s_monotone(lut_s2l::spec_round_shift4(b), lut_s2l::spec_round_shift4(lin));
        lemma_l2s_monotone(lut_s2l::spec_round_shift4(lin), lut_s2l::spec_round_shift4(f));
    } else {
        lemma_s2l_monotone(fg as int, bg as int);
        lemma_round_shift4_mono(f, lin);
        lemma_round_shift4_mono(lin, b);
        lemma_l2s_monotone(lut_s2l::spec_round_shift4(f), lut_s2l::spec_round_shift4(lin));
        lemma_l2s_monotone(lut_s2l::spec_round_shift4(lin), lut_s2l::spec_round_shift4(b));
    }
}

pub proof fn lemma_blend_monotone(bg: u8, fg: u8, c1: u8, c2: u8)
    requires c1 <= c2,
    ensures
        bg <= fg ==> spec_blend_ch(bg, fg, c1) <= spec_blend_ch(bg, fg, c2),
        fg <= bg ==> spec_blend_ch(bg, fg, c1) >= spec_blend_ch(bg, fg, c2),
{
    let b = lut_s2l::spec_get(bg as int) as int;
    let f = lut_s2l::spec_get(fg as int) as int;
    let l1 = spec_lerp_lin(b, f, c1 as int);
    let l2 = spec_lerp_lin(b, f, c2 as int);
    lemma_lerp_bounds_and_order(b, f, c1 as int, c2 as int);
    if bg <= fg {
        lemma_s2l_monotone(bg as int, fg as int);
        lemma_round_shift4_mono(l1, l2);
        lemma_l2s_monotone(lut_s2l::spec_round_shift4(l1), lut_s2l::spec_round_shift4(l2));
    } else {
        lemma_s2l_monotone(fg as int, bg as int);
        lemma_round_shift4_mono(l2, l1);
        lemma_l2s_monotone(lut_s2l::spec_round_shift4(l2), lut_s2l::spec_round_shift4(l1));
    }
}

pub fn blend_ch(bg: u8, fg: u8, cov: u8) -> (out: u8)
    ensures
        out == spec_blend_ch(bg, fg, cov),
        cov == 0 ==> out == bg,
        cov == 255 ==> out == fg,
        bg == fg ==> out == bg,
        bg <= fg ==> bg <= out <= fg,
        fg <= bg ==> fg <= out <= bg,
{
    let b: u32 = lut_s2l::get(bg) as u32;
    let f: u32 = lut_s2l::get(fg) as u32;
    let a: u32 = cov as u32;
    proof {
        lemma_lerp_bounds_and_order(b as int, f as int, a as int, a as int);
    }
    let num: u32 = b * (255u32 - a) + f * a + 127u32;
    let lin: u32 = num / 255u32;
    let sum: u32 = lin + 8u32;
    let q_u32: u32 = if lin >= 65528u32 { 4095u32 } else { sum >> 4u32 };
    proof {
        assert(lin < 65528u32 ==> (sum >> 4u32) == sum / 16u32) by (bit_vector)
            requires lin <= 65535u32, sum == add(lin, 8u32);
        assert(q_u32 as int == lut_s2l::spec_round_shift4(lin as int));
        lemma_blend_properties(bg, fg, cov);
    }
    lut_rt::l2s_get(q_u32 as usize)
}

// ============================================================================
// Pixel Packing & 256-Entry Pre-Baked Palette Ramp
// ============================================================================

pub open spec fn ch_r(rgb: u32) -> u8 { ((rgb >> 16u32) & 0xFFu32) as u8 }
pub open spec fn ch_g(rgb: u32) -> u8 { ((rgb >> 8u32) & 0xFFu32) as u8 }
pub open spec fn ch_b(rgb: u32) -> u8 { (rgb & 0xFFu32) as u8 }

fn extract_r(rgb: u32) -> (v: u8) ensures v == ch_r(rgb) {
    let m: u32 = (rgb >> 16u32) & 0xFFu32;
    proof { assert(m <= 255u32) by (bit_vector) requires m == ((rgb >> 16u32) & 0xFFu32); }
    m as u8
}
fn extract_g(rgb: u32) -> (v: u8) ensures v == ch_g(rgb) {
    let m: u32 = (rgb >> 8u32) & 0xFFu32;
    proof { assert(m <= 255u32) by (bit_vector) requires m == ((rgb >> 8u32) & 0xFFu32); }
    m as u8
}
fn extract_b(rgb: u32) -> (v: u8) ensures v == ch_b(rgb) {
    let m: u32 = rgb & 0xFFu32;
    proof { assert(m <= 255u32) by (bit_vector) requires m == (rgb & 0xFFu32); }
    m as u8
}

pub open spec fn spec_pack_rgb(r: u8, g: u8, b: u8, fmt: u32) -> u32 {
    if fmt == 1u32 {
        ((r as u32) << 16) | ((g as u32) << 8) | (b as u32)
    } else {
        ((b as u32) << 16) | ((g as u32) << 8) | (r as u32)
    }
}

pub open spec fn spec_ramp_pixel(bg_rgb: u32, fg_rgb: u32, fmt: u32, cov: u8) -> u32 {
    spec_pack_rgb(
        spec_blend_ch(ch_r(bg_rgb), ch_r(fg_rgb), cov),
        spec_blend_ch(ch_g(bg_rgb), ch_g(fg_rgb), cov),
        spec_blend_ch(ch_b(bg_rgb), ch_b(fg_rgb), cov),
        fmt,
    )
}

pub fn pack_rgb(r: u8, g: u8, b: u8, fmt: u32) -> (px: u32)
    ensures px == spec_pack_rgb(r, g, b, fmt),
{
    if fmt == 1u32 {
        ((r as u32) << 16) | ((g as u32) << 8) | (b as u32)
    } else {
        ((b as u32) << 16) | ((g as u32) << 8) | (r as u32)
    }
}

pub fn fill_ramp(bg_rgb: u32, fg_rgb: u32, fmt: u32, ramp: &mut [u32; 256])
    ensures
        forall|c: int| 0 <= c < 256 ==> #[trigger] final(ramp)@[c] == spec_ramp_pixel(bg_rgb, fg_rgb, fmt, c as u8),
        final(ramp)@[0] == spec_pack_rgb(ch_r(bg_rgb), ch_g(bg_rgb), ch_b(bg_rgb), fmt),
        final(ramp)@[255] == spec_pack_rgb(ch_r(fg_rgb), ch_g(fg_rgb), ch_b(fg_rgb), fmt),
{
    let br = extract_r(bg_rgb);
    let bg_ = extract_g(bg_rgb);
    let bb = extract_b(bg_rgb);
    let fr = extract_r(fg_rgb);
    let fg_ = extract_g(fg_rgb);
    let fb = extract_b(fg_rgb);

    let mut c: usize = 0;
    while c < 256
        invariant
            c <= 256,
            br == ch_r(bg_rgb), bg_ == ch_g(bg_rgb), bb == ch_b(bg_rgb),
            fr == ch_r(fg_rgb), fg_ == ch_g(fg_rgb), fb == ch_b(fg_rgb),
            forall|j: int| 0 <= j < c ==> #[trigger] ramp@[j] == spec_ramp_pixel(bg_rgb, fg_rgb, fmt, j as u8),
        decreases 256 - c,
    {
        let r = blend_ch(br, fr, c as u8);
        let g = blend_ch(bg_, fg_, c as u8);
        let b = blend_ch(bb, fb, c as u8);
        ramp[c] = pack_rgb(r, g, b, fmt);
        c += 1;
    }
    proof {
        lemma_blend_properties(br, fr, 0);
        lemma_blend_properties(bg_, fg_, 0);
        lemma_blend_properties(bb, fb, 0);
        lemma_blend_properties(br, fr, 255);
        lemma_blend_properties(bg_, fg_, 255);
        lemma_blend_properties(bb, fb, 255);
    }
}

// ============================================================================
// Fast Running-Pointer Band Painters (`draw_glyph_band` + `draw_row_band`)
// ============================================================================

proof fn lemma_rect_mul(
    gy: int, gx: int, cw: int, ch: int, band_w: int, dst_x: int, dst_y: int, band_len: int
) by (nonlinear_arith)
    requires
        0 <= gy < ch, 0 <= gx < cw,
        1 <= cw <= 32, 1 <= ch <= 40,
        1 <= band_w <= 8192,
        0 <= dst_x, dst_x + cw <= band_w,
        0 <= dst_y <= 4096,
        (dst_y + ch) * band_w <= band_len,
    ensures
        0 <= gy * cw <= gy * cw + gx < (gy + 1) * cw <= cw * ch <= 1280,
        (gy + 1) * cw == gy * cw + cw,
        0 <= (dst_y + gy) * band_w <= (dst_y + gy) * band_w + (dst_x + gx) < (dst_y + gy) * band_w + dst_x + cw <= band_len,
        (dst_y + gy + 1) * band_w == (dst_y + gy) * band_w + band_w,
        0 <= dst_x + gx < band_w,
{}

proof fn lemma_band_rect_bounds(
    gy: int, gx: int, cw: int, ch: int, band_w: int, dst_x: int, dst_y: int, band_len: int
)
    requires
        0 <= gy < ch, 0 <= gx < cw,
        1 <= cw <= 32, 1 <= ch <= 40,
        1 <= band_w <= 8192,
        0 <= dst_x, dst_x + cw <= band_w,
        0 <= dst_y <= 4096,
        (dst_y + ch) * band_w <= band_len,
    ensures
        0 <= gy * cw <= gy * cw + gx < (gy + 1) * cw <= cw * ch <= 1280,
        (gy + 1) * cw == gy * cw + cw,
        0 <= (dst_y + gy) * band_w <= (dst_y + gy) * band_w + (dst_x + gx) < (dst_y + gy) * band_w + dst_x + cw <= band_len,
        (dst_y + gy + 1) * band_w == (dst_y + gy) * band_w + band_w,
        ((dst_y + gy) * band_w + (dst_x + gx)) / band_w == dst_y + gy,
        ((dst_y + gy) * band_w + (dst_x + gx)) % band_w == dst_x + gx,
{
    lemma_rect_mul(gy, gx, cw, ch, band_w, dst_x, dst_y, band_len);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        (dst_y + gy) * band_w + (dst_x + gx),
        band_w,
        dst_y + gy,
        dst_x + gx,
    );
}

pub open spec fn in_glyph_box(k: int, band_w: int, dst_x: int, dst_y: int, cw: int, ch: int) -> bool {
    let py = k / band_w;
    let px = k % band_w;
    dst_y <= py < dst_y + ch && dst_x <= px < dst_x + cw
}

pub open spec fn draw_glyph_valid(
    h: ValidatedCovHeader, payload_len: int, band_len: int, band_w: int, dst_x: int, dst_y: int
) -> bool {
    &&& payload_len == h.payload_bytes_spec()
    &&& 1 <= band_w <= 8192
    &&& 0 <= dst_x && dst_x + h.cell_w_spec() <= band_w
    &&& 0 <= dst_y <= 4096
    &&& (dst_y + h.cell_h_spec()) * band_w <= band_len
}

/// Internal verified inner-loop helper: running row offsets (`0` `imulq`/scanline) +
/// explicit runtime per-scanline bounds guards (`src_end <= payload.len()`, `dst_end <= band.len()`)
/// so LLVM hoists slice bounds checks out of the `gx` inner loop!
#[inline(always)]
fn blit_glyph_unchecked_pre(
    g_start: usize,
    cw: usize,
    ch: usize,
    payload: &[u8],
    ramp: &[u32; 256],
    band: &mut [u32],
    band_w: usize,
    dst_x: usize,
    dst_y: usize,
)
    requires
        1 <= cw <= 32,
        1 <= ch <= 40,
        g_start + cw * ch <= payload.len(),
        1 <= band_w <= 8192,
        dst_x + cw <= band_w,
        dst_y <= 4096,
        (dst_y + ch) * band_w <= old(band).len(),
    ensures
        final(band).len() == old(band).len(),
        forall|gy: int, gx: int|
            0 <= gy < ch && 0 <= gx < cw ==>
                #[trigger] final(band)@[(dst_y + gy) * (band_w as int) + (dst_x + gx)]
                    == ramp@[payload@[g_start + gy * (cw as int) + gx] as int],
        forall|k: int|
            0 <= k < final(band).len() && !in_glyph_box(k, band_w as int, dst_x as int, dst_y as int, cw as int, ch as int) ==>
                #[trigger] final(band)@[k] == old(band)@[k],
{
    proof {
        lemma_band_rect_bounds(0, 0, cw as int, ch as int, band_w as int, dst_x as int, dst_y as int, band.len() as int);
    }
    let mut row_src: usize = g_start;
    let mut row_dst: usize = dst_y * band_w + dst_x;
    let mut gy: usize = 0;
    while gy < ch
        invariant
            1 <= cw <= 32, 1 <= ch <= 40,
            g_start + cw * ch <= payload.len(),
            1 <= band_w <= 8192,
            dst_x + cw <= band_w,
            dst_y <= 4096,
            (dst_y + ch) * band_w <= band.len(),
            band.len() == old(band).len(),
            gy <= ch,
            row_src == g_start + gy * cw,
            gy < ch ==> row_dst == (dst_y + gy) * band_w + dst_x,
            forall|ry: int, rx: int|
                0 <= ry < gy && 0 <= rx < cw ==>
                    #[trigger] band@[(dst_y + ry) * (band_w as int) + (dst_x + rx)]
                        == ramp@[payload@[g_start + ry * (cw as int) + rx] as int],
            forall|k: int|
                0 <= k < band.len() && !in_glyph_box(k, band_w as int, dst_x as int, dst_y as int, cw as int, ch as int) ==>
                    #[trigger] band@[k] == old(band)@[k],
        decreases ch - gy,
    {
        proof {
            lemma_band_rect_bounds(gy as int, 0, cw as int, ch as int, band_w as int, dst_x as int, dst_y as int, band.len() as int);
        }
        // Runtime scanline bounds guard (proved always true by Verus, lets LLVM hoist checks out of `gx` loop!)
        let src_end = row_src + cw;
        let dst_end = row_dst + cw;
        if src_end <= payload.len() && dst_end <= band.len() {
            let mut gx: usize = 0;
            while gx < cw
                invariant
                    1 <= cw <= 32, 1 <= ch <= 40,
                    g_start + cw * ch <= payload.len(),
                    1 <= band_w <= 8192,
                    dst_x + cw <= band_w,
                    dst_y <= 4096,
                    (dst_y + ch) * band_w <= band.len(),
                    band.len() == old(band).len(),
                    gy < ch, gx <= cw,
                    row_src == g_start + gy * cw,
                    row_dst == (dst_y + gy) * band_w + dst_x,
                    src_end == row_src + cw, src_end <= payload.len(),
                    dst_end == row_dst + cw, dst_end <= band.len(),
                    forall|ry: int, rx: int|
                        0 <= ry < gy && 0 <= rx < cw ==>
                            #[trigger] band@[(dst_y + ry) * (band_w as int) + (dst_x + rx)]
                                == ramp@[payload@[g_start + ry * (cw as int) + rx] as int],
                    forall|rx: int|
                        0 <= rx < gx ==>
                            #[trigger] band@[(dst_y + gy) * (band_w as int) + (dst_x + rx)]
                                == ramp@[payload@[g_start + gy * (cw as int) + rx] as int],
                    forall|k: int|
                        0 <= k < band.len() && !in_glyph_box(k, band_w as int, dst_x as int, dst_y as int, cw as int, ch as int) ==>
                            #[trigger] band@[k] == old(band)@[k],
                decreases cw - gx,
            {
                proof {
                    lemma_band_rect_bounds(gy as int, gx as int, cw as int, ch as int, band_w as int, dst_x as int, dst_y as int, band.len() as int);
                }
                let cov: u8 = payload[row_src + gx];
                band[row_dst + gx] = ramp[cov as usize];
                proof {
                    let w_pos = (dst_y + gy) * (band_w as int) + (dst_x + gx);
                    assert forall|ry: int, rx: int| 0 <= ry < gy && 0 <= rx < cw implies
                        #[trigger] band@[(dst_y + ry) * (band_w as int) + (dst_x + rx)]
                            == ramp@[payload@[g_start + ry * (cw as int) + rx] as int] by {
                        lemma_band_rect_bounds(ry, rx, cw as int, ch as int, band_w as int, dst_x as int, dst_y as int, band.len() as int);
                        assert(((dst_y + ry) * (band_w as int) + (dst_x + rx)) != w_pos);
                    }
                    assert forall|rx: int| 0 <= rx < gx implies
                        #[trigger] band@[(dst_y + gy) * (band_w as int) + (dst_x + rx)]
                            == ramp@[payload@[g_start + gy * (cw as int) + rx] as int] by {
                        lemma_band_rect_bounds(gy as int, rx, cw as int, ch as int, band_w as int, dst_x as int, dst_y as int, band.len() as int);
                        assert(((dst_y + gy) * (band_w as int) + (dst_x + rx)) != w_pos);
                    }
                }
                gx += 1;
            }
        }
        gy += 1;
        row_src = src_end;
        if gy < ch {
            proof {
                lemma_band_rect_bounds(gy as int, 0, cw as int, ch as int, band_w as int, dst_x as int, dst_y as int, band.len() as int);
            }
            row_dst = row_dst + band_w;
        }
    }
}

/// Gate 8 total, `<==>` complete, frame-preserving single-glyph band painter (zero header re-validation!).
pub fn draw_glyph_band(
    h: &ValidatedCovHeader,
    payload: &[u8],
    cp: u32,
    ramp: &[u32; 256],
    band: &mut [u32],
    band_w: usize,
    dst_x: usize,
    dst_y: usize,
) -> (ok: bool)
    ensures
        ok == draw_glyph_valid(*h, payload.len() as int, old(band).len() as int, band_w as int, dst_x as int, dst_y as int),
        !ok ==> final(band)@ == old(band)@,
        ok ==> {
            &&& final(band).len() == old(band).len()
            &&& 0 <= spec_glyph_start(*h, cp)
            &&& spec_glyph_start(*h, cp) + h.stride_spec() <= payload.len()
            &&& (forall|gy: int, gx: int|
                0 <= gy < h.cell_h_spec() && 0 <= gx < h.cell_w_spec() ==>
                    #[trigger] final(band)@[(dst_y + gy) * (band_w as int) + (dst_x + gx)]
                        == ramp@[payload@[spec_glyph_start(*h, cp) + gy * h.cell_w_spec() + gx] as int])
            &&& (forall|k: int| 0 <= k < final(band).len() && !in_glyph_box(k, band_w as int, dst_x as int, dst_y as int, h.cell_w_spec(), h.cell_h_spec()) ==>
                #[trigger] final(band)@[k] == old(band)@[k])
        },
{
    proof { use_type_invariant(h); }
    let cw: usize = h.cell_w as usize;
    let ch: usize = h.cell_h as usize;
    if payload.len() != h.payload_bytes as usize
        || band_w == 0 || band_w > 8192
        || dst_x > band_w || cw > band_w - dst_x
        || dst_y > 4096
    {
        return false;
    }
    let end_y: usize = dst_y + ch;
    proof {
        assert(end_y * band_w <= 4136 * 8192) by (nonlinear_arith)
            requires end_y <= 4136, band_w <= 8192, 0 <= end_y, 0 <= band_w;
    }
    if end_y * band_w > band.len() {
        return false;
    }
    let g_start: usize = h.glyph_start_or_fallback(cp);
    blit_glyph_unchecked_pre(g_start, cw, ch, payload, ramp, band, band_w, dst_x, dst_y);
    true
}

pub open spec fn draw_row_valid(
    h: ValidatedCovHeader, payload_len: int, cells_len: int, roles_len: int,
    band_len: int, band_w: int, cols: int, x0: int, dst_y: int
) -> bool {
    &&& payload_len == h.payload_bytes_spec()
    &&& 0 <= cols <= 512
    &&& cols <= cells_len && cols <= roles_len
    &&& 1 <= band_w <= 8192
    &&& 0 <= x0 && x0 + cols * h.cell_w_spec() <= band_w
    &&& 0 <= dst_y <= 4096
    &&& (dst_y + h.cell_h_spec()) * band_w <= band_len
}

proof fn lemma_row_col_bound(c: int, cols: int, cw: int, x0: int, band_w: int) by (nonlinear_arith)
    requires 0 <= c < cols <= 512, 1 <= cw <= 32, 0 <= x0, x0 + cols * cw <= band_w <= 8192,
    ensures
        0 <= c * cw <= (c + 1) * cw <= cols * cw <= 16_384,
        (c + 1) * cw == c * cw + cw,
        x0 + c * cw + cw <= x0 + cols * cw <= band_w,
{}

pub open spec fn spec_row_pixel(
    h: ValidatedCovHeader, payload: Seq<u8>, cells: Seq<u8>, roles: Seq<u8>,
    ramps: Seq<[u32; 256]>, skip_space_role0: bool, old_band: Seq<u32>,
    band_w: int, x0: int, dst_y: int, j: int, gy: int, gx: int,
) -> u32 {
    let role = (roles[j] & 7u8) as int;
    if skip_space_role0 && cells[j] == 32u8 && role == 0 {
        old_band[(dst_y + gy) * band_w + (x0 + j * h.cell_w_spec() + gx)]
    } else {
        let g = spec_glyph_start(h, cells[j] as u32);
        ramps[role]@[payload[g + gy * h.cell_w_spec() + gx] as int]
    }
}

proof fn lemma_row_col_disjoint(
    j1: int, j2: int, cols: int, gy: int, gx: int, cw: int, ch: int,
    band_w: int, x0: int, dst_y: int, band_len: int,
)
    requires
        0 <= j1 < cols, 0 <= j2 < cols, j1 != j2, cols <= 512,
        0 <= gy < ch, 0 <= gx < cw,
        1 <= cw <= 32, 1 <= ch <= 40,
        1 <= band_w <= 8192,
        0 <= x0, x0 + cols * cw <= band_w,
        0 <= dst_y <= 4096,
        (dst_y + ch) * band_w <= band_len,
    ensures
        0 <= (dst_y + gy) * band_w + (x0 + j1 * cw + gx) < band_len,
        !in_glyph_box(
            (dst_y + gy) * band_w + (x0 + j1 * cw + gx),
            band_w, x0 + j2 * cw, dst_y, cw, ch
        ),
{
    lemma_row_col_bound(j1, cols, cw, x0, band_w);
    lemma_row_col_bound(j2, cols, cw, x0, band_w);
    lemma_band_rect_bounds(gy, gx, cw, ch, band_w, x0 + j1 * cw, dst_y, band_len);
    if j1 < j2 {
        assert(j1 * cw + gx < j2 * cw) by (nonlinear_arith)
            requires 0 <= j1 < j2, 0 <= gx < cw, 1 <= cw <= 32;
    } else {
        assert(j2 * cw + cw <= j1 * cw + gx) by (nonlinear_arith)
            requires 0 <= j2 < j1, 0 <= gx < cw, 1 <= cw <= 32;
    }
}

/// Gate 8 total, `<==>` complete row-batch painter:
/// Validates payload/band geometry ONCE per row, proves EVERY inner pixel matches
/// `spec_row_pixel` (including skipped spaces and role dispatch), and proves strict
/// frame preservation outside `[x0..x0+cols*cw, dst_y..dst_y+ch)`.
pub fn draw_row_band(
    h: &ValidatedCovHeader,
    payload: &[u8],
    cells: &[u8],
    roles: &[u8],
    ramps: &[[u32; 256]; 8],
    skip_space_role0: bool,
    band: &mut [u32],
    band_w: usize,
    cols: usize,
    x0: usize,
    dst_y: usize,
) -> (ok: bool)
    ensures
        ok == draw_row_valid(
            *h, payload.len() as int, cells.len() as int, roles.len() as int,
            old(band).len() as int, band_w as int, cols as int, x0 as int, dst_y as int
        ),
        !ok ==> final(band)@ == old(band)@,
        ok ==> {
            &&& final(band).len() == old(band).len()
            &&& (forall|j: int, gy: int, gx: int|
                0 <= j < cols && 0 <= gy < h.cell_h_spec() && 0 <= gx < h.cell_w_spec() ==>
                    #[trigger] final(band)@[(dst_y + gy) * (band_w as int) + (x0 + j * h.cell_w_spec() + gx)]
                        == spec_row_pixel(
                            *h, payload@, cells@, roles@, ramps@, skip_space_role0, old(band)@,
                            band_w as int, x0 as int, dst_y as int, j, gy, gx
                        ))
            &&& (forall|k: int|
                0 <= k < final(band).len()
                && !in_glyph_box(k, band_w as int, x0 as int, dst_y as int, (cols as int) * h.cell_w_spec(), h.cell_h_spec()) ==>
                    #[trigger] final(band)@[k] == old(band)@[k])
        },
{
    proof { use_type_invariant(h); }
    let cw: usize = h.cell_w as usize;
    let ch: usize = h.cell_h as usize;
    if payload.len() != h.payload_bytes as usize
        || cols > 512 || cols > cells.len() || cols > roles.len()
        || band_w == 0 || band_w > 8192
        || dst_y > 4096
    {
        return false;
    }
    proof {
        assert(cols * cw <= 512 * 32) by (nonlinear_arith)
            requires cols <= 512, cw <= 32, 0 <= cols, 0 <= cw;
    }
    let row_px_w: usize = cols * cw;
    if x0 > band_w || row_px_w > band_w - x0 {
        return false;
    }
    let end_y: usize = dst_y + ch;
    proof {
        assert(end_y * band_w <= 4136 * 8192) by (nonlinear_arith)
            requires end_y <= 4136, band_w <= 8192, 0 <= end_y, 0 <= band_w;
    }
    if end_y * band_w > band.len() {
        return false;
    }

    let mut c: usize = 0;
    let mut dst_x: usize = x0;
    while c < cols
        invariant
            h.valid_cov(),
            cw == h.cell_w as usize, ch == h.cell_h as usize,
            payload.len() == h.payload_bytes as usize,
            cols <= 512, cols <= cells.len(), cols <= roles.len(),
            1 <= band_w <= 8192,
            row_px_w == cols * cw,
            x0 + row_px_w <= band_w,
            dst_y <= 4096,
            (dst_y + ch) * band_w <= band.len(),
            band.len() == old(band).len(),
            c <= cols,
            dst_x == x0 + c * cw,
            forall|j: int, gy: int, gx: int|
                0 <= j < c && 0 <= gy < ch && 0 <= gx < cw ==>
                    #[trigger] band@[(dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx)]
                        == spec_row_pixel(
                            *h, payload@, cells@, roles@, ramps@, skip_space_role0, old(band)@,
                            band_w as int, x0 as int, dst_y as int, j, gy, gx
                        ),
            forall|j: int, gy: int, gx: int|
                c <= j < cols && 0 <= gy < ch && 0 <= gx < cw ==>
                    #[trigger] band@[(dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx)]
                        == old(band)@[(dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx)],
            forall|k: int|
                0 <= k < band.len()
                && !in_glyph_box(k, band_w as int, x0 as int, dst_y as int, row_px_w as int, ch as int) ==>
                    #[trigger] band@[k] == old(band)@[k],
        decreases cols - c,
    {
        proof {
            lemma_row_col_bound(c as int, cols as int, cw as int, x0 as int, band_w as int);
        }
        let ch_b: u8 = cells[c];
        let role_raw: u8 = roles[c];
        let role: usize = (role_raw & 7u8) as usize;
        proof {
            assert((role_raw & 7u8) < 8u8) by (bit_vector);
        }
        let ghost pre_band = band@;
        if !(skip_space_role0 && ch_b == 32u8 && role == 0usize) {
            let g_start: usize = h.glyph_start_or_fallback(ch_b as u32);
            blit_glyph_unchecked_pre(g_start, cw, ch, payload, &ramps[role], band, band_w, dst_x, dst_y);
            proof {
                assert forall|j: int, gy: int, gx: int|
                    0 <= j < c && 0 <= gy < ch && 0 <= gx < cw implies
                        #[trigger] band@[(dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx)]
                            == spec_row_pixel(
                                *h, payload@, cells@, roles@, ramps@, skip_space_role0, old(band)@,
                                band_w as int, x0 as int, dst_y as int, j, gy, gx
                            ) by {
                    lemma_row_col_disjoint(
                        j, c as int, cols as int, gy, gx, cw as int, ch as int,
                        band_w as int, x0 as int, dst_y as int, band.len() as int
                    );
                    let k = (dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx);
                    assert(band@[k] == pre_band[k]);
                }
                assert forall|gy: int, gx: int|
                    0 <= gy < ch && 0 <= gx < cw implies
                        #[trigger] band@[(dst_y + gy) * (band_w as int) + (x0 + (c as int) * (cw as int) + gx)]
                            == spec_row_pixel(
                                *h, payload@, cells@, roles@, ramps@, skip_space_role0, old(band)@,
                                band_w as int, x0 as int, dst_y as int, c as int, gy, gx
                            ) by {
                    assert((dst_y + gy) * (band_w as int) + (dst_x + gx) == (dst_y + gy) * (band_w as int) + (x0 + (c as int) * (cw as int) + gx));
                }
                assert forall|j: int, gy: int, gx: int|
                    c + 1 <= j < cols && 0 <= gy < ch && 0 <= gx < cw implies
                        #[trigger] band@[(dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx)]
                            == old(band)@[(dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx)] by {
                    lemma_row_col_disjoint(
                        j, c as int, cols as int, gy, gx, cw as int, ch as int,
                        band_w as int, x0 as int, dst_y as int, band.len() as int
                    );
                    let k = (dst_y + gy) * (band_w as int) + (x0 + j * (cw as int) + gx);
                    assert(band@[k] == pre_band[k]);
                }
            }
        }
        dst_x = dst_x + cw;
        c += 1;
    }
    true
}

// ============================================================================
// Non-Vacuity Witnesses (Closes B4: proves specs are satisfiable on real inputs)
// ============================================================================

pub open spec fn witness_hdr_12x26() -> Seq<u8> {
    seq![
        0x43u8, 0x52, 0x45, 0x41, // "CREA"
        0x54, 0x45, 0x4F, 0x53,   // "TEOS"
        0x46, 0x4E, 0x01, 0x00,   // "FN" + v1
        0x01, 0x00,               // kind = 1 (COV8)
        0x03, 0x00,               // flags = LINEAR_LIGHT | MONOSPACE
        0x20, 0x00, 0x00, 0x00,   // first_cp = 32
        0x5F, 0x00,               // glyph_count = 95
        12, 26, 20, 20, 4, 0,     // 12x26, base=20, em=20, reg=4, res=0
        0xC8, 0x73, 0x00, 0x00,   // payload_bytes = 29640 (0x73C8)
        1, 0, 0, 0, 0, 0, 0, 0,   // nonzero SHA-256 word 0
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ]
}

pub proof fn lemma_cfnt_non_vacuous_and_iec()
    ensures
        // 1. IEC 61966-2-1 <= 0.5 ULP optical ground truth witnessed on dark-mode palette
        iec_spec::s2l_within_half_ulp(0x0B, lut_s2l::spec_get(0x0B) as int),
        iec_spec::s2l_within_half_ulp(0xD4, lut_s2l::spec_get(0xD4) as int),
        iec_spec::l2s_within_half_ulp(2048, lut_rt::spec_l2s(2048) as int),
        // 2. Nonlinearity witness: midtone blend of (0, 255, 128) is strictly brighter than naive sRGB 128!
        spec_blend_ch(0u8, 255u8, 128u8) > 128u8,
        // 3. Exact endpoints & monotonicity
        spec_blend_ch(0x0Bu8, 0xD4u8, 0u8) == 0x0Bu8,
        spec_blend_ch(0x0Bu8, 0xD4u8, 255u8) == 0xD4u8,
        spec_blend_ch(0x0Bu8, 0xD4u8, 64u8) <= spec_blend_ch(0x0Bu8, 0xD4u8, 192u8),
        // 4. Concrete valid 64-byte 12x26 ASCII-95 header satisfies `spec_valid_cov_wire` (non-vacuity!)
        spec_valid_cov_wire(witness_hdr_12x26()),
        // 5. Out-of-domain negative sRGB rejected by finite-domain IEC predicate (closes neon-math counterexample!)
        !iec_spec::l2s_within_half_ulp(13, -1000),
{
    lemma_s2l_iec61966(0x0Bu8);
    lemma_s2l_iec61966(0xD4u8);
    lemma_l2s_iec61966(2048);
    lemma_blend_properties(0x0Bu8, 0xD4u8, 0u8);
    lemma_blend_properties(0x0Bu8, 0xD4u8, 255u8);
    lemma_blend_monotone(0x0Bu8, 0xD4u8, 64u8, 192u8);
    // Witness linear-light midpoint gamma lift: (0 + 65535*128 + 127)/255 = 32896 -> q = 2056 -> sRGB 188 > 128!
    lut_s2l::lemma_s2l_facts();
    assert(spec_lerp_lin(0, 65535, 128) == 32896);
    assert(lut_s2l::spec_round_shift4(32896) == 2056);
    lut_rt::lemma_l2s_mid_witness();
    // Witness valid 64-byte header by compute_only + existential witness i = 0!
    assert(
        witness_hdr_12x26().len() == 64
        && spec_u32(witness_hdr_12x26(), 0) == MAGIC_0
        && spec_u32(witness_hdr_12x26(), 4) == MAGIC_1
        && spec_u32(witness_hdr_12x26(), 8) == MAGIC_2_V1
        && witness_hdr_12x26()[27] == 0u8
        && spec_u16(witness_hdr_12x26(), 12) == KIND_COV8
        && (spec_u16(witness_hdr_12x26(), 14) & FLAG_LINEAR_LIGHT_COV) == FLAG_LINEAR_LIGHT_COV
        && (spec_u16(witness_hdr_12x26(), 14) & !0x0003u16) == 0u16
        && valid_scalar_range(spec_u32(witness_hdr_12x26(), 16), spec_u16(witness_hdr_12x26(), 20))
        && spec_u16(witness_hdr_12x26(), 20) == 95u16
        && witness_hdr_12x26()[22] == 12u8 && witness_hdr_12x26()[23] == 26u8
        && witness_hdr_12x26()[24] == 20u8 && witness_hdr_12x26()[25] == 20u8
        && witness_hdr_12x26()[26] == 4u8
        && spec_u32(witness_hdr_12x26(), 28) == 29640u32
        && spec_u32(witness_hdr_12x26(), 32int) == 1u32
    ) by (compute_only);
    assert(spec_u32(witness_hdr_12x26(), 32 + 4 * 0int) != 0u32);
    assert(wire_digest_nonzero(witness_hdr_12x26()));
    iec_spec::lemma_l2s_rejects_neg();
}

pub closed spec fn cfnt_non_vacuous_witness() -> bool {
    &&& iec_spec::s2l_within_half_ulp(0x0B, lut_s2l::spec_get(0x0B) as int)
    &&& iec_spec::s2l_within_half_ulp(0xD4, lut_s2l::spec_get(0xD4) as int)
    &&& iec_spec::l2s_within_half_ulp(2048, lut_rt::spec_l2s(2048) as int)
    &&& spec_blend_ch(0u8, 255u8, 128u8) > 128u8
    &&& spec_blend_ch(0x0Bu8, 0xD4u8, 0u8) == 0x0Bu8
    &&& spec_blend_ch(0x0Bu8, 0xD4u8, 255u8) == 0xD4u8
    &&& spec_blend_ch(0x0Bu8, 0xD4u8, 64u8) <= spec_blend_ch(0x0Bu8, 0xD4u8, 192u8)
    &&& spec_valid_cov_wire(witness_hdr_12x26())
    &&& !iec_spec::l2s_within_half_ulp(13, -1000)
}

pub proof fn lemma_cfnt_non_vacuous()
    ensures cfnt_non_vacuous_witness(),
{
    lemma_cfnt_non_vacuous_and_iec();
}

} // verus!
