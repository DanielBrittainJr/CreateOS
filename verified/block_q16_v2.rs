//! Host-side arithmetic rules for v1. Signed division here is mathematical floor.
#![no_std]
extern crate block_ir_v1;
use block_ir_v1::*;
use vstd::prelude::*;
use vstd::arithmetic::{div_mod::*, mul::*, power2::*};

verus! {
pub const Q16V2_MAX_SHIFT: u64 = 62;

pub proof fn lemma_shr_s_spec_is_sar(a: i64, imm: u8)
    requires imm < 64,
    ensures spec_shr_s_i64(a, imm as i64) == a >> (imm as i64),
{
    let x = a as u64;
    let k = imm as u64;
    assert(((imm as i64 as u64) & 63u64) == imm as u64) by (bit_vector)
        requires imm < 64u8;
    assert((if k == 0u64 { a }
            else if (x & 0x8000_0000_0000_0000u64) == 0u64 { (x >> k) as i64 }
            else { ((x >> k) | (0xffff_ffff_ffff_ffffu64 << ((64u64 - k) as u64))) as i64 })
            == a >> k) by (bit_vector)
        requires x == a as u64, k == imm as u64, imm < 64u8;
}

// Complementing both the quotient and the remainder gives floor for negative inputs.
proof fn floor_complement(x: int, d: int)
    requires d > 0,
    ensures (-1-x)/d == -1-x/d,
{
    lemma_fundamental_div_mod(x, d);
    lemma_mod_bound(x, d);
    lemma_mul_is_distributive_sub(d, -1, x/d);
    lemma_fundamental_div_mod_converse(-1-x, d, -1-x/d, d-1-x%d);
}

pub proof fn lemma_i64_sar_floor(a: i64, k: u64)
    requires k < 64,
    ensures spec_shr_s_i64(a, k as i64) as int == (a as int) / (pow2(k as nat) as int),
{
    lemma_shr_s_spec_is_sar(a, k as u8);
    if a >= 0 {
        assert((a >> k) as int == ((a as u64) >> k) as int) by (bit_vector)
            requires a >= 0i64, k < 64u64;
        vstd::bits::lemma_u64_shr_is_div(a as u64, k);
    } else {
        let x = (!a) as u64;
        assert((!a) as int == -1int - a as int) by (bit_vector);
        assert((a >> k) as int == -1int - (x >> k) as int) by (bit_vector)
            requires a < 0i64, k < 64u64, x == (!a) as u64;
        vstd::bits::lemma_u64_shr_is_div(x, k);
        lemma_pow2_pos(k as nat);
        floor_complement(x as int, pow2(k as nat) as int);
    }
}

// Double modulo 2^64 at each step. Bit-vector work involves only shifts and addition.
proof fn shift_mod(a: i64, k: u64)
    requires k < 64,
    ensures ((a as u64) << k) as int == (a as int * pow2(k as nat)) % 0x1_0000_0000_0000_0000int,
    decreases k,
{
    let u = a as u64;
    if k == 0 {
        lemma2_to64();
        assert(u as int == if a < 0i64 { a as int + 0x1_0000_0000_0000_0000int } else { a as int }) by (bit_vector)
            requires u == a as u64;
        assert(u as int == a as int % 0x1_0000_0000_0000_0000int);
        assert((u << k) == u) by (bit_vector) requires k == 0u64;
        assert(a as int * pow2(k as nat) == a as int) by (nonlinear_arith) requires pow2(k as nat) == 1;
        assert((u << k) as int == (a as int * pow2(k as nat)) % 0x1_0000_0000_0000_0000int);
    } else {
        let j = (k - 1) as u64;
        shift_mod(a, j);
        assert((u << k) == (u << j).wrapping_add(u << j)) by (bit_vector)
            requires 0u64 < k < 64u64, j == (k - 1u64) as u64;
        let v = u << j;
        assert(v.wrapping_add(v) as int == (v as int * 2) % 0x1_0000_0000_0000_0000int);
        lemma_pow2_unfold(k as nat);
        let p = pow2(j as nat) as int;
        lemma_mul_is_associative(a as int, p, 2);
        assert(a as int * pow2(k as nat) == (a as int * p) * 2);
        assert(v as int == (a as int * p) % 0x1_0000_0000_0000_0000int);
        let m = 0x1_0000_0000_0000_0000int;
        lemma_mul_mod_noop_left(a as int * p, 2, m);
        assert((u << k) as int == (v as int * 2) % m);
        assert((v as int * 2) % m == (a as int * p * 2) % m);
        assert((u << k) as int == (a as int * pow2(k as nat)) % m);
    }
}

pub proof fn lemma_shl_is_wrap_mul(a: i64, k: u64)
    requires k < 64,
    ensures spec_shl_i64(a, k as i64) == spec_wrap_i64(a as int * pow2(k as nat)),
{
    assert(((k as i64 as u64) & 63u64) == k) by (bit_vector) requires k < 64u64;
    shift_mod(a, k);
    let v = (a as u64) << k;
    assert((v as i64) as int == if v < 0x8000_0000_0000_0000u64 { v as int }
        else { v as int - 0x1_0000_0000_0000_0000int }) by (bit_vector);
}

// Scale the quotient/remainder decomposition. This works for either sign of a.
proof fn scale_floor(a: int, p: int, d: int)
    requires p > 0, d > 0,
    ensures (a * p) / (d * p) == a / d,
{
    let q = a/d;
    let r = a%d;
    lemma_fundamental_div_mod(a, d);
    lemma_mod_bound(a, d);
    lemma_mul_strict_inequality(r, d, p);
    lemma_mul_inequality(0, r, p);
    assert(a*p == (d*p)*q + r*p) by (nonlinear_arith) requires a == d*q+r;
    lemma_fundamental_div_mod_converse(a*p, d*p, q, r*p);
}

proof fn small_power(s: u64)
    requires s < 16,
    ensures 1 <= pow2(s as nat) < 65536,
{
    lemma2_to64();
    lemma_pow2_pos(s as nat);
    lemma_pow2_strictly_increases(s as nat, 16);
}

pub proof fn lemma_q16_mul_pow2_sar(a: i64, s: u64)
    requires s < 16,
    ensures spec_q16_mul_wide(a, pow2(s as nat) as i64) == spec_shr_s_i64(a, (16 - s) as i64),
{
    let k = (16u64 - s) as u64;
    small_power(s);
    lemma2_to64();
    lemma_pow2_pos(k as nat);
    lemma_pow2_adds(k as nat, s as nat);
    scale_floor(a as int, pow2(s as nat) as int, pow2(k as nat) as int);
    lemma_i64_sar_floor(a, k);
    lemma_q16_mul_wide_nowrap(a, pow2(s as nat) as i64);
}

pub proof fn lemma_q16_mul_pow2_sar_x86(a: i64, s: u64)
    requires s < 16,
    ensures spec_q16_mul_wide(a, pow2(s as nat) as i64) == a >> ((16 - s) as i64),
{
    lemma_q16_mul_pow2_sar(a, s);
    lemma_shr_s_spec_is_sar(a, (16 - s) as u8);
}

pub proof fn lemma_q16_mul_pow2_shl(a: i64, s: u64)
    requires 16 < s <= 62,
    ensures spec_q16_mul_wide(a, pow2(s as nat) as i64) == spec_shl_i64(a, (s - 16) as i64),
{
    let k = (s - 16) as u64;
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_strictly_increases(s as nat, 63);
    lemma_pow2_adds(k as nat, 16);
    lemma_mul_is_associative(a as int, pow2(k as nat) as int, 65536);
    lemma_shl_is_wrap_mul(a, k);
}

pub proof fn lemma_select_distrib_bin(op: BinOpV1, a: i64, c: i64, k1: i64, k2: i64)
    ensures spec_eval_bin(op, a, spec_select_i64(c, k1, k2)) ==
        spec_select_i64(c, spec_eval_bin(op, a, k1), spec_eval_bin(op, a, k2)),
{
    if c != 0 {} else {}
}

pub proof fn lemma_select_distrib_bin_left(op: BinOpV1, a: i64, c: i64, k1: i64, k2: i64)
    ensures spec_eval_bin(op, spec_select_i64(c, k1, k2), a) ==
        spec_select_i64(c, spec_eval_bin(op, k1, a), spec_eval_bin(op, k2, a)),
{
    if c != 0 {} else {}
}

pub proof fn lemma_q16_select_pow2(a: i64, c: i64, s1: u64, s2: u64)
    requires s1 < 16, s2 < 16,
    ensures spec_q16_mul_wide(a, spec_select_i64(c, pow2(s1 as nat) as i64, pow2(s2 as nat) as i64))
        == spec_select_i64(c, spec_shr_s_i64(a, (16-s1) as i64), spec_shr_s_i64(a, (16-s2) as i64)),
{
    lemma_q16_mul_pow2_sar(a, s1);
    lemma_q16_mul_pow2_sar(a, s2);
    if c != 0 {} else {}
}

pub open spec fn in_square(a: i64, b: i64, r: int) -> bool {
    -r <= a <= r && -r <= b <= r
}

proof fn product_bound(x: int, y: int, r: int)
    requires -r <= x <= r, -r <= y <= r,
    ensures -(r*r) <= x*y <= r*r,
{
    assert(-(r*r) <= x*y <= r*r) by (nonlinear_arith)
        requires -r <= x <= r, -r <= y <= r;
}

pub proof fn lemma_q16_narrow_product_fits(a: i64, b: i64)
    requires in_square(a, b, 3_037_000_499),
    ensures i64::MIN < a as int * b as int <= i64::MAX,
{
    assert forall|r: int| #[trigger] in_square(a, b, r) implies
        -(r*r) <= a as int * b as int <= r*r by {
        product_bound(a as int, b as int, r);
    }
}

pub proof fn lemma_q16_narrow_eq_wide(a: i64, b: i64)
    requires in_square(a, b, 3_037_000_499),
    ensures spec_q16_mul_wide(a, b) == spec_shr_s_i64(a.wrapping_mul(b), 16),
{
    lemma_q16_narrow_product_fits(a, b);
    assert(a.wrapping_mul(b) as int == a as int * b as int);
    lemma2_to64();
    lemma_i64_sar_floor(a.wrapping_mul(b), 16);
    lemma_q16_mul_wide_nowrap(a, b);
}

pub proof fn lemma_q16_narrow_bound_tight()
    ensures
        spec_q16_mul_wide(3_037_000_500, 3_037_000_500) == 140_737_488_357_547,
        spec_shr_s_i64(3_037_000_500i64.wrapping_mul(3_037_000_500), 16) == -140_737_488_353_109,
        spec_q16_mul_wide(3_037_000_500, 3_037_000_500) !=
            spec_shr_s_i64(3_037_000_500i64.wrapping_mul(3_037_000_500), 16),
{
    lemma2_to64();
    lemma_i64_sar_floor(3_037_000_500i64.wrapping_mul(3_037_000_500), 16);
}

pub proof fn lemma_q16_i64_min_pow2_counterexample()
    ensures (1i64 << 63i64) == i64::MIN,
        spec_q16_mul_wide(1, i64::MIN) == -140_737_488_355_328,
        spec_shl_i64(1, 47) == 140_737_488_355_328,
        spec_q16_mul_wide(1, i64::MIN) != spec_shl_i64(1, 47),
{
    assert(1i64 << 63u64 == i64::MIN) by (bit_vector);
    lemma_shl_is_wrap_mul(1, 47);
    lemma2_to64_rest();
}

pub proof fn lemma_q16_negpow2_i64_min_counterexample(s: u64)
    requires s < 16,
    ensures spec_q16_mul_wide(i64::MIN, (-(pow2(s as nat) as i64)) as i64) !=
        spec_shr_s_i64(0i64.wrapping_sub(i64::MIN), (16 - s) as i64),
{
    small_power(s);
    let p = pow2(s as nat) as i64;
    assert(0i64.wrapping_sub(i64::MIN) == i64::MIN);
    lemma_q16_mul_pow2_sar(i64::MIN, s);
    lemma_q16_mul_wide_nowrap(i64::MIN, p);
    lemma_q16_mul_wide_nowrap(i64::MIN, (-p) as i64);
}

pub fn q16_v2_witness() -> (ok: bool)
    ensures ok,
{
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        lemma_q16_mul_pow2_sar_x86(-9i64, 13);
        lemma_q16_mul_pow2_shl(i64::MAX, 62);
        lemma_shl_is_wrap_mul(i64::MAX, 46);
        lemma_q16_narrow_eq_wide(-3_037_000_499i64, 3_037_000_499);
        lemma_shr_s_spec_is_sar((-3_037_000_499i64).wrapping_mul(3_037_000_499), 16);
        lemma_q16_narrow_bound_tight();
        lemma_shr_s_spec_is_sar(3_037_000_500i64.wrapping_mul(3_037_000_500), 16);
        lemma_q16_i64_min_pow2_counterexample();
        lemma_q16_negpow2_i64_min_counterexample(13);
        lemma_shr_s_spec_is_sar(0i64.wrapping_sub(i64::MIN), 3);
        assert((i64::MAX << 46u64) == -70368744177664i64) by (bit_vector);
        assert((1i64 << 62u64) == 4611686018427387904i64) by (bit_vector);
        assert((1i64 << 47u64) == 140737488355328i64) by (bit_vector);
    }
    let a = 3_037_000_499i64;
    let b = 3_037_000_500i64;
    total_q16_mul_wide(-9, 8192) == (-9i64 >> 3)
        && total_q16_mul_wide(i64::MAX, 1i64 << 62) == (i64::MAX << 46)
        && total_q16_mul_wide(-a, a) == ((-a).wrapping_mul(a) >> 16)
        && total_q16_mul_wide(b, b) != (b.wrapping_mul(b) >> 16)
        && total_q16_mul_wide(1, i64::MIN) != (1i64 << 47)
        && total_q16_mul_wide(i64::MIN, -8192) != (0i64.wrapping_sub(i64::MIN) >> 3)
}
}
