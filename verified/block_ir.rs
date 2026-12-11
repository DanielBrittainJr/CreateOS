//! CreateOS — Milestone 2 Stage 1 Formally Verified `CoreBlock` v0 IR,
//! Authoritative Semantics, Algebraic Simplifier + DCE, Cross-Block Fusion,
//! Beat-Derived Observer View & Sound Proof Reuse (`verified/block_ir.rs`).
//!
//! 100% `#![no_std]` pure Rust + Verus:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO `admit`, ZERO floats
//!   - 100% Gate 8 total `pub` exec API (ZERO `requires` on any `pub fn`, ZERO `pub` fields on
//!     `#[verifier::type_invariant]` structs)

#![no_std]

use vstd::prelude::*;

verus! {

// ============================================================================
// Constants
// ============================================================================

pub const MAX_COLS: usize = 8;
pub const MAX_ROWS: usize = 64;
pub const MAX_NODES: usize = 32;

pub spec const U64_MOD: int = 0x1_0000_0000_0000_0000int;

// ============================================================================
// Section 1: Wrapping u64 Ring (Z / 2^64 Z) & Boolean Ring ({0,1}^64)
// ============================================================================

pub open spec fn u64_add(x: u64, y: u64) -> u64 {
    ((x as int + y as int) % U64_MOD) as u64
}

pub open spec fn u64_sub(x: u64, y: u64) -> u64 {
    (((x as int - y as int) + U64_MOD) % U64_MOD) as u64
}

pub open spec fn u64_mul(x: u64, y: u64) -> u64 {
    ((x as int * y as int) % U64_MOD) as u64
}

pub open spec fn u64_xor(x: u64, y: u64) -> u64 {
    x ^ y
}

pub open spec fn u64_and(x: u64, y: u64) -> u64 {
    x & y
}

pub open spec fn u64_or(x: u64, y: u64) -> u64 {
    x | y
}

pub open spec fn u64_shl(x: u64, imm: u8) -> u64 {
    x << ((imm & 63u8) as u64)
}

pub open spec fn u64_shr(x: u64, imm: u8) -> u64 {
    x >> ((imm & 63u8) as u64)
}

pub open spec fn u64_sar(x: u64, imm: u8) -> u64 {
    let s = imm & 63u8;
    if s == 0u8 {
        x
    } else if (x & 0x8000_0000_0000_0000u64) == 0u64 {
        x >> (s as u64)
    } else {
        (x >> (s as u64)) | (0xFFFF_FFFF_FFFF_FFFFu64 << ((64u8 - s) as u64))
    }
}

pub open spec fn u64_eq(x: u64, y: u64) -> u64 {
    if x == y { 1u64 } else { 0u64 }
}

pub open spec fn u64_lt(x: u64, y: u64) -> u64 {
    if x < y { 1u64 } else { 0u64 }
}

pub open spec fn u64_slt(x: u64, y: u64) -> u64 {
    if (x ^ 0x8000_0000_0000_0000u64) < (y ^ 0x8000_0000_0000_0000u64) { 1u64 } else { 0u64 }
}

pub open spec fn u64_select(c: u64, t: u64, f: u64) -> u64 {
    if c != 0u64 { t } else { f }
}

pub fn wrapping_shl_u64(x: u64, imm: u8) -> (out: u64)
    ensures
        out == u64_shl(x, imm),
{
    let s: u8 = imm & 63u8;
    proof {
        assert(s < 64u8) by (bit_vector) requires s == (imm & 63u8);
    }
    let su: u32 = s as u32;
    let out = x.wrapping_shl(su);
    proof {
        assert(x.wrapping_shl(su) == (x << (su as u64))) by (bit_vector) requires su < 64u32;
    }
    out
}

pub fn wrapping_shr_u64(x: u64, imm: u8) -> (out: u64)
    ensures
        out == u64_shr(x, imm),
{
    let s: u8 = imm & 63u8;
    proof {
        assert(s < 64u8) by (bit_vector) requires s == (imm & 63u8);
    }
    let su: u32 = s as u32;
    let out = x.wrapping_shr(su);
    proof {
        assert(x.wrapping_shr(su) == (x >> (su as u64))) by (bit_vector) requires su < 64u32;
    }
    out
}

pub fn wrapping_sar_u64(x: u64, imm: u8) -> (out: u64)
    ensures
        out == u64_sar(x, imm),
{
    let s: u8 = imm & 63u8;
    proof {
        assert(s < 64u8) by (bit_vector) requires s == (imm & 63u8);
    }
    if s == 0u8 {
        x
    } else {
        let su: u32 = s as u32;
        let base = x.wrapping_shr(su);
        proof {
            assert(x.wrapping_shr(su) == (x >> (su as u64))) by (bit_vector) requires su < 64u32;
        }
        if (x & 0x8000_0000_0000_0000u64) == 0u64 {
            base
        } else {
            let rem: u8 = 64u8 - s;
            let ru: u32 = rem as u32;
            let fill = 0xFFFF_FFFF_FFFF_FFFFu64.wrapping_shl(ru);
            proof {
                assert(0xFFFF_FFFF_FFFF_FFFFu64.wrapping_shl(ru) == (0xFFFF_FFFF_FFFF_FFFFu64 << (ru as u64)))
                    by (bit_vector) requires ru < 64u32;
            }
            base | fill
        }
    }
}

pub fn eq_u64(x: u64, y: u64) -> (out: u64)
    ensures
        out == u64_eq(x, y),
{
    if x == y { 1u64 } else { 0u64 }
}

pub fn lt_u64(x: u64, y: u64) -> (out: u64)
    ensures
        out == u64_lt(x, y),
{
    if x < y { 1u64 } else { 0u64 }
}

pub fn slt_u64(x: u64, y: u64) -> (out: u64)
    ensures
        out == u64_slt(x, y),
{
    if (x ^ 0x8000_0000_0000_0000u64) < (y ^ 0x8000_0000_0000_0000u64) { 1u64 } else { 0u64 }
}

pub fn select_u64(c: u64, t: u64, f: u64) -> (out: u64)
    ensures
        out == u64_select(c, t, f),
{
    if c != 0u64 { t } else { f }
}

pub proof fn lemma_shift_zero(x: u64)
    ensures
        u64_shl(x, 0u8) == x,
        u64_shr(x, 0u8) == x,
        u64_sar(x, 0u8) == x,
{
    assert((0u8 & 63u8) == 0u8) by (bit_vector);
    assert((x << ((0u8 & 63u8) as u64)) == x) by (bit_vector);
    assert((x >> ((0u8 & 63u8) as u64)) == x) by (bit_vector);
}

pub fn wrapping_add_u64(x: u64, y: u64) -> (out: u64)
    ensures
        out == u64_add(x, y),
{
    let out = x.wrapping_add(y);
    proof {
        let s = x as int + y as int;
        if s < U64_MOD {
            assert(s % U64_MOD == s) by (nonlinear_arith)
                requires 0 <= s < U64_MOD,
            {}
        } else {
            assert(s % U64_MOD == s - U64_MOD) by (nonlinear_arith)
                requires U64_MOD <= s < 2 * U64_MOD,
            {}
        }
    }
    out
}

pub fn wrapping_sub_u64(x: u64, y: u64) -> (out: u64)
    ensures
        out == u64_sub(x, y),
{
    let out = x.wrapping_sub(y);
    proof {
        let d = x as int - y as int;
        if x >= y {
            assert((d + U64_MOD) % U64_MOD == d) by (nonlinear_arith)
                requires 0 <= d < U64_MOD,
            {}
        } else {
            assert((d + U64_MOD) % U64_MOD == d + U64_MOD) by (nonlinear_arith)
                requires 0 <= d + U64_MOD < U64_MOD,
            {}
        }
    }
    out
}

pub fn wrapping_mul_u64(x: u64, y: u64) -> (out: u64)
    ensures
        out == u64_mul(x, y),
{
    x.wrapping_mul(y)
}

proof fn lemma_mod_add_mod(a: int, b: int)
    ensures
        ((a % U64_MOD) + b) % U64_MOD == (a + b) % U64_MOD,
        (a + (b % U64_MOD)) % U64_MOD == (a + b) % U64_MOD,
{
    let qa = a / U64_MOD;
    let ra = a % U64_MOD;
    let qb = b / U64_MOD;
    let rb = b % U64_MOD;
    assert(a == qa * U64_MOD + ra) by (nonlinear_arith)
        requires qa == a / U64_MOD, ra == a % U64_MOD,
    {}
    assert(b == qb * U64_MOD + rb) by (nonlinear_arith)
        requires qb == b / U64_MOD, rb == b % U64_MOD,
    {}
    assert(((qa * U64_MOD) + (ra + b)) % U64_MOD == (ra + b) % U64_MOD) by (nonlinear_arith);
    assert((a + b) == (qa * U64_MOD) + (ra + b)) by (nonlinear_arith)
        requires a == qa * U64_MOD + ra,
    {}
    assert(((qb * U64_MOD) + (a + rb)) % U64_MOD == (a + rb) % U64_MOD) by (nonlinear_arith);
    assert((a + b) == (qb * U64_MOD) + (a + rb)) by (nonlinear_arith)
        requires b == qb * U64_MOD + rb,
    {}
}

proof fn lemma_mod_mul_mod(a: int, b: int)
    ensures
        ((a % U64_MOD) * b) % U64_MOD == (a * b) % U64_MOD,
        (a * (b % U64_MOD)) % U64_MOD == (a * b) % U64_MOD,
{
    let qa = a / U64_MOD;
    let ra = a % U64_MOD;
    let qb = b / U64_MOD;
    let rb = b % U64_MOD;
    assert(a == qa * U64_MOD + ra) by (nonlinear_arith)
        requires qa == a / U64_MOD, ra == a % U64_MOD,
    {}
    assert(b == qb * U64_MOD + rb) by (nonlinear_arith)
        requires qb == b / U64_MOD, rb == b % U64_MOD,
    {}
    assert(a * b == (qa * b) * U64_MOD + ra * b) by (nonlinear_arith)
        requires a == qa * U64_MOD + ra,
    {}
    assert(((qa * b) * U64_MOD + ra * b) % U64_MOD == (ra * b) % U64_MOD) by (nonlinear_arith);
    assert(a * b == (a * qb) * U64_MOD + a * rb) by (nonlinear_arith)
        requires b == qb * U64_MOD + rb,
    {}
    assert(((a * qb) * U64_MOD + a * rb) % U64_MOD == (a * rb) % U64_MOD) by (nonlinear_arith);
}

// --- Commutative Ring Laws on (Z / 2^64 Z, +, *) ---

pub proof fn lemma_ring_add_comm(x: u64, y: u64)
    ensures u64_add(x, y) == u64_add(y, x),
{}

pub proof fn lemma_ring_add_assoc(x: u64, y: u64, z: u64)
    ensures u64_add(u64_add(x, y), z) == u64_add(x, u64_add(y, z)),
{
    let xi = x as int;
    let yi = y as int;
    let zi = z as int;
    assert(0 <= (xi + yi) % U64_MOD < U64_MOD) by (nonlinear_arith);
    assert(0 <= (yi + zi) % U64_MOD < U64_MOD) by (nonlinear_arith);
    lemma_mod_add_mod(xi + yi, zi);
    lemma_mod_add_mod(xi, yi + zi);
    assert((xi + yi) + zi == xi + (yi + zi));
}

pub proof fn lemma_ring_add_zero(x: u64)
    ensures
        u64_add(x, 0u64) == x,
        u64_add(0u64, x) == x,
{
    let xi = x as int;
    assert(xi % U64_MOD == xi) by (nonlinear_arith)
        requires 0 <= xi < U64_MOD,
    {}
}

pub proof fn lemma_ring_sub_zero(x: u64)
    ensures u64_sub(x, 0u64) == x,
{
    let xi = x as int;
    assert((xi + U64_MOD) % U64_MOD == xi) by (nonlinear_arith)
        requires 0 <= xi < U64_MOD,
    {}
}

pub proof fn lemma_ring_sub_self(x: u64)
    ensures u64_sub(x, x) == 0u64,
{
    assert(U64_MOD % U64_MOD == 0int) by (nonlinear_arith);
}

pub proof fn lemma_ring_add_sub_cancel(x: u64, c: u64)
    ensures u64_sub(u64_add(x, c), c) == x,
{
    let xi = x as int;
    let ci = c as int;
    assert(0 <= (xi + ci) % U64_MOD < U64_MOD) by (nonlinear_arith);
    lemma_mod_add_mod(xi + ci, U64_MOD - ci);
    assert((xi + ci) + (U64_MOD - ci) == xi + U64_MOD);
    assert((xi + U64_MOD) % U64_MOD == xi) by (nonlinear_arith)
        requires 0 <= xi < U64_MOD,
    {}
}

pub proof fn lemma_ring_mul_comm(x: u64, y: u64)
    ensures u64_mul(x, y) == u64_mul(y, x),
{
    assert((x as int) * (y as int) == (y as int) * (x as int)) by (nonlinear_arith);
}

pub proof fn lemma_ring_mul_assoc(x: u64, y: u64, z: u64)
    ensures u64_mul(u64_mul(x, y), z) == u64_mul(x, u64_mul(y, z)),
{
    let xi = x as int;
    let yi = y as int;
    let zi = z as int;
    assert(0 <= (xi * yi) % U64_MOD < U64_MOD) by (nonlinear_arith);
    assert(0 <= (yi * zi) % U64_MOD < U64_MOD) by (nonlinear_arith);
    lemma_mod_mul_mod(xi * yi, zi);
    lemma_mod_mul_mod(xi, yi * zi);
    assert((xi * yi) * zi == xi * (yi * zi)) by (nonlinear_arith);
}

pub proof fn lemma_ring_mul_one(x: u64)
    ensures
        u64_mul(x, 1u64) == x,
        u64_mul(1u64, x) == x,
{
    let xi = x as int;
    assert((xi * 1int) % U64_MOD == xi) by (nonlinear_arith)
        requires 0 <= xi < U64_MOD,
    {}
    assert((1int * xi) % U64_MOD == xi) by (nonlinear_arith)
        requires 0 <= xi < U64_MOD,
    {}
}

pub proof fn lemma_ring_mul_zero(x: u64)
    ensures
        u64_mul(x, 0u64) == 0u64,
        u64_mul(0u64, x) == 0u64,
{
    assert((x as int * 0int) % U64_MOD == 0int) by (nonlinear_arith);
    assert((0int * x as int) % U64_MOD == 0int) by (nonlinear_arith);
}

pub proof fn lemma_ring_mul_distributes_add(a: u64, b: u64, c: u64)
    ensures u64_mul(a, u64_add(b, c)) == u64_add(u64_mul(a, b), u64_mul(a, c)),
{
    let ai = a as int;
    let bi = b as int;
    let ci = c as int;
    assert(0 <= (bi + ci) % U64_MOD < U64_MOD) by (nonlinear_arith);
    assert(0 <= (ai * bi) % U64_MOD < U64_MOD) by (nonlinear_arith);
    assert(0 <= (ai * ci) % U64_MOD < U64_MOD) by (nonlinear_arith);
    lemma_mod_mul_mod(ai, bi + ci);
    lemma_mod_add_mod(ai * bi, (ai * ci) % U64_MOD);
    lemma_mod_add_mod(ai * bi, ai * ci);
    assert(ai * (bi + ci) == ai * bi + ai * ci) by (nonlinear_arith);
}

pub proof fn lemma_ring_mul_two_eq_add(x: u64)
    ensures u64_mul(x, 2u64) == u64_add(x, x),
{
    assert((x as int) * 2int == (x as int) + (x as int)) by (nonlinear_arith);
}

// --- Boolean Ring & Bitwise Laws on ({0,1}^64, ^, &, |) ---

pub proof fn lemma_bool_xor_comm(x: u64, y: u64)
    ensures u64_xor(x, y) == u64_xor(y, x),
{
    assert((x ^ y) == (y ^ x)) by (bit_vector);
}

pub proof fn lemma_bool_xor_assoc(x: u64, y: u64, z: u64)
    ensures u64_xor(u64_xor(x, y), z) == u64_xor(x, u64_xor(y, z)),
{
    assert(((x ^ y) ^ z) == (x ^ (y ^ z))) by (bit_vector);
}

pub proof fn lemma_bool_xor_zero(x: u64)
    ensures
        u64_xor(x, 0u64) == x,
        u64_xor(0u64, x) == x,
{
    assert((x ^ 0u64) == x && (0u64 ^ x) == x) by (bit_vector);
}

pub proof fn lemma_bool_xor_self(x: u64)
    ensures u64_xor(x, x) == 0u64,
{
    assert((x ^ x) == 0u64) by (bit_vector);
}

pub proof fn lemma_bool_and_comm(x: u64, y: u64)
    ensures u64_and(x, y) == u64_and(y, x),
{
    assert((x & y) == (y & x)) by (bit_vector);
}

pub proof fn lemma_bool_and_assoc(x: u64, y: u64, z: u64)
    ensures u64_and(u64_and(x, y), z) == u64_and(x, u64_and(y, z)),
{
    assert(((x & y) & z) == (x & (y & z))) by (bit_vector);
}

pub proof fn lemma_bool_and_all_ones(x: u64)
    ensures
        u64_and(x, u64::MAX) == x,
        u64_and(u64::MAX, x) == x,
{
    assert((x & 0xFFFF_FFFF_FFFF_FFFFu64) == x && (0xFFFF_FFFF_FFFF_FFFFu64 & x) == x) by (bit_vector);
}

pub proof fn lemma_bool_and_zero(x: u64)
    ensures
        u64_and(x, 0u64) == 0u64,
        u64_and(0u64, x) == 0u64,
{
    assert((x & 0u64) == 0u64 && (0u64 & x) == 0u64) by (bit_vector);
}

pub proof fn lemma_bool_and_self(x: u64)
    ensures u64_and(x, x) == x,
{
    assert((x & x) == x) by (bit_vector);
}

pub proof fn lemma_bool_and_distributes_xor(x: u64, y: u64, z: u64)
    ensures u64_and(x, u64_xor(y, z)) == u64_xor(u64_and(x, y), u64_and(x, z)),
{
    assert((x & (y ^ z)) == ((x & y) ^ (x & z))) by (bit_vector);
}

pub proof fn lemma_bool_or_comm(x: u64, y: u64)
    ensures u64_or(x, y) == u64_or(y, x),
{
    assert((x | y) == (y | x)) by (bit_vector);
}

pub proof fn lemma_bool_or_zero(x: u64)
    ensures
        u64_or(x, 0u64) == x,
        u64_or(0u64, x) == x,
{
    assert((x | 0u64) == x && (0u64 | x) == x) by (bit_vector);
}

pub proof fn lemma_bool_or_all_ones(x: u64)
    ensures
        u64_or(x, u64::MAX) == u64::MAX,
        u64_or(u64::MAX, x) == u64::MAX,
{
    assert((x | 0xFFFF_FFFF_FFFF_FFFFu64) == 0xFFFF_FFFF_FFFF_FFFFu64
        && (0xFFFF_FFFF_FFFF_FFFFu64 | x) == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector);
}

pub proof fn lemma_bool_or_self(x: u64)
    ensures u64_or(x, x) == x,
{
    assert((x | x) == x) by (bit_vector);
}

pub proof fn lemma_ring_and_bool_do_not_cross_distribute()
    ensures
        u64_xor(1u64, u64_add(1u64, 1u64)) != u64_add(u64_xor(1u64, 1u64), u64_xor(1u64, 1u64)),
{
    assert(u64_add(1u64, 1u64) == 2u64) by (nonlinear_arith);
    assert((1u64 ^ 2u64) == 3u64) by (bit_vector);
    assert((1u64 ^ 1u64) == 0u64) by (bit_vector);
    assert(u64_add(0u64, 0u64) == 0u64) by (nonlinear_arith);
}

// ============================================================================
// Section 2: CoreBlock v0 IR, Authority Mask Helpers & Authoritative Semantics
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ExprNode {
    Const(u64),
    ReadCol(u8),
    Add(u8, u8),
    Sub(u8, u8),
    Mul(u8, u8),
    Xor(u8, u8),
    And(u8, u8),
    Or(u8, u8),
    Shl(u8, u8),
    Shr(u8, u8),
    Sar(u8, u8),
    Eq(u8, u8),
    Lt(u8, u8),
    Slt(u8, u8),
    Select(u8, u8, u8),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum IrReject {
    EmptyOrOverflowNodes,
    InvalidWriteCol,
    ReadWriteOverlap,
    UnauthorizedFootprint,
    InvalidNodeRef,
    UnauthorizedReadCol,
    InvalidShiftImm,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FusionReject {
    DomainMismatch,
    CapMismatch,
    WriteColCollision,
    NotDataDependent,
    IntermediateObserved,
    SelfCycleReadWrite,
    NodeCapacityExceeded,
    InvalidBeatIndex,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SystemContext {
    pub exported_mask: u8,
    pub pre_mask: u8,
    pub other_readers_mask: u8,
}

pub open spec fn col_bit_spec(col: int) -> u8 {
    if 0 <= col < MAX_COLS {
        (1u8 << (col as u8))
    } else {
        0u8
    }
}

pub open spec fn col_in_mask(mask: u8, col: int) -> bool {
    0 <= col < MAX_COLS && (((mask >> (col as u8)) & 1u8) == 1u8)
}

pub open spec fn mask_subset(sub: u8, sup: u8) -> bool {
    (sub & !sup) == 0u8
}

pub open spec fn derived_observer_view(ctx: SystemContext) -> u8 {
    ctx.exported_mask | ctx.pre_mask | ctx.other_readers_mask
}

proof fn lemma_bit_in_mask_iff_and(mask: u8, col: u8)
    requires col < MAX_COLS,
    ensures col_in_mask(mask, col as int) <==> ((mask & (1u8 << col)) != 0u8),
{
    assert((col < 8u8) ==> ((((mask >> col) & 1u8) == 1u8) <==> ((mask & (1u8 << col)) != 0u8)))
        by (bit_vector);
}

proof fn lemma_mask_subset_implies_col(sub: u8, sup: u8, col: int)
    requires
        mask_subset(sub, sup),
        col_in_mask(sub, col),
    ensures
        col_in_mask(sup, col),
{
    let c = col as u8;
    assert((c < 8u8 && ((sub & !sup) == 0u8) && (((sub >> c) & 1u8) == 1u8))
        ==> (((sup >> c) & 1u8) == 1u8)) by (bit_vector);
}

proof fn lemma_or_mask_membership(m1: u8, m2: u8, col: int)
    requires 0 <= col < MAX_COLS,
    ensures col_in_mask(m1 | m2, col) <==> (col_in_mask(m1, col) || col_in_mask(m2, col)),
{
    let c = col as u8;
    assert((c < 8u8) ==> (((( (m1 | m2) >> c) & 1u8) == 1u8)
        <==> ((((m1 >> c) & 1u8) == 1u8) || (((m2 >> c) & 1u8) == 1u8)))) by (bit_vector);
}

proof fn lemma_col_bit_membership(target: u8, c: int)
    requires
        target < MAX_COLS,
        0 <= c < MAX_COLS,
    ensures
        col_in_mask(1u8 << target, c) <==> (c == target as int),
{
    let cu = c as u8;
    assert((target < 8u8 && cu < 8u8) ==> (((((1u8 << target) >> cu) & 1u8) == 1u8) <==> (cu == target)))
        by (bit_vector);
}

proof fn lemma_clear_bit_membership(m: u8, drop_col: u8, col: int)
    requires
        drop_col < MAX_COLS,
        0 <= col < MAX_COLS,
    ensures
        col_in_mask(m & !(1u8 << drop_col), col) <==> (col_in_mask(m, col) && col != drop_col as int),
{
    let c = col as u8;
    assert((drop_col < 8u8 && c < 8u8) ==> (
        ((((m & !(1u8 << drop_col)) >> c) & 1u8) == 1u8)
        <==> ((((m >> c) & 1u8) == 1u8) && c != drop_col)
    )) by (bit_vector);
}

proof fn lemma_set_bit_preserves_subset(acc: u8, sup: u8, col: u8)
    requires
        col < MAX_COLS,
        mask_subset(acc, sup),
        col_in_mask(sup, col as int),
    ensures
        mask_subset(acc | (1u8 << col), sup),
        col_in_mask(acc | (1u8 << col), col as int),
{
    assert((col < 8u8 && ((acc & !sup) == 0u8) && (((sup >> col) & 1u8) == 1u8)) ==> (
        (((acc | (1u8 << col)) & !sup) == 0u8)
        && ((((acc | (1u8 << col)) >> col) & 1u8) == 1u8)
    )) by (bit_vector);
}

proof fn lemma_subset_trans_or_wbit(sub_rm: u8, orig_rm: u8, wbit: u8, cap: u8)
    requires
        mask_subset(sub_rm, orig_rm),
        mask_subset(orig_rm | wbit, cap),
    ensures
        mask_subset(sub_rm | wbit, cap),
{
    assert((((sub_rm & !orig_rm) == 0u8) && (((orig_rm | wbit) & !cap) == 0u8))
        ==> (((sub_rm | wbit) & !cap) == 0u8)) by (bit_vector);
}

pub open spec fn node_wf_at(node: ExprNode, idx: int, read_mask: u8) -> bool {
    match node {
        ExprNode::Const(_) => true,
        ExprNode::ReadCol(c) => (c as int) < MAX_COLS && col_in_mask(read_mask, c as int),
        ExprNode::Add(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Sub(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Mul(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Xor(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::And(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Or(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Shl(a, imm) => (a as int) < idx && imm < 64u8,
        ExprNode::Shr(a, imm) => (a as int) < idx && imm < 64u8,
        ExprNode::Sar(a, imm) => (a as int) < idx && imm < 64u8,
        ExprNode::Eq(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Lt(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Slt(a, b) => (a as int) < idx && (b as int) < idx,
        ExprNode::Select(c, t, f) => (c as int) < idx && (t as int) < idx && (f as int) < idx,
    }
}

pub open spec fn block_nodes_wf(nodes: Seq<ExprNode>, count: int, read_mask: u8) -> bool {
    &&& 1 <= count <= MAX_NODES
    &&& nodes.len() == MAX_NODES
    &&& forall|i: int| 0 <= i < count ==> node_wf_at(nodes[i], i, read_mask)
}

pub open spec fn block_args_wf(
    nodes: Seq<ExprNode>,
    node_count: int,
    read_mask: u8,
    write_col: u8,
    cap_mask: u8,
) -> bool {
    &&& 1 <= node_count <= MAX_NODES
    &&& nodes.len() == MAX_NODES
    &&& (write_col as int) < MAX_COLS
    &&& !col_in_mask(read_mask, write_col as int)
    &&& mask_subset(read_mask | col_bit_spec(write_col as int), cap_mask)
    &&& block_nodes_wf(nodes, node_count, read_mask)
}

pub open spec fn table_wf(s: Seq<Seq<u64>>, nrows: int) -> bool {
    &&& s.len() == MAX_COLS
    &&& 0 <= nrows <= MAX_ROWS
    &&& forall|c: int| 0 <= c < MAX_COLS ==> s[c].len() == MAX_ROWS
}

pub open spec fn table_eq_on_mask(s1: Seq<Seq<u64>>, s2: Seq<Seq<u64>>, mask: u8, nrows: int) -> bool {
    forall|c: int, r: int|
        0 <= c < MAX_COLS && col_in_mask(mask, c) && 0 <= r < nrows ==> s1[c][r] == s2[c][r]
}

pub open spec fn eval_node(
    nodes: Seq<ExprNode>,
    idx: int,
    state: Seq<Seq<u64>>,
    row: int,
) -> u64
    decreases idx,
{
    if !(0 <= idx < nodes.len()) {
        0u64
    } else {
        match nodes[idx] {
            ExprNode::Const(v) => v,
            ExprNode::ReadCol(c) => {
                if (c as int) < state.len() && 0 <= row < state[c as int].len() {
                    state[c as int][row]
                } else {
                    0u64
                }
            },
            ExprNode::Add(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_add(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Sub(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_sub(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Mul(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_mul(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Xor(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_xor(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::And(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_and(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Or(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_or(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Shl(a, imm) => {
                if (a as int) < idx && imm < 64u8 {
                    u64_shl(eval_node(nodes, a as int, state, row), imm)
                } else {
                    0u64
                }
            },
            ExprNode::Shr(a, imm) => {
                if (a as int) < idx && imm < 64u8 {
                    u64_shr(eval_node(nodes, a as int, state, row), imm)
                } else {
                    0u64
                }
            },
            ExprNode::Sar(a, imm) => {
                if (a as int) < idx && imm < 64u8 {
                    u64_sar(eval_node(nodes, a as int, state, row), imm)
                } else {
                    0u64
                }
            },
            ExprNode::Eq(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_eq(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Lt(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_lt(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Slt(a, b) => {
                if (a as int) < idx && (b as int) < idx {
                    u64_slt(eval_node(nodes, a as int, state, row), eval_node(nodes, b as int, state, row))
                } else {
                    0u64
                }
            },
            ExprNode::Select(c, t, f) => {
                if (c as int) < idx && (t as int) < idx && (f as int) < idx {
                    u64_select(
                        eval_node(nodes, c as int, state, row),
                        eval_node(nodes, t as int, state, row),
                        eval_node(nodes, f as int, state, row),
                    )
                } else {
                    0u64
                }
            },
        }
    }
}

pub open spec fn node_op_cost(node: ExprNode) -> nat {
    match node {
        ExprNode::Const(_) => 0nat,
        _ => 1nat,
    }
}

pub open spec fn nodes_prefix_cost(nodes: Seq<ExprNode>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0nat
    } else if k <= nodes.len() {
        nodes_prefix_cost(nodes, k - 1) + node_op_cost(nodes[k - 1])
    } else {
        0nat
    }
}

proof fn lemma_nodes_prefix_cost_bound(nodes: Seq<ExprNode>, k: int)
    requires 0 <= k <= nodes.len(),
    ensures nodes_prefix_cost(nodes, k) <= k as nat,
    decreases k,
{
    if k > 0 {
        lemma_nodes_prefix_cost_bound(nodes, k - 1);
    }
}

#[derive(Copy, Clone)]
pub struct BlockIr {
    nodes: [ExprNode; MAX_NODES],
    node_count: usize,
    read_mask: u8,
    write_col: u8,
    domain_id: u8,
    cap_mask: u8,
}

impl BlockIr {
    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        block_args_wf(self.nodes@, self.node_count as int, self.read_mask, self.write_col, self.cap_mask)
    }

    pub closed spec fn nodes_spec(&self) -> Seq<ExprNode> {
        self.nodes@
    }

    pub closed spec fn node_count_spec(&self) -> int {
        self.node_count as int
    }

    pub closed spec fn read_mask_spec(&self) -> u8 {
        self.read_mask
    }

    pub closed spec fn write_col_spec(&self) -> u8 {
        self.write_col
    }

    pub closed spec fn domain_id_spec(&self) -> u8 {
        self.domain_id
    }

    pub closed spec fn cap_mask_spec(&self) -> u8 {
        self.cap_mask
    }

    /// Gate 8 total constructor with COMPLETE `Ok <==> block_args_wf` specification.
    pub fn new(
        nodes: [ExprNode; MAX_NODES],
        node_count: usize,
        read_mask: u8,
        write_col: u8,
        domain_id: u8,
        cap_mask: u8,
    ) -> (res: Result<BlockIr, IrReject>)
        ensures
            res.is_ok() <==> block_args_wf(nodes@, node_count as int, read_mask, write_col, cap_mask),
            match res {
                Ok(b) => {
                    &&& b.nodes_spec() == nodes@
                    &&& b.node_count_spec() == node_count as int
                    &&& b.read_mask_spec() == read_mask
                    &&& b.write_col_spec() == write_col
                    &&& b.domain_id_spec() == domain_id
                    &&& b.cap_mask_spec() == cap_mask
                },
                Err(_) => !block_args_wf(nodes@, node_count as int, read_mask, write_col, cap_mask),
            }
    {
        if node_count == 0 || node_count > MAX_NODES {
            return Err(IrReject::EmptyOrOverflowNodes);
        }
        if (write_col as usize) >= MAX_COLS {
            return Err(IrReject::InvalidWriteCol);
        }
        let wbit: u8 = 1u8 << write_col;
        proof {
            lemma_bit_in_mask_iff_and(read_mask, write_col);
        }
        if (read_mask & wbit) != 0u8 {
            return Err(IrReject::ReadWriteOverlap);
        }
        if ((read_mask | wbit) & !cap_mask) != 0u8 {
            return Err(IrReject::UnauthorizedFootprint);
        }
        let mut i: usize = 0;
        while i < node_count
            invariant
                0 <= i <= node_count <= MAX_NODES,
                nodes@.len() == MAX_NODES,
                forall|j: int| 0 <= j < i ==> node_wf_at(nodes@[j], j, read_mask),
            decreases node_count - i,
        {
            match nodes[i] {
                ExprNode::Const(_) => {},
                ExprNode::ReadCol(c) => {
                    if (c as usize) >= MAX_COLS {
                        proof { assert(!node_wf_at(nodes@[i as int], i as int, read_mask)); }
                        return Err(IrReject::UnauthorizedReadCol);
                    }
                    if ((read_mask >> c) & 1u8) != 1u8 {
                        proof { assert(!node_wf_at(nodes@[i as int], i as int, read_mask)); }
                        return Err(IrReject::UnauthorizedReadCol);
                    }
                },
                ExprNode::Add(a, b)
                | ExprNode::Sub(a, b)
                | ExprNode::Mul(a, b)
                | ExprNode::Xor(a, b)
                | ExprNode::And(a, b)
                | ExprNode::Or(a, b)
                | ExprNode::Eq(a, b)
                | ExprNode::Lt(a, b)
                | ExprNode::Slt(a, b) => {
                    if (a as usize) >= i || (b as usize) >= i {
                        proof { assert(!node_wf_at(nodes@[i as int], i as int, read_mask)); }
                        return Err(IrReject::InvalidNodeRef);
                    }
                },
                ExprNode::Shl(a, imm)
                | ExprNode::Shr(a, imm)
                | ExprNode::Sar(a, imm) => {
                    if (a as usize) >= i {
                        proof { assert(!node_wf_at(nodes@[i as int], i as int, read_mask)); }
                        return Err(IrReject::InvalidNodeRef);
                    }
                    if imm >= 64u8 {
                        proof { assert(!node_wf_at(nodes@[i as int], i as int, read_mask)); }
                        return Err(IrReject::InvalidShiftImm);
                    }
                },
                ExprNode::Select(c, t, f) => {
                    if (c as usize) >= i || (t as usize) >= i || (f as usize) >= i {
                        proof { assert(!node_wf_at(nodes@[i as int], i as int, read_mask)); }
                        return Err(IrReject::InvalidNodeRef);
                    }
                },
            }
            i = i + 1;
        }
        Ok(BlockIr {
            nodes,
            node_count,
            read_mask,
            write_col,
            domain_id,
            cap_mask,
        })
    }

    pub proof fn lemma_block_wf(tracked &self)
        ensures
            block_args_wf(
                self.nodes_spec(),
                self.node_count_spec(),
                self.read_mask_spec(),
                self.write_col_spec(),
                self.cap_mask_spec(),
            ),
    {
        use_type_invariant(self);
    }

    pub fn node_count(&self) -> (out: usize)
        ensures
            out as int == self.node_count_spec(),
            1 <= out <= MAX_NODES,
    {
        proof { use_type_invariant(self); }
        self.node_count
    }

    pub fn read_mask(&self) -> (out: u8)
        ensures out == self.read_mask_spec(),
    {
        proof { use_type_invariant(self); }
        self.read_mask
    }

    pub fn write_col(&self) -> (out: u8)
        ensures
            out == self.write_col_spec(),
            (out as int) < MAX_COLS,
    {
        proof { use_type_invariant(self); }
        self.write_col
    }

    pub fn domain_id(&self) -> (out: u8)
        ensures out == self.domain_id_spec(),
    {
        proof { use_type_invariant(self); }
        self.domain_id
    }

    pub fn cap_mask(&self) -> (out: u8)
        ensures out == self.cap_mask_spec(),
    {
        proof { use_type_invariant(self); }
        self.cap_mask
    }

    pub fn node_at(&self, idx: usize) -> (out: Option<ExprNode>)
        ensures
            idx < self.node_count_spec() ==> out == Some(self.nodes_spec()[idx as int]),
            idx >= self.node_count_spec() ==> out.is_none(),
    {
        proof { use_type_invariant(self); }
        if idx < self.node_count {
            Some(self.nodes[idx])
        } else {
            None
        }
    }
}

pub open spec fn eval_block_cell(
    b: BlockIr,
    state: Seq<Seq<u64>>,
    nrows: int,
    col: int,
    row: int,
) -> u64 {
    if col == b.write_col_spec() as int && 0 <= row < nrows {
        eval_node(b.nodes_spec(), b.node_count_spec() - 1, state, row)
    } else if 0 <= col < state.len() && 0 <= row < state[col].len() {
        state[col][row]
    } else {
        0u64
    }
}

pub open spec fn eval_block_col(
    b: BlockIr,
    state: Seq<Seq<u64>>,
    nrows: int,
    c: int,
) -> Seq<u64> {
    Seq::new(MAX_ROWS as nat, |r: int| eval_block_cell(b, state, nrows, c, r))
}

pub open spec fn eval_block(
    b: BlockIr,
    state: Seq<Seq<u64>>,
    nrows: int,
) -> Seq<Seq<u64>> {
    Seq::new(MAX_COLS as nat, |c: int| eval_block_col(b, state, nrows, c))
}

pub open spec fn block_row_cost(b: BlockIr) -> nat {
    nodes_prefix_cost(b.nodes_spec(), b.node_count_spec())
}

pub open spec fn block_total_work(b: BlockIr, nrows: int) -> nat {
    if nrows <= 0 {
        0nat
    } else {
        (nrows as nat) * block_row_cost(b)
    }
}

#[derive(Copy, Clone)]
pub struct TableState {
    cols: [[u64; MAX_ROWS]; MAX_COLS],
    nrows: usize,
}

impl TableState {
    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        self.nrows <= MAX_ROWS
    }

    pub closed spec fn nrows_spec(&self) -> int {
        self.nrows as int
    }

    pub closed spec fn col_view_spec(&self, c: int) -> Seq<u64> {
        Seq::new(MAX_ROWS as nat, |r: int| self.cols@[c]@[r])
    }

    pub closed spec fn view_spec(&self) -> Seq<Seq<u64>> {
        Seq::new(MAX_COLS as nat, |c: int| self.col_view_spec(c))
    }

    pub proof fn lemma_table_wf(&self)
        requires self.wf(),
        ensures table_wf(self.view_spec(), self.nrows_spec()),
    {}

    pub fn new(nrows: usize) -> (res: Option<TableState>)
        ensures
            nrows <= MAX_ROWS ==> res.is_some(),
            nrows > MAX_ROWS ==> res.is_none(),
            match res {
                Some(t) => {
                    &&& t.nrows_spec() == nrows as int
                    &&& table_wf(t.view_spec(), nrows as int)
                    &&& forall|c: int, r: int|
                        0 <= c < MAX_COLS && 0 <= r < MAX_ROWS ==> t.view_spec()[c][r] == 0u64
                },
                None => true,
            }
    {
        if nrows > MAX_ROWS {
            return None;
        }
        Some(TableState {
            cols: [[0u64; MAX_ROWS]; MAX_COLS],
            nrows,
        })
    }

    pub fn nrows(&self) -> (out: usize)
        ensures
            out as int == self.nrows_spec(),
            out <= MAX_ROWS,
    {
        proof { use_type_invariant(self); }
        self.nrows
    }

    pub fn get(&self, col: usize, row: usize) -> (out: Option<u64>)
        ensures
            col < MAX_COLS && row < MAX_ROWS ==> out == Some(self.view_spec()[col as int][row as int]),
            col >= MAX_COLS || row >= MAX_ROWS ==> out.is_none(),
    {
        proof { use_type_invariant(self); }
        if col < MAX_COLS && row < MAX_ROWS {
            Some(self.cols[col][row])
        } else {
            None
        }
    }

    pub fn set(&mut self, col: usize, row: usize, val: u64) -> (ok: bool)
        ensures
            final(self).nrows_spec() == old(self).nrows_spec(),
            table_wf(final(self).view_spec(), final(self).nrows_spec()),
            ok <==> (col < MAX_COLS && row < MAX_ROWS),
            ok ==> final(self).view_spec()[col as int][row as int] == val,
            forall|c: int, r: int|
                0 <= c < MAX_COLS && 0 <= r < MAX_ROWS && (c != col as int || r != row as int)
                ==> final(self).view_spec()[c][r] == old(self).view_spec()[c][r],
    {
        proof { use_type_invariant(&*self); }
        if col < MAX_COLS && row < MAX_ROWS {
            let mut row_arr = self.cols[col];
            row_arr[row] = val;
            self.cols[col] = row_arr;
            true
        } else {
            false
        }
    }
}

// ============================================================================
// Section 3: Language-Level Theorems (Proved Once for ALL Valid Blocks)
// ============================================================================

pub proof fn lemma_eval_node_depends_only_on_read_mask(
    nodes: Seq<ExprNode>,
    count: int,
    idx: int,
    read_mask: u8,
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    nrows: int,
    row: int,
)
    requires
        block_nodes_wf(nodes, count, read_mask),
        0 <= idx < count,
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        0 <= row < nrows,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(read_mask, c) ==> s1[c][row] == s2[c][row],
    ensures
        eval_node(nodes, idx, s1, row) == eval_node(nodes, idx, s2, row),
    decreases idx,
{
    assert(node_wf_at(nodes[idx], idx, read_mask));
    match nodes[idx] {
        ExprNode::Const(_) => {},
        ExprNode::ReadCol(c) => {
            assert(col_in_mask(read_mask, c as int));
        },
        ExprNode::Add(a, b)
        | ExprNode::Sub(a, b)
        | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b)
        | ExprNode::And(a, b)
        | ExprNode::Or(a, b)
        | ExprNode::Eq(a, b)
        | ExprNode::Lt(a, b)
        | ExprNode::Slt(a, b) => {
            lemma_eval_node_depends_only_on_read_mask(nodes, count, a as int, read_mask, s1, s2, nrows, row);
            lemma_eval_node_depends_only_on_read_mask(nodes, count, b as int, read_mask, s1, s2, nrows, row);
        },
        ExprNode::Shl(a, _)
        | ExprNode::Shr(a, _)
        | ExprNode::Sar(a, _) => {
            lemma_eval_node_depends_only_on_read_mask(nodes, count, a as int, read_mask, s1, s2, nrows, row);
        },
        ExprNode::Select(c, t, f) => {
            lemma_eval_node_depends_only_on_read_mask(nodes, count, c as int, read_mask, s1, s2, nrows, row);
            lemma_eval_node_depends_only_on_read_mask(nodes, count, t as int, read_mask, s1, s2, nrows, row);
            lemma_eval_node_depends_only_on_read_mask(nodes, count, f as int, read_mask, s1, s2, nrows, row);
        },
    }
}

pub proof fn lemma_determinism(
    b: BlockIr,
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    nrows: int,
)
    requires
        b.wf(),
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        table_eq_on_mask(s1, s2, b.read_mask_spec(), nrows),
    ensures
        forall|r: int| 0 <= r < nrows ==>
            eval_block(b, s1, nrows)[b.write_col_spec() as int][r]
            == eval_block(b, s2, nrows)[b.write_col_spec() as int][r],
{
    assert forall|r: int| 0 <= r < nrows implies
        eval_block(b, s1, nrows)[b.write_col_spec() as int][r]
        == eval_block(b, s2, nrows)[b.write_col_spec() as int][r]
    by {
        lemma_eval_node_depends_only_on_read_mask(
            b.nodes_spec(),
            b.node_count_spec(),
            b.node_count_spec() - 1,
            b.read_mask_spec(),
            s1,
            s2,
            nrows,
            r,
        );
    };
}

pub proof fn lemma_confinement_and_frame(
    b: BlockIr,
    s: Seq<Seq<u64>>,
    nrows: int,
)
    requires
        b.wf(),
        table_wf(s, nrows),
    ensures
        table_wf(eval_block(b, s, nrows), nrows),
        forall|c: int| 0 <= c < MAX_COLS && c != b.write_col_spec() as int ==>
            eval_block(b, s, nrows)[c] =~= s[c],
        forall|c: int| 0 <= c < MAX_COLS && !col_in_mask(b.cap_mask_spec(), c) ==>
            eval_block(b, s, nrows)[c] =~= s[c],
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c) ==>
            eval_block(b, s, nrows)[c] =~= s[c],
        forall|r: int| nrows <= r < MAX_ROWS ==>
            eval_block(b, s, nrows)[b.write_col_spec() as int][r] == s[b.write_col_spec() as int][r],
{
    let w = b.write_col_spec() as int;
    let wbit = col_bit_spec(w);
    assert(col_in_mask(b.read_mask_spec() | wbit, w)) by {
        lemma_bit_in_mask_iff_and(wbit, b.write_col_spec());
        let wc = b.write_col_spec();
        assert((wc < 8u8) ==> (((1u8 << wc) & (1u8 << wc)) != 0u8)) by (bit_vector);
        lemma_or_mask_membership(b.read_mask_spec(), wbit, w);
    };
    lemma_mask_subset_implies_col(b.read_mask_spec() | wbit, b.cap_mask_spec(), w);
    assert(col_in_mask(b.cap_mask_spec(), w));
}

pub open spec fn permute_col(
    s: Seq<Seq<u64>>,
    perm: spec_fn(int) -> int,
    nrows: int,
    c: int,
) -> Seq<u64> {
    Seq::new(
        MAX_ROWS as nat,
        |r: int| if 0 <= r < nrows { s[c][perm(r)] } else { s[c][r] },
    )
}

pub open spec fn permute_table(
    s: Seq<Seq<u64>>,
    perm: spec_fn(int) -> int,
    nrows: int,
) -> Seq<Seq<u64>> {
    Seq::new(MAX_COLS as nat, |c: int| permute_col(s, perm, nrows, c))
}

proof fn lemma_eval_node_row_symmetry(
    nodes: Seq<ExprNode>,
    count: int,
    idx: int,
    read_mask: u8,
    s: Seq<Seq<u64>>,
    perm: spec_fn(int) -> int,
    nrows: int,
    row: int,
)
    requires
        block_nodes_wf(nodes, count, read_mask),
        0 <= idx < count,
        table_wf(s, nrows),
        0 <= row < nrows,
        0 <= perm(row) < nrows,
    ensures
        eval_node(nodes, idx, permute_table(s, perm, nrows), row)
        == eval_node(nodes, idx, s, perm(row)),
    decreases idx,
{
    assert(node_wf_at(nodes[idx], idx, read_mask));
    match nodes[idx] {
        ExprNode::Const(_) => {},
        ExprNode::ReadCol(c) => {
            assert((c as int) < MAX_COLS);
        },
        ExprNode::Add(a, b)
        | ExprNode::Sub(a, b)
        | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b)
        | ExprNode::And(a, b)
        | ExprNode::Or(a, b)
        | ExprNode::Eq(a, b)
        | ExprNode::Lt(a, b)
        | ExprNode::Slt(a, b) => {
            lemma_eval_node_row_symmetry(nodes, count, a as int, read_mask, s, perm, nrows, row);
            lemma_eval_node_row_symmetry(nodes, count, b as int, read_mask, s, perm, nrows, row);
        },
        ExprNode::Shl(a, _)
        | ExprNode::Shr(a, _)
        | ExprNode::Sar(a, _) => {
            lemma_eval_node_row_symmetry(nodes, count, a as int, read_mask, s, perm, nrows, row);
        },
        ExprNode::Select(c, t, f) => {
            lemma_eval_node_row_symmetry(nodes, count, c as int, read_mask, s, perm, nrows, row);
            lemma_eval_node_row_symmetry(nodes, count, t as int, read_mask, s, perm, nrows, row);
            lemma_eval_node_row_symmetry(nodes, count, f as int, read_mask, s, perm, nrows, row);
        },
    }
}

pub proof fn lemma_row_permutation_symmetry(
    b: BlockIr,
    s: Seq<Seq<u64>>,
    perm: spec_fn(int) -> int,
    nrows: int,
)
    requires
        b.wf(),
        table_wf(s, nrows),
        forall|r: int| 0 <= r < nrows ==> 0 <= #[trigger] perm(r) < nrows,
    ensures
        eval_block(b, permute_table(s, perm, nrows), nrows)
        =~= permute_table(eval_block(b, s, nrows), perm, nrows),
{
    let lhs = eval_block(b, permute_table(s, perm, nrows), nrows);
    let rhs = permute_table(eval_block(b, s, nrows), perm, nrows);
    assert forall|c: int| 0 <= c < MAX_COLS implies lhs[c] =~= rhs[c] by {
        assert forall|r: int| 0 <= r < MAX_ROWS implies lhs[c][r] == rhs[c][r] by {
            if c == b.write_col_spec() as int && 0 <= r < nrows {
                lemma_eval_node_row_symmetry(
                    b.nodes_spec(),
                    b.node_count_spec(),
                    b.node_count_spec() - 1,
                    b.read_mask_spec(),
                    s,
                    perm,
                    nrows,
                    r,
                );
            }
        };
    };
}

pub proof fn lemma_work_bound(b: BlockIr, nrows: int)
    requires
        b.wf(),
        0 <= nrows <= MAX_ROWS,
    ensures
        block_row_cost(b) <= b.node_count_spec() as nat,
        block_row_cost(b) <= MAX_NODES as nat,
        block_total_work(b, nrows) <= (nrows as nat) * (b.node_count_spec() as nat),
        block_total_work(b, nrows) <= (MAX_ROWS * MAX_NODES) as nat,
{
    lemma_nodes_prefix_cost_bound(b.nodes_spec(), b.node_count_spec());
    let rc = block_row_cost(b);
    let nc = b.node_count_spec() as nat;
    assert((nrows as nat) * rc <= (nrows as nat) * nc) by (nonlinear_arith)
        requires 0 <= nrows <= MAX_ROWS, rc <= nc,
    {}
    assert((nrows as nat) * nc <= (MAX_ROWS * MAX_NODES) as nat) by (nonlinear_arith)
        requires 0 <= nrows <= MAX_ROWS, nc <= MAX_NODES as nat,
    {}
}

// ============================================================================
// Section 4: Verified Reference Interpreter (`interp_block`)
// ============================================================================

pub fn interp_block(b: &BlockIr, table: &mut TableState) -> (ops: u64)
    ensures
        final(table).nrows_spec() == old(table).nrows_spec(),
        table_wf(final(table).view_spec(), final(table).nrows_spec()),
        final(table).view_spec() =~= eval_block(*b, old(table).view_spec(), old(table).nrows_spec()),
        ops as nat == block_total_work(*b, old(table).nrows_spec()),
{
    proof {
        use_type_invariant(b);
        use_type_invariant(&*table);
        lemma_work_bound(*b, table.nrows_spec());
    }
    let ghost init_view = table.view_spec();
    let nrows = table.nrows;
    let wcol = b.write_col as usize;
    let mut out_col = table.cols[wcol];
    let mut total_ops: u64 = 0;

    let mut r: usize = 0;
    while r < nrows
        invariant
            b.wf(),
            table.wf(),
            nrows == table.nrows,
            nrows <= MAX_ROWS,
            0 <= r <= nrows,
            wcol == b.write_col as usize,
            wcol < MAX_COLS,
            table.view_spec() =~= init_view,
            table_wf(init_view, nrows as int),
            block_row_cost(*b) <= MAX_NODES as nat,
            total_ops as nat == (r as nat) * block_row_cost(*b),
            forall|k: int| 0 <= k < r ==>
                out_col@[k] == eval_node(b.nodes_spec(), b.node_count_spec() - 1, init_view, k),
            forall|k: int| r <= k < MAX_ROWS ==>
                out_col@[k] == init_view[wcol as int][k],
        decreases nrows - r,
    {
        let mut vals: [u64; MAX_NODES] = [0u64; MAX_NODES];
        let mut row_ops: u64 = 0;
        let mut i: usize = 0;
        while i < b.node_count
            invariant
                b.wf(),
                table.wf(),
                0 <= r < nrows <= MAX_ROWS,
                0 <= i <= b.node_count <= MAX_NODES,
                table.view_spec() =~= init_view,
                table_wf(init_view, nrows as int),
                row_ops as nat == nodes_prefix_cost(b.nodes_spec(), i as int),
                row_ops as nat <= i as nat,
                forall|j: int| 0 <= j < i ==>
                    vals@[j] == eval_node(b.nodes_spec(), j, init_view, r as int),
            decreases b.node_count - i,
        {
            proof {
                assert(node_wf_at(b.nodes@[i as int], i as int, b.read_mask));
            }
            let (v, cost) = match b.nodes[i] {
                ExprNode::Const(c) => (c, 0u64),
                ExprNode::ReadCol(c) => (table.cols[c as usize][r], 1u64),
                ExprNode::Add(x, y) => (wrapping_add_u64(vals[x as usize], vals[y as usize]), 1u64),
                ExprNode::Sub(x, y) => (wrapping_sub_u64(vals[x as usize], vals[y as usize]), 1u64),
                ExprNode::Mul(x, y) => (wrapping_mul_u64(vals[x as usize], vals[y as usize]), 1u64),
                ExprNode::Xor(x, y) => (vals[x as usize] ^ vals[y as usize], 1u64),
                ExprNode::And(x, y) => (vals[x as usize] & vals[y as usize], 1u64),
                ExprNode::Or(x, y) => (vals[x as usize] | vals[y as usize], 1u64),
                ExprNode::Shl(x, imm) => (wrapping_shl_u64(vals[x as usize], imm), 1u64),
                ExprNode::Shr(x, imm) => (wrapping_shr_u64(vals[x as usize], imm), 1u64),
                ExprNode::Sar(x, imm) => (wrapping_sar_u64(vals[x as usize], imm), 1u64),
                ExprNode::Eq(x, y) => (eq_u64(vals[x as usize], vals[y as usize]), 1u64),
                ExprNode::Lt(x, y) => (lt_u64(vals[x as usize], vals[y as usize]), 1u64),
                ExprNode::Slt(x, y) => (slt_u64(vals[x as usize], vals[y as usize]), 1u64),
                ExprNode::Select(c, t, f) => (select_u64(vals[c as usize], vals[t as usize], vals[f as usize]), 1u64),
            };
            vals[i] = v;
            row_ops = row_ops + cost;
            i = i + 1;
        }
        out_col[r] = vals[b.node_count - 1];
        proof {
            let rc = block_row_cost(*b);
            assert((r as nat + 1nat) * rc == (r as nat) * rc + rc) by (nonlinear_arith);
            assert((r as nat + 1nat) * rc <= (MAX_ROWS * MAX_NODES) as nat) by (nonlinear_arith)
                requires r < nrows <= MAX_ROWS, rc <= MAX_NODES as nat,
            {}
        }
        total_ops = total_ops + row_ops;
        r = r + 1;
    }

    table.cols[wcol] = out_col;
    proof {
        let final_v = table.view_spec();
        let spec_v = eval_block(*b, init_view, nrows as int);
        assert forall|c: int| 0 <= c < MAX_COLS implies final_v[c] =~= spec_v[c] by {
            assert forall|k: int| 0 <= k < MAX_ROWS implies final_v[c][k] == spec_v[c][k] by {
                if c == wcol as int && 0 <= k < nrows as int {
                    assert(out_col@[k] == eval_node(b.nodes_spec(), b.node_count_spec() - 1, init_view, k));
                }
            };
        };
    }
    total_ops
}

// ============================================================================
// Section 5: Verified Constant Folding, Algebraic Simplifier & DCE + Read-Mask Tightening
// ============================================================================

proof fn lemma_eval_node_write_above(
    nodes1: Seq<ExprNode>,
    nodes2: Seq<ExprNode>,
    len: int,
    read_mask: u8,
    idx: int,
    s: Seq<Seq<u64>>,
    row: int,
)
    requires
        0 <= idx < len <= MAX_NODES,
        nodes1.len() == MAX_NODES,
        nodes2.len() == MAX_NODES,
        forall|k: int| 0 <= k < len ==> nodes1[k] == nodes2[k],
        forall|k: int| 0 <= k < len ==> node_wf_at(nodes1[k], k, read_mask),
    ensures
        eval_node(nodes1, idx, s, row) == eval_node(nodes2, idx, s, row),
    decreases idx,
{
    assert(node_wf_at(nodes1[idx], idx, read_mask));
    match nodes1[idx] {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => {},
        ExprNode::Add(a, b)
        | ExprNode::Sub(a, b)
        | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b)
        | ExprNode::And(a, b)
        | ExprNode::Or(a, b)
        | ExprNode::Eq(a, b)
        | ExprNode::Lt(a, b)
        | ExprNode::Slt(a, b) => {
            lemma_eval_node_write_above(nodes1, nodes2, len, read_mask, a as int, s, row);
            lemma_eval_node_write_above(nodes1, nodes2, len, read_mask, b as int, s, row);
        },
        ExprNode::Shl(a, _)
        | ExprNode::Shr(a, _)
        | ExprNode::Sar(a, _) => {
            lemma_eval_node_write_above(nodes1, nodes2, len, read_mask, a as int, s, row);
        },
        ExprNode::Select(c, t, f) => {
            lemma_eval_node_write_above(nodes1, nodes2, len, read_mask, c as int, s, row);
            lemma_eval_node_write_above(nodes1, nodes2, len, read_mask, t as int, s, row);
            lemma_eval_node_write_above(nodes1, nodes2, len, read_mask, f as int, s, row);
        },
    }
}

proof fn lemma_prefix_cost_write_above(
    nodes1: Seq<ExprNode>,
    nodes2: Seq<ExprNode>,
    k: int,
)
    requires
        0 <= k <= MAX_NODES,
        nodes1.len() == MAX_NODES,
        nodes2.len() == MAX_NODES,
        forall|j: int| 0 <= j < k ==> nodes1[j] == nodes2[j],
    ensures
        nodes_prefix_cost(nodes1, k) == nodes_prefix_cost(nodes2, k),
    decreases k,
{
    if k > 0 {
        lemma_prefix_cost_write_above(nodes1, nodes2, k - 1);
    }
}

proof fn lemma_prefix_cost_monotone(nodes: Seq<ExprNode>, k1: int, k2: int)
    requires 0 <= k1 <= k2 <= nodes.len(),
    ensures nodes_prefix_cost(nodes, k1) <= nodes_prefix_cost(nodes, k2),
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_prefix_cost_monotone(nodes, k1, k2 - 1);
    }
}

proof fn lemma_node_wf_mask_monotone(node: ExprNode, idx: int, m1: u8, m2: u8)
    requires
        node_wf_at(node, idx, m1),
        mask_subset(m1, m2),
    ensures
        node_wf_at(node, idx, m2),
{
    match node {
        ExprNode::ReadCol(c) => {
            lemma_mask_subset_implies_col(m1, m2, c as int);
        },
        _ => {},
    }
}

pub open spec fn node_reaches(nodes: Seq<ExprNode>, from: int, target: int) -> bool
    decreases from,
{
    if from < 0 || from >= nodes.len() {
        false
    } else if from == target {
        true
    } else {
        match nodes[from] {
            ExprNode::Const(_) | ExprNode::ReadCol(_) => false,
            ExprNode::Add(x, y)
            | ExprNode::Sub(x, y)
            | ExprNode::Mul(x, y)
            | ExprNode::Xor(x, y)
            | ExprNode::And(x, y)
            | ExprNode::Or(x, y)
            | ExprNode::Eq(x, y)
            | ExprNode::Lt(x, y)
            | ExprNode::Slt(x, y) => {
                ((x as int) < from && node_reaches(nodes, x as int, target))
                || ((y as int) < from && node_reaches(nodes, y as int, target))
            },
            ExprNode::Shl(x, _)
            | ExprNode::Shr(x, _)
            | ExprNode::Sar(x, _) => {
                (x as int) < from && node_reaches(nodes, x as int, target)
            },
            ExprNode::Select(c, t, f) => {
                ((c as int) < from && node_reaches(nodes, c as int, target))
                || ((t as int) < from && node_reaches(nodes, t as int, target))
                || ((f as int) < from && node_reaches(nodes, f as int, target))
            },
        }
    }
}

proof fn lemma_node_reaches_trans(nodes: Seq<ExprNode>, a: int, b: int, c: int)
    requires
        node_reaches(nodes, a, b),
        node_reaches(nodes, b, c),
    ensures
        node_reaches(nodes, a, c),
    decreases a,
{
    if a != b {
        match nodes[a] {
            ExprNode::Const(_) | ExprNode::ReadCol(_) => {},
            ExprNode::Add(x, y)
            | ExprNode::Sub(x, y)
            | ExprNode::Mul(x, y)
            | ExprNode::Xor(x, y)
            | ExprNode::And(x, y)
            | ExprNode::Or(x, y)
            | ExprNode::Eq(x, y)
            | ExprNode::Lt(x, y)
            | ExprNode::Slt(x, y) => {
                if (x as int) < a && node_reaches(nodes, x as int, b) {
                    lemma_node_reaches_trans(nodes, x as int, b, c);
                } else {
                    lemma_node_reaches_trans(nodes, y as int, b, c);
                }
            },
            ExprNode::Shl(x, _)
            | ExprNode::Shr(x, _)
            | ExprNode::Sar(x, _) => {
                lemma_node_reaches_trans(nodes, x as int, b, c);
            },
            ExprNode::Select(cond, t, f) => {
                if (cond as int) < a && node_reaches(nodes, cond as int, b) {
                    lemma_node_reaches_trans(nodes, cond as int, b, c);
                } else if (t as int) < a && node_reaches(nodes, t as int, b) {
                    lemma_node_reaches_trans(nodes, t as int, b, c);
                } else {
                    lemma_node_reaches_trans(nodes, f as int, b, c);
                }
            },
        }
    }
}

#[verifier::opaque]
spec fn read_mask_exact(nodes: Seq<ExprNode>, len: int, mask: u8) -> bool {
    forall|c: int| 0 <= c < MAX_COLS ==> (
        col_in_mask(mask, c)
        <==> exists|q: int| 0 <= q < len && nodes[q] == ExprNode::ReadCol(c as u8)
    )
}

#[verifier::opaque]
spec fn remapped_node_matches(
    orig: Seq<ExprNode>,
    comp: Seq<ExprNode>,
    remap: Seq<u8>,
    live: Seq<bool>,
    p: int,
) -> bool {
    match orig[p] {
        ExprNode::Const(v) => comp[remap[p] as int] == ExprNode::Const(v),
        ExprNode::ReadCol(c) => comp[remap[p] as int] == ExprNode::ReadCol(c),
        ExprNode::Add(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Add(remap[x as int], remap[y as int]),
        ExprNode::Sub(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Sub(remap[x as int], remap[y as int]),
        ExprNode::Mul(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Mul(remap[x as int], remap[y as int]),
        ExprNode::Xor(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Xor(remap[x as int], remap[y as int]),
        ExprNode::And(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::And(remap[x as int], remap[y as int]),
        ExprNode::Or(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Or(remap[x as int], remap[y as int]),
        ExprNode::Shl(x, imm) => (x as int) < p && imm < 64u8 && live[x as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Shl(remap[x as int], imm),
        ExprNode::Shr(x, imm) => (x as int) < p && imm < 64u8 && live[x as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Shr(remap[x as int], imm),
        ExprNode::Sar(x, imm) => (x as int) < p && imm < 64u8 && live[x as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Sar(remap[x as int], imm),
        ExprNode::Eq(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Eq(remap[x as int], remap[y as int]),
        ExprNode::Lt(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Lt(remap[x as int], remap[y as int]),
        ExprNode::Slt(x, y) => (x as int) < p && (y as int) < p && live[x as int] && live[y as int]
            && (remap[x as int] as int) < (remap[p] as int)
            && (remap[y as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Slt(remap[x as int], remap[y as int]),
        ExprNode::Select(c, t, f) => (c as int) < p && (t as int) < p && (f as int) < p
            && live[c as int] && live[t as int] && live[f as int]
            && (remap[c as int] as int) < (remap[p] as int)
            && (remap[t as int] as int) < (remap[p] as int)
            && (remap[f as int] as int) < (remap[p] as int)
            && comp[remap[p] as int] == ExprNode::Select(remap[c as int], remap[t as int], remap[f as int]),
    }
}

proof fn lemma_compact_read_mask_step(
    prev_c: Seq<ExprNode>,
    new_c: Seq<ExprNode>,
    prev_clen: int,
    prev_crm: u8,
    new_crm: u8,
    emitted: ExprNode,
)
    requires
        0 <= prev_clen < MAX_NODES,
        prev_c.len() == MAX_NODES,
        new_c.len() == MAX_NODES,
        forall|q: int| 0 <= q < prev_clen ==> new_c[q] == prev_c[q],
        new_c[prev_clen] == emitted,
        match emitted {
            ExprNode::ReadCol(col) => col < MAX_COLS && new_crm == (prev_crm | (1u8 << col)),
            _ => new_crm == prev_crm,
        },
        read_mask_exact(prev_c, prev_clen, prev_crm),
    ensures
        read_mask_exact(new_c, prev_clen + 1, new_crm),
{
    reveal(read_mask_exact);
    assert forall|c: int| 0 <= c < MAX_COLS implies (
        col_in_mask(new_crm, c)
        <==> exists|q: int| 0 <= q < prev_clen + 1 && new_c[q] == ExprNode::ReadCol(c as u8)
    ) by {
        match emitted {
            ExprNode::ReadCol(col) => {
                lemma_or_mask_membership(prev_crm, 1u8 << col, c);
                lemma_col_bit_membership(col, c);
                if c == col as int {
                    assert(new_c[prev_clen] == ExprNode::ReadCol(c as u8));
                } else {
                    if col_in_mask(prev_crm, c) {
                        let q = choose|q: int| 0 <= q < prev_clen && prev_c[q] == ExprNode::ReadCol(c as u8);
                        assert(new_c[q] == ExprNode::ReadCol(c as u8));
                    }
                    if exists|q: int| 0 <= q < prev_clen + 1 && new_c[q] == ExprNode::ReadCol(c as u8) {
                        let q = choose|q: int| 0 <= q < prev_clen + 1 && new_c[q] == ExprNode::ReadCol(c as u8);
                        assert(q < prev_clen);
                        assert(prev_c[q] == ExprNode::ReadCol(c as u8));
                    }
                }
            },
            _ => {
                if col_in_mask(prev_crm, c) {
                    let q = choose|q: int| 0 <= q < prev_clen && prev_c[q] == ExprNode::ReadCol(c as u8);
                    assert(new_c[q] == ExprNode::ReadCol(c as u8));
                }
                if exists|q: int| 0 <= q < prev_clen + 1 && new_c[q] == ExprNode::ReadCol(c as u8) {
                    let q = choose|q: int| 0 <= q < prev_clen + 1 && new_c[q] == ExprNode::ReadCol(c as u8);
                    assert(q < prev_clen);
                    assert(prev_c[q] == ExprNode::ReadCol(c as u8));
                }
            },
        }
    };
}

proof fn lemma_remapped_node_matches_preserve(
    orig: Seq<ExprNode>,
    prev_c: Seq<ExprNode>,
    new_c: Seq<ExprNode>,
    prev_remap: Seq<u8>,
    new_remap: Seq<u8>,
    live: Seq<bool>,
    prev_clen: int,
    k: int,
    p: int,
)
    requires
        0 <= p < k < orig.len(),
        prev_c.len() == MAX_NODES,
        new_c.len() == MAX_NODES,
        prev_remap.len() == MAX_NODES,
        new_remap.len() == MAX_NODES,
        live.len() == MAX_NODES,
        0 <= prev_clen < MAX_NODES,
        (prev_remap[p] as int) < prev_clen,
        forall|q: int| 0 <= q < prev_clen ==> new_c[q] == prev_c[q],
        forall|j: int| 0 <= j < k ==> new_remap[j] == prev_remap[j],
        remapped_node_matches(orig, prev_c, prev_remap, live, p),
    ensures
        remapped_node_matches(orig, new_c, new_remap, live, p),
{
    reveal(remapped_node_matches);
}

proof fn lemma_remapped_node_matches_cur(
    orig: Seq<ExprNode>,
    new_c: Seq<ExprNode>,
    new_remap: Seq<u8>,
    live: Seq<bool>,
    prev_clen: int,
    k: int,
    emitted: ExprNode,
    read_mask: u8,
)
    requires
        0 <= k < MAX_NODES,
        orig.len() == MAX_NODES,
        new_c.len() == MAX_NODES,
        new_remap.len() == MAX_NODES,
        live.len() == MAX_NODES,
        0 <= prev_clen < MAX_NODES,
        new_c[prev_clen] == emitted,
        (new_remap[k] as int) == prev_clen,
        node_wf_at(orig[k], k, read_mask),
        match orig[k] {
            ExprNode::Const(v) => emitted == ExprNode::Const(v),
            ExprNode::ReadCol(c) => emitted == ExprNode::ReadCol(c),
            ExprNode::Add(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Add(new_remap[x as int], new_remap[y as int]),
            ExprNode::Sub(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Sub(new_remap[x as int], new_remap[y as int]),
            ExprNode::Mul(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Mul(new_remap[x as int], new_remap[y as int]),
            ExprNode::Xor(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Xor(new_remap[x as int], new_remap[y as int]),
            ExprNode::And(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::And(new_remap[x as int], new_remap[y as int]),
            ExprNode::Or(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Or(new_remap[x as int], new_remap[y as int]),
            ExprNode::Shl(x, imm) => live[x as int] && imm < 64u8
                && (new_remap[x as int] as int) < prev_clen
                && emitted == ExprNode::Shl(new_remap[x as int], imm),
            ExprNode::Shr(x, imm) => live[x as int] && imm < 64u8
                && (new_remap[x as int] as int) < prev_clen
                && emitted == ExprNode::Shr(new_remap[x as int], imm),
            ExprNode::Sar(x, imm) => live[x as int] && imm < 64u8
                && (new_remap[x as int] as int) < prev_clen
                && emitted == ExprNode::Sar(new_remap[x as int], imm),
            ExprNode::Eq(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Eq(new_remap[x as int], new_remap[y as int]),
            ExprNode::Lt(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Lt(new_remap[x as int], new_remap[y as int]),
            ExprNode::Slt(x, y) => live[x as int] && live[y as int]
                && (new_remap[x as int] as int) < prev_clen
                && (new_remap[y as int] as int) < prev_clen
                && emitted == ExprNode::Slt(new_remap[x as int], new_remap[y as int]),
            ExprNode::Select(c, t, f) => live[c as int] && live[t as int] && live[f as int]
                && (new_remap[c as int] as int) < prev_clen
                && (new_remap[t as int] as int) < prev_clen
                && (new_remap[f as int] as int) < prev_clen
                && emitted == ExprNode::Select(new_remap[c as int], new_remap[t as int], new_remap[f as int]),
        },
    ensures
        remapped_node_matches(orig, new_c, new_remap, live, k),
{
    reveal(remapped_node_matches);
}

proof fn lemma_node_reaches_remap(
    orig: Seq<ExprNode>,
    comp: Seq<ExprNode>,
    remap: Seq<u8>,
    live: Seq<bool>,
    mid_len: int,
    comp_len: int,
    from: int,
    target: int,
)
    requires
        0 <= mid_len <= orig.len(),
        0 <= comp_len <= comp.len(),
        remap.len() >= mid_len,
        live.len() >= mid_len,
        0 <= from < mid_len,
        live[from],
        node_reaches(orig, from, target),
        forall|p: int| 0 <= p < mid_len && live[p] ==> (remap[p] as int) < comp_len,
        forall|p: int| 0 <= p < mid_len && live[p] ==> remapped_node_matches(orig, comp, remap, live, p),
    ensures
        0 <= target < mid_len && live[target]
        && node_reaches(comp, remap[from] as int, remap[target] as int),
    decreases from,
{
    if from != target {
        assert(remapped_node_matches(orig, comp, remap, live, from));
        reveal(remapped_node_matches);
        match orig[from] {
            ExprNode::Const(_) | ExprNode::ReadCol(_) => {},
            ExprNode::Add(x, y)
            | ExprNode::Sub(x, y)
            | ExprNode::Mul(x, y)
            | ExprNode::Xor(x, y)
            | ExprNode::And(x, y)
            | ExprNode::Or(x, y)
            | ExprNode::Eq(x, y)
            | ExprNode::Lt(x, y)
            | ExprNode::Slt(x, y) => {
                if (x as int) < from && node_reaches(orig, x as int, target) {
                    lemma_node_reaches_remap(orig, comp, remap, live, mid_len, comp_len, x as int, target);
                } else {
                    lemma_node_reaches_remap(orig, comp, remap, live, mid_len, comp_len, y as int, target);
                }
            },
            ExprNode::Shl(x, _)
            | ExprNode::Shr(x, _)
            | ExprNode::Sar(x, _) => {
                lemma_node_reaches_remap(orig, comp, remap, live, mid_len, comp_len, x as int, target);
            },
            ExprNode::Select(c, t, f) => {
                if (c as int) < from && node_reaches(orig, c as int, target) {
                    lemma_node_reaches_remap(orig, comp, remap, live, mid_len, comp_len, c as int, target);
                } else if (t as int) < from && node_reaches(orig, t as int, target) {
                    lemma_node_reaches_remap(orig, comp, remap, live, mid_len, comp_len, t as int, target);
                } else {
                    lemma_node_reaches_remap(orig, comp, remap, live, mid_len, comp_len, f as int, target);
                }
            },
        }
    }
}

/// Single-node Pass-1 folding for original 8 ExprNode ops (Const, ReadCol, Add..Or).
fn opt_fold_orig_step(
    b: &BlockIr,
    i: usize,
    out_nodes: &mut [ExprNode; MAX_NODES],
    out_len: &mut usize,
    remap: &mut [u8; MAX_NODES],
)
    requires
        b.wf(),
        0 <= i < b.node_count_spec(),
        match b.nodes_spec()[i as int] {
            ExprNode::Const(_) | ExprNode::ReadCol(_)
            | ExprNode::Add(_, _) | ExprNode::Sub(_, _) | ExprNode::Mul(_, _)
            | ExprNode::Xor(_, _) | ExprNode::And(_, _) | ExprNode::Or(_, _) => true,
            _ => false,
        },
        0 <= *old(out_len) <= i,
        old(out_nodes)@.len() == MAX_NODES,
        old(remap)@.len() == MAX_NODES,
        forall|k: int| 0 <= k < *old(out_len) ==> node_wf_at(old(out_nodes)@[k], k, b.read_mask_spec()),
        forall|j: int| 0 <= j < i ==> (old(remap)@[j] as int) < *old(out_len),
        forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
            0 <= j < i && table_wf(s, nrows) && 0 <= row < nrows ==>
                eval_node(old(out_nodes)@, old(remap)@[j] as int, s, row)
                == eval_node(b.nodes_spec(), j, s, row),
    ensures
        *old(out_len) <= *final(out_len) <= *old(out_len) + 1,
        final(out_nodes)@.len() == MAX_NODES,
        final(remap)@.len() == MAX_NODES,
        forall|k: int| 0 <= k < *final(out_len) ==> node_wf_at(final(out_nodes)@[k], k, b.read_mask_spec()),
        nodes_prefix_cost(final(out_nodes)@, *final(out_len) as int)
            <= nodes_prefix_cost(old(out_nodes)@, *old(out_len) as int) + node_op_cost(b.nodes_spec()[i as int]),
        forall|j: int| 0 <= j < i + 1 ==> (final(remap)@[j] as int) < *final(out_len),
        forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
            0 <= j < i + 1 && table_wf(s, nrows) && 0 <= row < nrows ==>
                eval_node(final(out_nodes)@, final(remap)@[j] as int, s, row)
                == eval_node(b.nodes_spec(), j, s, row),
{
    proof {
        use_type_invariant(b);
        assert(node_wf_at(b.nodes@[i as int], i as int, b.read_mask));
    }
    let ghost prev_out = out_nodes@;
    let ghost prev_len = *out_len as int;
    let ghost prev_remap = remap@;

    let mut reused: Option<u8> = None;
    let mut new_node: ExprNode = b.nodes[i];

    match b.nodes[i] {
        ExprNode::Const(v) => { new_node = ExprNode::Const(v); },
        ExprNode::ReadCol(c) => { new_node = ExprNode::ReadCol(c); },
        ExprNode::Add(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                (ExprNode::Const(va), ExprNode::Const(vc)) => {
                    new_node = ExprNode::Const(wrapping_add_u64(va, vc));
                },
                (_, ExprNode::Const(0u64)) => { reused = Some(ra); },
                (ExprNode::Const(0u64), _) => { reused = Some(rc); },
                _ => { new_node = ExprNode::Add(ra, rc); },
            }
        },
        ExprNode::Sub(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                new_node = ExprNode::Const(0u64);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(wrapping_sub_u64(va, vc));
                    },
                    (_, ExprNode::Const(0u64)) => { reused = Some(ra); },
                    _ => { new_node = ExprNode::Sub(ra, rc); },
                }
            }
        },
        ExprNode::Mul(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                (ExprNode::Const(va), ExprNode::Const(vc)) => {
                    new_node = ExprNode::Const(wrapping_mul_u64(va, vc));
                },
                (_, ExprNode::Const(0u64)) | (ExprNode::Const(0u64), _) => {
                    new_node = ExprNode::Const(0u64);
                },
                (_, ExprNode::Const(1u64)) => { reused = Some(ra); },
                (ExprNode::Const(1u64), _) => { reused = Some(rc); },
                _ => { new_node = ExprNode::Mul(ra, rc); },
            }
        },
        ExprNode::Xor(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                new_node = ExprNode::Const(0u64);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(va ^ vc);
                    },
                    (_, ExprNode::Const(0u64)) => { reused = Some(ra); },
                    (ExprNode::Const(0u64), _) => { reused = Some(rc); },
                    _ => { new_node = ExprNode::Xor(ra, rc); },
                }
            }
        },
        ExprNode::And(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                reused = Some(ra);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(va & vc);
                    },
                    (_, ExprNode::Const(0u64)) | (ExprNode::Const(0u64), _) => {
                        new_node = ExprNode::Const(0u64);
                    },
                    (_, ExprNode::Const(u64::MAX)) => { reused = Some(ra); },
                    (ExprNode::Const(u64::MAX), _) => { reused = Some(rc); },
                    _ => { new_node = ExprNode::And(ra, rc); },
                }
            }
        },
        ExprNode::Or(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                reused = Some(ra);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(va | vc);
                    },
                    (_, ExprNode::Const(u64::MAX)) | (ExprNode::Const(u64::MAX), _) => {
                        new_node = ExprNode::Const(u64::MAX);
                    },
                    (_, ExprNode::Const(0u64)) => { reused = Some(ra); },
                    (ExprNode::Const(0u64), _) => { reused = Some(rc); },
                    _ => { new_node = ExprNode::Or(ra, rc); },
                }
            }
        },
        _ => {},
    }

    match reused {
        Some(idx_u8) => {
            remap[i] = idx_u8;
            proof {
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(out_nodes@, idx_u8 as int, s, row) == eval_node(b.nodes@, i as int, s, row)
                by {
                    match b.nodes@[i as int] {
                        ExprNode::Add(a, c) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, prev_remap[c as int] as int, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_ring_add_zero(eval_node(b.nodes@, a as int, s, row));
                            lemma_ring_add_zero(eval_node(b.nodes@, c as int, s, row));
                        },
                        ExprNode::Sub(a, c) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, prev_remap[c as int] as int, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_ring_sub_zero(eval_node(b.nodes@, a as int, s, row));
                        },
                        ExprNode::Mul(a, c) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, prev_remap[c as int] as int, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_ring_mul_one(eval_node(b.nodes@, a as int, s, row));
                            lemma_ring_mul_one(eval_node(b.nodes@, c as int, s, row));
                        },
                        ExprNode::Xor(a, c) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, prev_remap[c as int] as int, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_bool_xor_zero(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_xor_zero(eval_node(b.nodes@, c as int, s, row));
                        },
                        ExprNode::And(a, c) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, prev_remap[c as int] as int, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_bool_and_self(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_and_all_ones(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_and_all_ones(eval_node(b.nodes@, c as int, s, row));
                        },
                        ExprNode::Or(a, c) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, prev_remap[c as int] as int, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_bool_or_self(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_or_zero(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_or_zero(eval_node(b.nodes@, c as int, s, row));
                        },
                        _ => {},
                    }
                };
            }
        },
        None => {
            let cur_len = *out_len;
            out_nodes[cur_len] = new_node;
            remap[i] = cur_len as u8;
            *out_len = cur_len + 1;
            proof {
                lemma_prefix_cost_write_above(prev_out, out_nodes@, prev_len);
                assert(nodes_prefix_cost(out_nodes@, *out_len as int)
                    == nodes_prefix_cost(prev_out, prev_len) + node_op_cost(new_node));
                assert(node_op_cost(new_node) <= node_op_cost(b.nodes@[i as int]));
                assert forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                    0 <= j < i && table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(out_nodes@, remap@[j] as int, s, row) == eval_node(b.nodes@, j, s, row)
                by {
                    assert(remap@[j] == prev_remap[j]);
                    lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, prev_remap[j] as int, s, row);
                };
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(out_nodes@, prev_len, s, row) == eval_node(b.nodes@, i as int, s, row)
                by {
                    match b.nodes@[i as int] {
                        ExprNode::Const(_) | ExprNode::ReadCol(_) => {},
                        ExprNode::Add(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                        },
                        ExprNode::Sub(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                            lemma_ring_sub_self(eval_node(b.nodes@, a as int, s, row));
                        },
                        ExprNode::Mul(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                            lemma_ring_mul_zero(eval_node(b.nodes@, a as int, s, row));
                            lemma_ring_mul_zero(eval_node(b.nodes@, c as int, s, row));
                        },
                        ExprNode::Xor(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                            lemma_bool_xor_self(eval_node(b.nodes@, a as int, s, row));
                        },
                        ExprNode::And(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                            lemma_bool_and_zero(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_and_zero(eval_node(b.nodes@, c as int, s, row));
                        },
                        ExprNode::Or(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                            lemma_bool_or_all_ones(eval_node(b.nodes@, a as int, s, row));
                            lemma_bool_or_all_ones(eval_node(b.nodes@, c as int, s, row));
                        },
                        _ => {},
                    }
                };
            }
        },
    }
}

/// Single-node Pass-1 folding for Stage B2 deterministic fixed-point ops (Shl..Select).
fn opt_fold_ext_step(
    b: &BlockIr,
    i: usize,
    out_nodes: &mut [ExprNode; MAX_NODES],
    out_len: &mut usize,
    remap: &mut [u8; MAX_NODES],
)
    requires
        b.wf(),
        0 <= i < b.node_count_spec(),
        match b.nodes_spec()[i as int] {
            ExprNode::Shl(_, _) | ExprNode::Shr(_, _) | ExprNode::Sar(_, _)
            | ExprNode::Eq(_, _) | ExprNode::Lt(_, _) | ExprNode::Slt(_, _)
            | ExprNode::Select(_, _, _) => true,
            _ => false,
        },
        0 <= *old(out_len) <= i,
        old(out_nodes)@.len() == MAX_NODES,
        old(remap)@.len() == MAX_NODES,
        forall|k: int| 0 <= k < *old(out_len) ==> node_wf_at(old(out_nodes)@[k], k, b.read_mask_spec()),
        forall|j: int| 0 <= j < i ==> (old(remap)@[j] as int) < *old(out_len),
        forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
            0 <= j < i && table_wf(s, nrows) && 0 <= row < nrows ==>
                eval_node(old(out_nodes)@, old(remap)@[j] as int, s, row)
                == eval_node(b.nodes_spec(), j, s, row),
    ensures
        *old(out_len) <= *final(out_len) <= *old(out_len) + 1,
        final(out_nodes)@.len() == MAX_NODES,
        final(remap)@.len() == MAX_NODES,
        forall|k: int| 0 <= k < *final(out_len) ==> node_wf_at(final(out_nodes)@[k], k, b.read_mask_spec()),
        nodes_prefix_cost(final(out_nodes)@, *final(out_len) as int)
            <= nodes_prefix_cost(old(out_nodes)@, *old(out_len) as int) + node_op_cost(b.nodes_spec()[i as int]),
        forall|j: int| 0 <= j < i + 1 ==> (final(remap)@[j] as int) < *final(out_len),
        forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
            0 <= j < i + 1 && table_wf(s, nrows) && 0 <= row < nrows ==>
                eval_node(final(out_nodes)@, final(remap)@[j] as int, s, row)
                == eval_node(b.nodes_spec(), j, s, row),
{
    proof {
        use_type_invariant(b);
        assert(node_wf_at(b.nodes@[i as int], i as int, b.read_mask));
    }
    let ghost prev_out = out_nodes@;
    let ghost prev_len = *out_len as int;
    let ghost prev_remap = remap@;

    let mut reused: Option<u8> = None;
    let mut new_node: ExprNode = b.nodes[i];

    match b.nodes[i] {
        ExprNode::Shl(a, imm) => {
            let ra = remap[a as usize];
            if imm == 0u8 {
                reused = Some(ra);
            } else {
                match out_nodes[ra as usize] {
                    ExprNode::Const(va) => {
                        new_node = ExprNode::Const(wrapping_shl_u64(va, imm));
                    },
                    _ => { new_node = ExprNode::Shl(ra, imm); },
                }
            }
        },
        ExprNode::Shr(a, imm) => {
            let ra = remap[a as usize];
            if imm == 0u8 {
                reused = Some(ra);
            } else {
                match out_nodes[ra as usize] {
                    ExprNode::Const(va) => {
                        new_node = ExprNode::Const(wrapping_shr_u64(va, imm));
                    },
                    _ => { new_node = ExprNode::Shr(ra, imm); },
                }
            }
        },
        ExprNode::Sar(a, imm) => {
            let ra = remap[a as usize];
            if imm == 0u8 {
                reused = Some(ra);
            } else {
                match out_nodes[ra as usize] {
                    ExprNode::Const(va) => {
                        new_node = ExprNode::Const(wrapping_sar_u64(va, imm));
                    },
                    _ => { new_node = ExprNode::Sar(ra, imm); },
                }
            }
        },
        ExprNode::Eq(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                new_node = ExprNode::Const(1u64);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(eq_u64(va, vc));
                    },
                    _ => { new_node = ExprNode::Eq(ra, rc); },
                }
            }
        },
        ExprNode::Lt(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                new_node = ExprNode::Const(0u64);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(lt_u64(va, vc));
                    },
                    _ => { new_node = ExprNode::Lt(ra, rc); },
                }
            }
        },
        ExprNode::Slt(a, c) => {
            let ra = remap[a as usize];
            let rc = remap[c as usize];
            if ra == rc {
                new_node = ExprNode::Const(0u64);
            } else {
                match (out_nodes[ra as usize], out_nodes[rc as usize]) {
                    (ExprNode::Const(va), ExprNode::Const(vc)) => {
                        new_node = ExprNode::Const(slt_u64(va, vc));
                    },
                    _ => { new_node = ExprNode::Slt(ra, rc); },
                }
            }
        },
        ExprNode::Select(cond, t, f) => {
            let rc = remap[cond as usize];
            let rt = remap[t as usize];
            let rf = remap[f as usize];
            if rt == rf {
                reused = Some(rt);
            } else {
                match out_nodes[rc as usize] {
                    ExprNode::Const(vc) => {
                        if vc != 0u64 { reused = Some(rt); } else { reused = Some(rf); }
                    },
                    _ => { new_node = ExprNode::Select(rc, rt, rf); },
                }
            }
        },
        _ => {},
    }

    match reused {
        Some(idx_u8) => {
            remap[i] = idx_u8;
            proof {
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(out_nodes@, idx_u8 as int, s, row) == eval_node(b.nodes@, i as int, s, row)
                by {
                    match b.nodes@[i as int] {
                        ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => {
                            assert(eval_node(prev_out, prev_remap[a as int] as int, s, row) == eval_node(b.nodes@, a as int, s, row));
                            lemma_shift_zero(eval_node(b.nodes@, a as int, s, row));
                        },
                        ExprNode::Select(cond, t, f) => {
                            assert(eval_node(prev_out, prev_remap[cond as int] as int, s, row) == eval_node(b.nodes@, cond as int, s, row));
                            assert(eval_node(prev_out, prev_remap[t as int] as int, s, row) == eval_node(b.nodes@, t as int, s, row));
                            assert(eval_node(prev_out, prev_remap[f as int] as int, s, row) == eval_node(b.nodes@, f as int, s, row));
                        },
                        _ => {},
                    }
                };
            }
        },
        None => {
            let cur_len = *out_len;
            out_nodes[cur_len] = new_node;
            remap[i] = cur_len as u8;
            *out_len = cur_len + 1;
            proof {
                lemma_prefix_cost_write_above(prev_out, out_nodes@, prev_len);
                assert(nodes_prefix_cost(out_nodes@, *out_len as int)
                    == nodes_prefix_cost(prev_out, prev_len) + node_op_cost(new_node));
                assert(node_op_cost(new_node) <= node_op_cost(b.nodes@[i as int]));
                assert forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                    0 <= j < i && table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(out_nodes@, remap@[j] as int, s, row) == eval_node(b.nodes@, j, s, row)
                by {
                    assert(remap@[j] == prev_remap[j]);
                    lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, prev_remap[j] as int, s, row);
                };
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(out_nodes@, prev_len, s, row) == eval_node(b.nodes@, i as int, s, row)
                by {
                    match b.nodes@[i as int] {
                        ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => {
                            let ra = prev_remap[a as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                        },
                        ExprNode::Eq(a, c) | ExprNode::Lt(a, c) | ExprNode::Slt(a, c) => {
                            let ra = prev_remap[a as int] as int;
                            let rc = prev_remap[c as int] as int;
                            assert(eval_node(prev_out, ra, s, row) == eval_node(b.nodes@, a as int, s, row));
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, c as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, ra, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                        },
                        ExprNode::Select(cond, t, f) => {
                            let rc = prev_remap[cond as int] as int;
                            let rt = prev_remap[t as int] as int;
                            let rf = prev_remap[f as int] as int;
                            assert(eval_node(prev_out, rc, s, row) == eval_node(b.nodes@, cond as int, s, row));
                            assert(eval_node(prev_out, rt, s, row) == eval_node(b.nodes@, t as int, s, row));
                            assert(eval_node(prev_out, rf, s, row) == eval_node(b.nodes@, f as int, s, row));
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rc, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rt, s, row);
                            lemma_eval_node_write_above(prev_out, out_nodes@, prev_len, b.read_mask, rf, s, row);
                        },
                        _ => {},
                    }
                };
            }
        },
    }
}

fn opt_fold_step(
    b: &BlockIr,
    i: usize,
    out_nodes: &mut [ExprNode; MAX_NODES],
    out_len: &mut usize,
    remap: &mut [u8; MAX_NODES],
)
    requires
        b.wf(),
        0 <= i < b.node_count_spec(),
        0 <= *old(out_len) <= i,
        old(out_nodes)@.len() == MAX_NODES,
        old(remap)@.len() == MAX_NODES,
        forall|k: int| 0 <= k < *old(out_len) ==> node_wf_at(old(out_nodes)@[k], k, b.read_mask_spec()),
        forall|j: int| 0 <= j < i ==> (old(remap)@[j] as int) < *old(out_len),
        forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
            0 <= j < i && table_wf(s, nrows) && 0 <= row < nrows ==>
                eval_node(old(out_nodes)@, old(remap)@[j] as int, s, row)
                == eval_node(b.nodes_spec(), j, s, row),
    ensures
        *old(out_len) <= *final(out_len) <= *old(out_len) + 1,
        final(out_nodes)@.len() == MAX_NODES,
        final(remap)@.len() == MAX_NODES,
        forall|k: int| 0 <= k < *final(out_len) ==> node_wf_at(final(out_nodes)@[k], k, b.read_mask_spec()),
        nodes_prefix_cost(final(out_nodes)@, *final(out_len) as int)
            <= nodes_prefix_cost(old(out_nodes)@, *old(out_len) as int) + node_op_cost(b.nodes_spec()[i as int]),
        forall|j: int| 0 <= j < i + 1 ==> (final(remap)@[j] as int) < *final(out_len),
        forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
            0 <= j < i + 1 && table_wf(s, nrows) && 0 <= row < nrows ==>
                eval_node(final(out_nodes)@, final(remap)@[j] as int, s, row)
                == eval_node(b.nodes_spec(), j, s, row),
{
    match b.nodes[i] {
        ExprNode::Const(_) | ExprNode::ReadCol(_)
        | ExprNode::Add(_, _) | ExprNode::Sub(_, _) | ExprNode::Mul(_, _)
        | ExprNode::Xor(_, _) | ExprNode::And(_, _) | ExprNode::Or(_, _) => {
            opt_fold_orig_step(b, i, out_nodes, out_len, remap);
        },
        _ => {
            opt_fold_ext_step(b, i, out_nodes, out_len, remap);
        },
    }
}

/// Proof helper for Pass 3 compaction eval preservation (keeps optimize_block loop Z3-fast).
proof fn lemma_compact_eval_cur(
    out_nodes: Seq<ExprNode>,
    prev_c: Seq<ExprNode>,
    compact_nodes: Seq<ExprNode>,
    prev_cremap: Seq<u8>,
    live: Seq<bool>,
    prev_clen: int,
    prev_crm: u8,
    compact_read_mask: u8,
    k: int,
    read_mask: u8,
    s: Seq<Seq<u64>>,
    nrows: int,
    row: int,
)
    requires
        0 <= k < MAX_NODES,
        0 <= prev_clen < MAX_NODES,
        out_nodes.len() == MAX_NODES,
        prev_c.len() == MAX_NODES,
        compact_nodes.len() == MAX_NODES,
        prev_cremap.len() == MAX_NODES,
        live.len() == MAX_NODES,
        table_wf(s, nrows),
        0 <= row < nrows,
        node_wf_at(out_nodes[k], k, read_mask),
        forall|p: int| 0 <= p < prev_clen ==> prev_c[p] == compact_nodes[p],
        forall|p: int| 0 <= p < prev_clen ==> node_wf_at(prev_c[p], p, prev_crm),
        forall|p: int| 0 <= p < k && live[p] ==> (prev_cremap[p] as int) < prev_clen,
        forall|p: int| 0 <= p < k && live[p] ==>
            eval_node(prev_c, prev_cremap[p] as int, s, row) == eval_node(out_nodes, p, s, row),
        match out_nodes[k] {
            ExprNode::Const(v) => compact_nodes[prev_clen] == ExprNode::Const(v),
            ExprNode::ReadCol(c) => compact_nodes[prev_clen] == ExprNode::ReadCol(c),
            ExprNode::Add(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Add(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Sub(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Sub(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Mul(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Mul(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Xor(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Xor(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::And(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::And(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Or(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Or(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Shl(x, imm) => live[x as int] && compact_nodes[prev_clen] == ExprNode::Shl(prev_cremap[x as int], imm),
            ExprNode::Shr(x, imm) => live[x as int] && compact_nodes[prev_clen] == ExprNode::Shr(prev_cremap[x as int], imm),
            ExprNode::Sar(x, imm) => live[x as int] && compact_nodes[prev_clen] == ExprNode::Sar(prev_cremap[x as int], imm),
            ExprNode::Eq(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Eq(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Lt(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Lt(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Slt(x, y) => live[x as int] && live[y as int] && compact_nodes[prev_clen] == ExprNode::Slt(prev_cremap[x as int], prev_cremap[y as int]),
            ExprNode::Select(c, t, f) => live[c as int] && live[t as int] && live[f as int]
                && compact_nodes[prev_clen] == ExprNode::Select(prev_cremap[c as int], prev_cremap[t as int], prev_cremap[f as int]),
        },
        mask_subset(prev_crm, compact_read_mask),
    ensures
        eval_node(compact_nodes, prev_clen, s, row) == eval_node(out_nodes, k, s, row),
{
    match out_nodes[k] {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => {},
        ExprNode::Add(x, y)
        | ExprNode::Sub(x, y)
        | ExprNode::Mul(x, y)
        | ExprNode::Xor(x, y)
        | ExprNode::And(x, y)
        | ExprNode::Or(x, y)
        | ExprNode::Eq(x, y)
        | ExprNode::Lt(x, y)
        | ExprNode::Slt(x, y) => {
            let rx = prev_cremap[x as int] as int;
            let ry = prev_cremap[y as int] as int;
            lemma_eval_node_write_above(prev_c, compact_nodes, prev_clen, prev_crm, rx, s, row);
            lemma_eval_node_write_above(prev_c, compact_nodes, prev_clen, prev_crm, ry, s, row);
        },
        ExprNode::Shl(x, _)
        | ExprNode::Shr(x, _)
        | ExprNode::Sar(x, _) => {
            let rx = prev_cremap[x as int] as int;
            lemma_eval_node_write_above(prev_c, compact_nodes, prev_clen, prev_crm, rx, s, row);
        },
        ExprNode::Select(c, t, f) => {
            let rc = prev_cremap[c as int] as int;
            let rt = prev_cremap[t as int] as int;
            let rf = prev_cremap[f as int] as int;
            lemma_eval_node_write_above(prev_c, compact_nodes, prev_clen, prev_crm, rc, s, row);
            lemma_eval_node_write_above(prev_c, compact_nodes, prev_clen, prev_crm, rt, s, row);
            lemma_eval_node_write_above(prev_c, compact_nodes, prev_clen, prev_crm, rf, s, row);
        },
    }
}

/// Gate 8 total verified constant folder, algebraic simplifier, dead-node eliminator (DCE),
/// and read-mask tightener.
/// Proves universally:
///   1. Exact semantic equivalence on EVERY table state `s` and `nrows`.
///   2. Same domain, capability mask, and output column; read mask is a tightened subset.
///   3. Both `node_count` and IR op-count `block_row_cost` (`Const=0, other=1`) never increase;
///      x86 instruction/step monotonicity (`COST-3`) is enforced by `block_emit::optimize_block_x86`.
pub fn optimize_block(b: &BlockIr) -> (opt: BlockIr)
    ensures
        opt.domain_id_spec() == b.domain_id_spec(),
        opt.cap_mask_spec() == b.cap_mask_spec(),
        opt.write_col_spec() == b.write_col_spec(),
        mask_subset(opt.read_mask_spec(), b.read_mask_spec()),
        opt.node_count_spec() <= b.node_count_spec(),
        block_row_cost(opt) <= block_row_cost(*b),
        forall|c: int| 0 <= c < MAX_COLS ==> (
            col_in_mask(opt.read_mask_spec(), c)
            <==> exists|idx: int| 0 <= idx < opt.node_count_spec()
                && opt.nodes_spec()[idx] == ExprNode::ReadCol(c as u8)
        ),
        forall|idx: int| 0 <= idx < opt.node_count_spec() ==>
            #[trigger] node_reaches(opt.nodes_spec(), opt.node_count_spec() - 1, idx),
        forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) ==> eval_block(opt, s, nrows) =~= eval_block(*b, s, nrows),
{
    proof { use_type_invariant(b); }

    // Pass 1: Bottom-up constant folding & ring / Boolean-ring identity reduction.
    let mut out_nodes: [ExprNode; MAX_NODES] = [ExprNode::Const(0); MAX_NODES];
    let mut out_len: usize = 0;
    let mut remap: [u8; MAX_NODES] = [0u8; MAX_NODES];

    let mut i: usize = 0;
    while i < b.node_count
        invariant
            b.wf(),
            0 <= i <= b.node_count <= MAX_NODES,
            0 <= out_len <= i,
            out_nodes@.len() == MAX_NODES,
            remap@.len() == MAX_NODES,
            nodes_prefix_cost(out_nodes@, out_len as int) <= nodes_prefix_cost(b.nodes@, i as int),
            forall|k: int| 0 <= k < out_len ==> node_wf_at(out_nodes@[k], k, b.read_mask),
            forall|j: int| 0 <= j < i ==> (remap@[j] as int) < out_len,
            forall|j: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                0 <= j < i && table_wf(s, nrows) && 0 <= row < nrows ==>
                    eval_node(out_nodes@, remap@[j] as int, s, row)
                    == eval_node(b.nodes@, j, s, row),
        decreases b.node_count - i,
    {
        opt_fold_step(b, i, &mut out_nodes, &mut out_len, &mut remap);
        i = i + 1;
    }

    // Pass 2: Backward liveness marking from root (Dead-Node Elimination).
    let root_idx: usize = remap[b.node_count - 1] as usize;
    let mid_len: usize = root_idx + 1;
    proof {
        lemma_prefix_cost_monotone(out_nodes@, mid_len as int, out_len as int);
    }

    let mut live: [bool; MAX_NODES] = [false; MAX_NODES];
    live[root_idx] = true;
    let mut back: usize = mid_len;
    while back > 0
        invariant
            b.wf(),
            1 <= mid_len <= out_len <= b.node_count <= MAX_NODES,
            root_idx == mid_len - 1,
            0 <= back <= mid_len,
            out_nodes@.len() == MAX_NODES,
            live@.len() == MAX_NODES,
            live@[root_idx as int],
            forall|p: int| 0 <= p < mid_len && live@[p] ==> node_reaches(out_nodes@, root_idx as int, p),
            forall|k: int| 0 <= k < mid_len ==> node_wf_at(out_nodes@[k], k, b.read_mask),
            forall|k: int| back <= k < mid_len && live@[k] ==> match out_nodes@[k] {
                ExprNode::Const(_) | ExprNode::ReadCol(_) => true,
                ExprNode::Add(x, y)
                | ExprNode::Sub(x, y)
                | ExprNode::Mul(x, y)
                | ExprNode::Xor(x, y)
                | ExprNode::And(x, y)
                | ExprNode::Or(x, y)
                | ExprNode::Eq(x, y)
                | ExprNode::Lt(x, y)
                | ExprNode::Slt(x, y) => live@[x as int] && live@[y as int],
                ExprNode::Shl(x, _)
                | ExprNode::Shr(x, _)
                | ExprNode::Sar(x, _) => live@[x as int],
                ExprNode::Select(c, t, f) => live@[c as int] && live@[t as int] && live@[f as int],
            },
        decreases back,
    {
        back = back - 1;
        if live[back] {
            proof { assert(node_wf_at(out_nodes@[back as int], back as int, b.read_mask)); }
            match out_nodes[back] {
                ExprNode::Const(_) | ExprNode::ReadCol(_) => {},
                ExprNode::Add(x, y)
                | ExprNode::Sub(x, y)
                | ExprNode::Mul(x, y)
                | ExprNode::Xor(x, y)
                | ExprNode::And(x, y)
                | ExprNode::Or(x, y)
                | ExprNode::Eq(x, y)
                | ExprNode::Lt(x, y)
                | ExprNode::Slt(x, y) => {
                    live[x as usize] = true;
                    live[y as usize] = true;
                    proof {
                        assert(node_reaches(out_nodes@, root_idx as int, back as int));
                        assert(node_reaches(out_nodes@, x as int, x as int));
                        assert(node_reaches(out_nodes@, y as int, y as int));
                        assert(node_reaches(out_nodes@, back as int, x as int));
                        assert(node_reaches(out_nodes@, back as int, y as int));
                        lemma_node_reaches_trans(out_nodes@, root_idx as int, back as int, x as int);
                        lemma_node_reaches_trans(out_nodes@, root_idx as int, back as int, y as int);
                    }
                },
                ExprNode::Shl(x, _)
                | ExprNode::Shr(x, _)
                | ExprNode::Sar(x, _) => {
                    live[x as usize] = true;
                    proof {
                        assert(node_reaches(out_nodes@, root_idx as int, back as int));
                        assert(node_reaches(out_nodes@, x as int, x as int));
                        assert(node_reaches(out_nodes@, back as int, x as int));
                        lemma_node_reaches_trans(out_nodes@, root_idx as int, back as int, x as int);
                    }
                },
                ExprNode::Select(c, t, f) => {
                    live[c as usize] = true;
                    live[t as usize] = true;
                    live[f as usize] = true;
                    proof {
                        assert(node_reaches(out_nodes@, root_idx as int, back as int));
                        assert(node_reaches(out_nodes@, c as int, c as int));
                        assert(node_reaches(out_nodes@, t as int, t as int));
                        assert(node_reaches(out_nodes@, f as int, f as int));
                        assert(node_reaches(out_nodes@, back as int, c as int));
                        assert(node_reaches(out_nodes@, back as int, t as int));
                        assert(node_reaches(out_nodes@, back as int, f as int));
                        lemma_node_reaches_trans(out_nodes@, root_idx as int, back as int, c as int);
                        lemma_node_reaches_trans(out_nodes@, root_idx as int, back as int, t as int);
                        lemma_node_reaches_trans(out_nodes@, root_idx as int, back as int, f as int);
                    }
                },
            }
        }
    }

    // Pass 3: Forward compaction of live nodes + exact read-mask tightening.
    let mut compact_nodes: [ExprNode; MAX_NODES] = [ExprNode::Const(0); MAX_NODES];
    let mut compact_len: usize = 0;
    let mut compact_remap: [u8; MAX_NODES] = [0u8; MAX_NODES];
    let mut compact_read_mask: u8 = 0u8;
    let ghost mut compact_src: Seq<int> = Seq::empty();

    proof {
        let brm = b.read_mask;
        assert((0u8 & !brm) == 0u8) by (bit_vector);
        assert(read_mask_exact(compact_nodes@, 0, 0u8)) by {
            reveal(read_mask_exact);
            assert forall|c: int| 0 <= c < MAX_COLS implies !col_in_mask(0u8, c) by {
                let cu = c as u8;
                assert((cu < 8u8) ==> (((0u8 >> cu) & 1u8) == 0u8)) by (bit_vector);
            };
        };
    }
    let mut k: usize = 0;
    while k < mid_len
        invariant
            b.wf(),
            1 <= mid_len <= out_len <= b.node_count <= MAX_NODES,
            root_idx == mid_len - 1,
            0 <= k <= mid_len,
            0 <= compact_len <= k,
            k == mid_len ==> (compact_len >= 1 && compact_remap@[root_idx as int] as int == compact_len as int - 1),
            out_nodes@.len() == MAX_NODES,
            compact_nodes@.len() == MAX_NODES,
            compact_remap@.len() == MAX_NODES,
            live@.len() == MAX_NODES,
            live@[root_idx as int],
            forall|p: int| 0 <= p < mid_len && live@[p] ==> node_reaches(out_nodes@, root_idx as int, p),
            mask_subset(compact_read_mask, b.read_mask),
            read_mask_exact(compact_nodes@, compact_len as int, compact_read_mask),
            compact_src.len() == compact_len,
            forall|q: int| 0 <= q < compact_len ==> (
                0 <= #[trigger] compact_src[q] < k
                && live@[compact_src[q]]
                && (compact_remap@[compact_src[q]] as int) == q
            ),
            forall|p: int| 0 <= p < k && live@[p] ==> remapped_node_matches(out_nodes@, compact_nodes@, compact_remap@, live@, p),
            nodes_prefix_cost(compact_nodes@, compact_len as int)
                <= nodes_prefix_cost(out_nodes@, k as int),
            forall|p: int| 0 <= p < mid_len ==> node_wf_at(out_nodes@[p], p, b.read_mask),
            forall|p: int| 0 <= p < mid_len && live@[p] ==> match out_nodes@[p] {
                ExprNode::Const(_) | ExprNode::ReadCol(_) => true,
                ExprNode::Add(x, y)
                | ExprNode::Sub(x, y)
                | ExprNode::Mul(x, y)
                | ExprNode::Xor(x, y)
                | ExprNode::And(x, y)
                | ExprNode::Or(x, y)
                | ExprNode::Eq(x, y)
                | ExprNode::Lt(x, y)
                | ExprNode::Slt(x, y) => live@[x as int] && live@[y as int],
                ExprNode::Shl(x, _)
                | ExprNode::Shr(x, _)
                | ExprNode::Sar(x, _) => live@[x as int],
                ExprNode::Select(c, t, f) => live@[c as int] && live@[t as int] && live@[f as int],
            },
            forall|p: int| 0 <= p < compact_len ==> node_wf_at(compact_nodes@[p], p, compact_read_mask),
            forall|p: int| 0 <= p < k && live@[p] ==> (compact_remap@[p] as int) < compact_len,
            forall|p: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                0 <= p < k && live@[p] && table_wf(s, nrows) && 0 <= row < nrows ==>
                    eval_node(compact_nodes@, compact_remap@[p] as int, s, row)
                    == eval_node(out_nodes@, p, s, row),
        decreases mid_len - k,
    {
        if live[k] {
            let ghost prev_c = compact_nodes@;
            let ghost prev_clen = compact_len as int;
            let ghost prev_crm = compact_read_mask;
            let ghost prev_cremap = compact_remap@;

            proof { assert(node_wf_at(out_nodes@[k as int], k as int, b.read_mask)); }
            let emitted = match out_nodes[k] {
                ExprNode::Const(v) => ExprNode::Const(v),
                ExprNode::ReadCol(c) => {
                    let cbit: u8 = 1u8 << c;
                    compact_read_mask = compact_read_mask | cbit;
                    proof {
                        lemma_set_bit_preserves_subset(prev_crm, b.read_mask, c);
                    }
                    ExprNode::ReadCol(c)
                },
                ExprNode::Add(x, y) => ExprNode::Add(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Sub(x, y) => ExprNode::Sub(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Mul(x, y) => ExprNode::Mul(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Xor(x, y) => ExprNode::Xor(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::And(x, y) => ExprNode::And(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Or(x, y) => ExprNode::Or(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Shl(x, imm) => ExprNode::Shl(compact_remap[x as usize], imm),
                ExprNode::Shr(x, imm) => ExprNode::Shr(compact_remap[x as usize], imm),
                ExprNode::Sar(x, imm) => ExprNode::Sar(compact_remap[x as usize], imm),
                ExprNode::Eq(x, y) => ExprNode::Eq(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Lt(x, y) => ExprNode::Lt(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Slt(x, y) => ExprNode::Slt(compact_remap[x as usize], compact_remap[y as usize]),
                ExprNode::Select(c, t, f) => ExprNode::Select(
                    compact_remap[c as usize],
                    compact_remap[t as usize],
                    compact_remap[f as usize],
                ),
            };
            compact_nodes[compact_len] = emitted;
            compact_remap[k] = compact_len as u8;
            proof { compact_src = compact_src.push(k as int); }
            compact_len = compact_len + 1;
            proof {
                assert(mask_subset(prev_crm, compact_read_mask)) by {
                    let crm = compact_read_mask;
                    match out_nodes@[k as int] {
                        ExprNode::ReadCol(c) => {
                            assert((prev_crm & !(prev_crm | (1u8 << c))) == 0u8) by (bit_vector);
                        },
                        _ => {
                            assert((prev_crm & !prev_crm) == 0u8) by (bit_vector);
                        },
                    }
                };
                assert forall|p: int| 0 <= p < prev_clen implies node_wf_at(compact_nodes@[p], p, compact_read_mask) by {
                    lemma_node_wf_mask_monotone(prev_c[p], p, prev_crm, compact_read_mask);
                };
                lemma_compact_read_mask_step(prev_c, compact_nodes@, prev_clen, prev_crm, compact_read_mask, emitted);
                assert forall|p: int| 0 <= p < k + 1 && live@[p] implies
                    remapped_node_matches(out_nodes@, compact_nodes@, compact_remap@, live@, p)
                by {
                    if p < k {
                        lemma_remapped_node_matches_preserve(
                            out_nodes@, prev_c, compact_nodes@, prev_cremap, compact_remap@, live@, prev_clen, k as int, p,
                        );
                    } else {
                        lemma_remapped_node_matches_cur(
                            out_nodes@, compact_nodes@, compact_remap@, live@, prev_clen, k as int, emitted, b.read_mask,
                        );
                    }
                };

                lemma_prefix_cost_write_above(prev_c, compact_nodes@, prev_clen);
                assert(node_op_cost(emitted) == node_op_cost(out_nodes@[k as int]));
                assert forall|p: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                    0 <= p < k && live@[p] && table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(compact_nodes@, compact_remap@[p] as int, s, row)
                    == eval_node(out_nodes@, p, s, row)
                by {
                    assert(compact_remap@[p] == prev_cremap[p]);
                    lemma_eval_node_write_above(prev_c, compact_nodes@, prev_clen, prev_crm, prev_cremap[p] as int, s, row);
                };
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(compact_nodes@, prev_clen, s, row)
                    == eval_node(out_nodes@, k as int, s, row)
                by {
                    lemma_compact_eval_cur(
                        out_nodes@, prev_c, compact_nodes@, prev_cremap, live@,
                        prev_clen, prev_crm, compact_read_mask, k as int, b.read_mask,
                        s, nrows, row,
                    );
                };
            }
        }
        k = k + 1;
    }

    proof {
        assert(compact_len >= 1);
        assert(compact_remap@[root_idx as int] as int == compact_len as int - 1);
        // Tightened read_mask stays disjoint from write_col and inside cap_mask:
        assert(!col_in_mask(compact_read_mask, b.write_col as int)) by {
            if col_in_mask(compact_read_mask, b.write_col as int) {
                lemma_mask_subset_implies_col(compact_read_mask, b.read_mask, b.write_col as int);
            }
        };
        lemma_subset_trans_or_wbit(compact_read_mask, b.read_mask, col_bit_spec(b.write_col as int), b.cap_mask);
        reveal(read_mask_exact);
        assert forall|q: int| 0 <= q < compact_len implies
            #[trigger] node_reaches(compact_nodes@, compact_len as int - 1, q)
        by {
            let p = compact_src[q];
            lemma_node_reaches_remap(
                out_nodes@,
                compact_nodes@,
                compact_remap@,
                live@,
                mid_len as int,
                compact_len as int,
                root_idx as int,
                p,
            );
        };
    }

    let opt = BlockIr {
        nodes: compact_nodes,
        node_count: compact_len,
        read_mask: compact_read_mask,
        write_col: b.write_col,
        domain_id: b.domain_id,
        cap_mask: b.cap_mask,
    };

    proof {
        assert forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) implies eval_block(opt, s, nrows) =~= eval_block(*b, s, nrows)
        by {
            let lhs = eval_block(opt, s, nrows);
            let rhs = eval_block(*b, s, nrows);
            assert forall|c: int| 0 <= c < MAX_COLS implies lhs[c] =~= rhs[c] by {
                assert forall|r: int| 0 <= r < MAX_ROWS implies lhs[c][r] == rhs[c][r] by {
                    if c == b.write_col_spec() as int && 0 <= r < nrows {
                        assert(eval_node(compact_nodes@, compact_len as int - 1, s, r)
                            == eval_node(out_nodes@, root_idx as int, s, r));
                        assert(eval_node(out_nodes@, root_idx as int, s, r)
                            == eval_node(b.nodes@, b.node_count as int - 1, s, r));
                    }
                };
            };
        };
    }

    opt
}

// ============================================================================
// Section 6: Beat-Derived Observer View & Verified Cross-Block Fusion
// ============================================================================

/// Derives `SystemContext` directly from the beat's actual block slice (NOT chosen by the optimizer!).
/// Proves `other_readers_mask` contains column `c` iff some other block `k != a_idx, b_idx` reads `c`.
pub fn derive_system_context(
    blocks: &[BlockIr],
    a_idx: usize,
    b_idx: usize,
    exported_mask: u8,
    pre_mask: u8,
) -> (ctx: SystemContext)
    ensures
        ctx.exported_mask == exported_mask,
        ctx.pre_mask == pre_mask,
        forall|k: int| 0 <= k < blocks@.len() ==> blocks@[k].wf(),
        forall|c: int| 0 <= c < MAX_COLS ==> (
            col_in_mask(ctx.other_readers_mask, c)
            <==> exists|k: int| 0 <= k < blocks@.len()
                && k != a_idx as int
                && k != b_idx as int
                && col_in_mask(blocks@[k].read_mask_spec(), c)
        ),
{
    let mut other_readers: u8 = 0u8;
    proof {
        assert forall|c: int| 0 <= c < MAX_COLS implies !col_in_mask(0u8, c) by {
            let cu = c as u8;
            assert((cu < 8u8) ==> (((0u8 >> cu) & 1u8) == 0u8)) by (bit_vector);
        };
    }
    let mut i: usize = 0;
    while i < blocks.len()
        invariant
            0 <= i <= blocks@.len(),
            forall|k: int| 0 <= k < i ==> blocks@[k].wf(),
            forall|c: int| 0 <= c < MAX_COLS ==> (
                col_in_mask(other_readers, c)
                <==> exists|k: int| 0 <= k < i
                    && k != a_idx as int
                    && k != b_idx as int
                    && col_in_mask(blocks@[k].read_mask_spec(), c)
            ),
        decreases blocks.len() - i,
    {
        let bi = &blocks[i];
        proof { use_type_invariant(bi); }
        if i != a_idx && i != b_idx {
            let prev = other_readers;
            let rm = blocks[i].read_mask();
            other_readers = prev | rm;
            proof {
                assert forall|c: int| 0 <= c < MAX_COLS implies (
                    col_in_mask(other_readers, c)
                    <==> exists|k: int| 0 <= k < i + 1
                        && k != a_idx as int
                        && k != b_idx as int
                        && col_in_mask(blocks@[k].read_mask_spec(), c)
                ) by {
                    lemma_or_mask_membership(prev, rm, c);
                    if col_in_mask(other_readers, c) {
                        if col_in_mask(rm, c) {
                            let kw: int = i as int;
                            assert(0 <= kw < i + 1 && kw != a_idx as int && kw != b_idx as int && col_in_mask(blocks@[kw].read_mask_spec(), c));
                        }
                    } else {
                        assert(!col_in_mask(prev, c));
                        assert(!col_in_mask(rm, c));
                    }
                };
            }
        }
        i = i + 1;
    }
    SystemContext {
        exported_mask,
        pre_mask,
        other_readers_mask: other_readers,
    }
}

pub open spec fn observe_col(
    state: Seq<Seq<u64>>,
    view_mask: u8,
    nrows: int,
    c: int,
) -> Seq<u64> {
    Seq::new(
        MAX_ROWS as nat,
        |r: int| if col_in_mask(view_mask, c) && 0 <= r < nrows { state[c][r] } else { 0u64 },
    )
}

pub open spec fn observe_view(
    state: Seq<Seq<u64>>,
    view_mask: u8,
    nrows: int,
) -> Seq<Seq<u64>> {
    Seq::new(MAX_COLS as nat, |c: int| observe_col(state, view_mask, nrows, c))
}

pub open spec fn contract_refines(fused: BlockIr, a: BlockIr, b: BlockIr) -> bool {
    &&& fused.domain_id_spec() == a.domain_id_spec()
    &&& a.domain_id_spec() == b.domain_id_spec()
    &&& fused.cap_mask_spec() == a.cap_mask_spec()
    &&& a.cap_mask_spec() == b.cap_mask_spec()
    &&& fused.write_col_spec() == b.write_col_spec()
    &&& mask_subset(
            fused.read_mask_spec(),
            a.read_mask_spec() | (b.read_mask_spec() & !col_bit_spec(a.write_col_spec() as int)),
        )
    &&& fused.node_count_spec() <= a.node_count_spec() + b.node_count_spec()
    &&& fused.node_count_spec() <= MAX_NODES
    &&& block_row_cost(fused) <= block_row_cost(a) + block_row_cost(b)
}

pub open spec fn fusion_legal(a: BlockIr, b: BlockIr, ctx: SystemContext) -> bool {
    &&& a.domain_id_spec() == b.domain_id_spec()
    &&& a.cap_mask_spec() == b.cap_mask_spec()
    &&& col_in_mask(b.read_mask_spec(), a.write_col_spec() as int)
    &&& !col_in_mask(derived_observer_view(ctx), a.write_col_spec() as int)
    &&& a.write_col_spec() != b.write_col_spec()
    &&& !col_in_mask(a.read_mask_spec(), b.write_col_spec() as int)
    &&& a.node_count_spec() + b.node_count_spec() <= MAX_NODES
}

/// Gate 8 total verified cross-block fuser with COMPLETE `Ok <==> fusion_legal` spec:
///   - Rejects every illegal case with exact precedence (`DomainMismatch`, `CapMismatch`,
///     `WriteColCollision`, `NotDataDependent`, `IntermediateObserved`, `SelfCycleReadWrite`,
///     `NodeCapacityExceeded`).
///   - When legal, ALWAYS succeeds (`res.is_ok()`) and proves BOTH:
///       1. Unconditional column-by-column bit-exact equivalence on EVERY column `c != a.write_col`
///          (including `b.write_col`, regardless of `ctx`!).
///       2. System-derived observational equivalence on `derived_observer_view(ctx)`.
///       3. `contract_refines(fused, *a, *b)`.
proof fn lemma_fuse_eval_cur(
    a: BlockIr,
    b: BlockIr,
    prev_nodes: Seq<ExprNode>,
    nodes: Seq<ExprNode>,
    prev_remap: Seq<u8>,
    prev_len: int,
    fused_read_mask: u8,
    j: int,
    other: ExprNode,
    emitted: ExprNode,
    s: Seq<Seq<u64>>,
    nrows: int,
    row: int,
)
    requires
        a.wf(),
        b.wf(),
        0 <= j < b.node_count_spec(),
        0 <= prev_len < MAX_NODES,
        prev_nodes.len() == MAX_NODES,
        nodes.len() == MAX_NODES,
        prev_remap.len() == MAX_NODES,
        table_wf(s, nrows),
        0 <= row < nrows,
        other == b.nodes_spec()[j],
        node_wf_at(other, j, b.read_mask_spec()),
        nodes[prev_len] == emitted,
        forall|k: int| 0 <= k < prev_len ==> nodes[k] == prev_nodes[k],
        forall|k: int| 0 <= k < prev_len ==> node_wf_at(prev_nodes[k], k, fused_read_mask),
        forall|k: int| 0 <= k < j ==> (prev_remap[k] as int) < prev_len,
        forall|k: int| 0 <= k < j ==>
            eval_node(prev_nodes, prev_remap[k] as int, s, row)
            == eval_node(b.nodes_spec(), k, eval_block(a, s, nrows), row),
        match other {
            ExprNode::Const(v) => emitted == ExprNode::Const(v),
            ExprNode::ReadCol(c) => c != a.write_col_spec() && emitted == ExprNode::ReadCol(c),
            ExprNode::Add(x, y) => emitted == ExprNode::Add(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Sub(x, y) => emitted == ExprNode::Sub(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Mul(x, y) => emitted == ExprNode::Mul(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Xor(x, y) => emitted == ExprNode::Xor(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::And(x, y) => emitted == ExprNode::And(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Or(x, y) => emitted == ExprNode::Or(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Shl(x, imm) => emitted == ExprNode::Shl(prev_remap[x as int], imm),
            ExprNode::Shr(x, imm) => emitted == ExprNode::Shr(prev_remap[x as int], imm),
            ExprNode::Sar(x, imm) => emitted == ExprNode::Sar(prev_remap[x as int], imm),
            ExprNode::Eq(x, y) => emitted == ExprNode::Eq(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Lt(x, y) => emitted == ExprNode::Lt(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Slt(x, y) => emitted == ExprNode::Slt(prev_remap[x as int], prev_remap[y as int]),
            ExprNode::Select(c, t, f) => emitted == ExprNode::Select(prev_remap[c as int], prev_remap[t as int], prev_remap[f as int]),
        },
    ensures
        eval_node(nodes, prev_len, s, row) == eval_node(b.nodes_spec(), j, eval_block(a, s, nrows), row),
{
    let mid = eval_block(a, s, nrows);
    lemma_confinement_and_frame(a, s, nrows);
    match other {
        ExprNode::Const(_) => {},
        ExprNode::ReadCol(c) => {
            assert(c != a.write_col_spec());
            assert(mid[c as int][row] == s[c as int][row]);
        },
        ExprNode::Add(x, y)
        | ExprNode::Sub(x, y)
        | ExprNode::Mul(x, y)
        | ExprNode::Xor(x, y)
        | ExprNode::And(x, y)
        | ExprNode::Or(x, y)
        | ExprNode::Eq(x, y)
        | ExprNode::Lt(x, y)
        | ExprNode::Slt(x, y) => {
            let rx = prev_remap[x as int] as int;
            let ry = prev_remap[y as int] as int;
            assert(eval_node(prev_nodes, rx, s, row) == eval_node(b.nodes_spec(), x as int, mid, row));
            assert(eval_node(prev_nodes, ry, s, row) == eval_node(b.nodes_spec(), y as int, mid, row));
            lemma_eval_node_write_above(prev_nodes, nodes, prev_len, fused_read_mask, rx, s, row);
            lemma_eval_node_write_above(prev_nodes, nodes, prev_len, fused_read_mask, ry, s, row);
        },
        ExprNode::Shl(x, _)
        | ExprNode::Shr(x, _)
        | ExprNode::Sar(x, _) => {
            let rx = prev_remap[x as int] as int;
            assert(eval_node(prev_nodes, rx, s, row) == eval_node(b.nodes_spec(), x as int, mid, row));
            lemma_eval_node_write_above(prev_nodes, nodes, prev_len, fused_read_mask, rx, s, row);
        },
        ExprNode::Select(c, t, f) => {
            let rc = prev_remap[c as int] as int;
            let rt = prev_remap[t as int] as int;
            let rf = prev_remap[f as int] as int;
            assert(eval_node(prev_nodes, rc, s, row) == eval_node(b.nodes_spec(), c as int, mid, row));
            assert(eval_node(prev_nodes, rt, s, row) == eval_node(b.nodes_spec(), t as int, mid, row));
            assert(eval_node(prev_nodes, rf, s, row) == eval_node(b.nodes_spec(), f as int, mid, row));
            lemma_eval_node_write_above(prev_nodes, nodes, prev_len, fused_read_mask, rc, s, row);
            lemma_eval_node_write_above(prev_nodes, nodes, prev_len, fused_read_mask, rt, s, row);
            lemma_eval_node_write_above(prev_nodes, nodes, prev_len, fused_read_mask, rf, s, row);
        },
    }
}

pub open spec fn spec_remap_node(node: ExprNode, remap: Seq<u8>) -> ExprNode {
    match node {
        ExprNode::Const(v) => ExprNode::Const(v),
        ExprNode::ReadCol(c) => ExprNode::ReadCol(c),
        ExprNode::Add(x, y) => ExprNode::Add(remap[x as int], remap[y as int]),
        ExprNode::Sub(x, y) => ExprNode::Sub(remap[x as int], remap[y as int]),
        ExprNode::Mul(x, y) => ExprNode::Mul(remap[x as int], remap[y as int]),
        ExprNode::Xor(x, y) => ExprNode::Xor(remap[x as int], remap[y as int]),
        ExprNode::And(x, y) => ExprNode::And(remap[x as int], remap[y as int]),
        ExprNode::Or(x, y) => ExprNode::Or(remap[x as int], remap[y as int]),
        ExprNode::Shl(x, imm) => ExprNode::Shl(remap[x as int], imm),
        ExprNode::Shr(x, imm) => ExprNode::Shr(remap[x as int], imm),
        ExprNode::Sar(x, imm) => ExprNode::Sar(remap[x as int], imm),
        ExprNode::Eq(x, y) => ExprNode::Eq(remap[x as int], remap[y as int]),
        ExprNode::Lt(x, y) => ExprNode::Lt(remap[x as int], remap[y as int]),
        ExprNode::Slt(x, y) => ExprNode::Slt(remap[x as int], remap[y as int]),
        ExprNode::Select(c, t, f) => ExprNode::Select(remap[c as int], remap[t as int], remap[f as int]),
    }
}

fn remap_node_exec(
    node: ExprNode,
    remap: &[u8; MAX_NODES],
    j: usize,
    b_read_mask: u8,
    fused_read_mask: u8,
    mid_col: u8,
    out_len: usize,
) -> (emitted: ExprNode)
    requires
        j < MAX_NODES,
        out_len < MAX_NODES,
        node_wf_at(node, j as int, b_read_mask),
        match node { ExprNode::ReadCol(c) => c != mid_col, _ => true },
        forall|k: int| 0 <= k < j as int ==> (remap@[k] as int) < out_len as int,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b_read_mask, c) && c != (mid_col as int)
            ==> col_in_mask(fused_read_mask, c),
    ensures
        emitted == spec_remap_node(node, remap@),
        node_wf_at(emitted, out_len as int, fused_read_mask),
        node_op_cost(emitted) == node_op_cost(node),
{
    match node {
        ExprNode::Const(v) => ExprNode::Const(v),
        ExprNode::ReadCol(c) => ExprNode::ReadCol(c),
        ExprNode::Add(x, y) => ExprNode::Add(remap[x as usize], remap[y as usize]),
        ExprNode::Sub(x, y) => ExprNode::Sub(remap[x as usize], remap[y as usize]),
        ExprNode::Mul(x, y) => ExprNode::Mul(remap[x as usize], remap[y as usize]),
        ExprNode::Xor(x, y) => ExprNode::Xor(remap[x as usize], remap[y as usize]),
        ExprNode::And(x, y) => ExprNode::And(remap[x as usize], remap[y as usize]),
        ExprNode::Or(x, y) => ExprNode::Or(remap[x as usize], remap[y as usize]),
        ExprNode::Shl(x, imm) => ExprNode::Shl(remap[x as usize], imm),
        ExprNode::Shr(x, imm) => ExprNode::Shr(remap[x as usize], imm),
        ExprNode::Sar(x, imm) => ExprNode::Sar(remap[x as usize], imm),
        ExprNode::Eq(x, y) => ExprNode::Eq(remap[x as usize], remap[y as usize]),
        ExprNode::Lt(x, y) => ExprNode::Lt(remap[x as usize], remap[y as usize]),
        ExprNode::Slt(x, y) => ExprNode::Slt(remap[x as usize], remap[y as usize]),
        ExprNode::Select(c, t, f) => ExprNode::Select(
            remap[c as usize],
            remap[t as usize],
            remap[f as usize],
        ),
    }
}

pub fn fuse_blocks(
    a: &BlockIr,
    b: &BlockIr,
    ctx: SystemContext,
) -> (res: Result<BlockIr, FusionReject>)
    ensures
        res.is_ok() <==> fusion_legal(*a, *b, ctx),
        a.domain_id_spec() != b.domain_id_spec() ==> res == Err(FusionReject::DomainMismatch),
        a.domain_id_spec() == b.domain_id_spec() && a.cap_mask_spec() != b.cap_mask_spec()
            ==> res == Err(FusionReject::CapMismatch),
        a.domain_id_spec() == b.domain_id_spec()
            && a.cap_mask_spec() == b.cap_mask_spec()
            && a.write_col_spec() == b.write_col_spec()
            ==> res == Err(FusionReject::WriteColCollision),
        a.domain_id_spec() == b.domain_id_spec()
            && a.cap_mask_spec() == b.cap_mask_spec()
            && a.write_col_spec() != b.write_col_spec()
            && !col_in_mask(b.read_mask_spec(), a.write_col_spec() as int)
            ==> res == Err(FusionReject::NotDataDependent),
        a.domain_id_spec() == b.domain_id_spec()
            && a.cap_mask_spec() == b.cap_mask_spec()
            && a.write_col_spec() != b.write_col_spec()
            && col_in_mask(b.read_mask_spec(), a.write_col_spec() as int)
            && col_in_mask(derived_observer_view(ctx), a.write_col_spec() as int)
            ==> res == Err(FusionReject::IntermediateObserved),
        match res {
            Ok(fused) => {
                &&& contract_refines(fused, *a, *b)
                &&& !col_in_mask(derived_observer_view(ctx), a.write_col_spec() as int)
                &&& forall|s: Seq<Seq<u64>>, nrows: int, c: int|
                    table_wf(s, nrows) && 0 <= c < MAX_COLS && c != a.write_col_spec() as int ==>
                        eval_block(fused, s, nrows)[c]
                        =~= eval_block(*b, eval_block(*a, s, nrows), nrows)[c]
                &&& forall|s: Seq<Seq<u64>>, nrows: int|
                    table_wf(s, nrows) ==>
                        observe_view(
                            eval_block(fused, s, nrows),
                            derived_observer_view(ctx),
                            nrows,
                        )
                        =~= observe_view(
                            eval_block(*b, eval_block(*a, s, nrows), nrows),
                            derived_observer_view(ctx),
                            nrows,
                        )
            },
            Err(_) => !fusion_legal(*a, *b, ctx),
        }
{
    proof {
        use_type_invariant(a);
        use_type_invariant(b);
    }

    if a.domain_id != b.domain_id {
        return Err(FusionReject::DomainMismatch);
    }
    if a.cap_mask != b.cap_mask {
        return Err(FusionReject::CapMismatch);
    }
    if a.write_col == b.write_col {
        return Err(FusionReject::WriteColCollision);
    }
    if ((b.read_mask >> a.write_col) & 1u8) != 1u8 {
        return Err(FusionReject::NotDataDependent);
    }
    let view_mask: u8 = ctx.exported_mask | ctx.pre_mask | ctx.other_readers_mask;
    if ((view_mask >> a.write_col) & 1u8) == 1u8 {
        return Err(FusionReject::IntermediateObserved);
    }
    if ((a.read_mask >> b.write_col) & 1u8) == 1u8 {
        return Err(FusionReject::SelfCycleReadWrite);
    }
    if a.node_count > MAX_NODES - b.node_count {
        return Err(FusionReject::NodeCapacityExceeded);
    }

    let mid_col: u8 = a.write_col;
    let mid_bit: u8 = 1u8 << mid_col;
    let fused_read_mask: u8 = a.read_mask | (b.read_mask & !mid_bit);
    let fused_wcol: u8 = b.write_col;

    proof {
        lemma_or_mask_membership(a.read_mask, b.read_mask & !mid_bit, fused_wcol as int);
        lemma_clear_bit_membership(b.read_mask, mid_col, fused_wcol as int);
        assert(!col_in_mask(fused_read_mask, fused_wcol as int));

        let a_rm = a.read_mask;
        let b_rm = b.read_mask;
        let cap = a.cap_mask;
        let a_wb = col_bit_spec(a.write_col as int);
        let b_wb = col_bit_spec(b.write_col as int);
        assert(
            (((a_rm | a_wb) & !cap) == 0u8 && ((b_rm | b_wb) & !cap) == 0u8)
            ==> ((((a_rm | (b_rm & !a_wb)) | b_wb) & !cap) == 0u8)
        ) by (bit_vector);
        assert(((fused_read_mask & !fused_read_mask) == 0u8)) by (bit_vector);
    }

    let mut nodes: [ExprNode; MAX_NODES] = [ExprNode::Const(0); MAX_NODES];
    let mut b_remap: [u8; MAX_NODES] = [0u8; MAX_NODES];
    let a_cnt: usize = a.node_count;
    let a_root: u8 = (a_cnt - 1) as u8;

    let mut i: usize = 0;
    while i < a_cnt
        invariant
            a.wf(),
            b.wf(),
            0 <= i <= a_cnt == a.node_count,
            a_cnt + b.node_count <= MAX_NODES,
            nodes@.len() == MAX_NODES,
            fused_read_mask == (a.read_mask | (b.read_mask & !mid_bit)),
            mid_bit == (1u8 << a.write_col),
            forall|k: int| 0 <= k < i ==> nodes@[k] == a.nodes@[k],
            forall|k: int| 0 <= k < i ==> node_wf_at(nodes@[k], k, fused_read_mask),
            nodes_prefix_cost(nodes@, i as int) == nodes_prefix_cost(a.nodes@, i as int),
        decreases a_cnt - i,
    {
        let ghost prev_nodes = nodes@;
        nodes[i] = a.nodes[i];
        proof {
            assert(node_wf_at(a.nodes@[i as int], i as int, a.read_mask));
            match a.nodes@[i as int] {
                ExprNode::ReadCol(c) => {
                    lemma_or_mask_membership(a.read_mask, b.read_mask & !mid_bit, c as int);
                },
                _ => {},
            }
            lemma_prefix_cost_write_above(prev_nodes, nodes@, i as int);
        }
        i = i + 1;
    }

    let mut out_len: usize = a_cnt;
    let mut j: usize = 0;
    while j < b.node_count
        invariant
            a.wf(),
            b.wf(),
            a_cnt == a.node_count,
            a_root == (a_cnt - 1) as u8,
            mid_col == a.write_col,
            mid_bit == (1u8 << mid_col),
            fused_read_mask == (a.read_mask | (b.read_mask & !mid_bit)),
            a_cnt + b.node_count <= MAX_NODES,
            0 <= j <= b.node_count,
            a_cnt <= out_len <= a_cnt + j,
            nodes@.len() == MAX_NODES,
            b_remap@.len() == MAX_NODES,
            forall|k: int| 0 <= k < a_cnt ==> nodes@[k] == a.nodes@[k],
            forall|k: int| 0 <= k < out_len ==> node_wf_at(nodes@[k], k, fused_read_mask),
            nodes_prefix_cost(nodes@, out_len as int)
                <= nodes_prefix_cost(a.nodes@, a_cnt as int) + nodes_prefix_cost(b.nodes@, j as int),
            forall|k: int| 0 <= k < j ==> (b_remap@[k] as int) < out_len,
            forall|k: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                0 <= k < j && table_wf(s, nrows) && 0 <= row < nrows ==>
                    eval_node(nodes@, b_remap@[k] as int, s, row)
                    == eval_node(b.nodes@, k, eval_block(*a, s, nrows), row),
        decreases b.node_count - j,
    {
        proof {
            assert(node_wf_at(b.nodes@[j as int], j as int, b.read_mask));
        }
        let ghost prev_nodes = nodes@;
        let ghost prev_len = out_len as int;
        let ghost prev_remap = b_remap@;

        let is_mid_read = match b.nodes[j] {
            ExprNode::ReadCol(c) => c == mid_col,
            _ => false,
        };
        if is_mid_read {
            b_remap[j] = a_root;
            proof {
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(nodes@, a_root as int, s, row)
                    == eval_node(b.nodes@, j as int, eval_block(*a, s, nrows), row)
                by {
                    let mid = eval_block(*a, s, nrows);
                    lemma_confinement_and_frame(*a, s, nrows);
                    lemma_eval_node_write_above(a.nodes@, nodes@, a_cnt as int, a.read_mask, a_root as int, s, row);
                    assert(mid[mid_col as int][row] == eval_node(a.nodes@, a_root as int, s, row));
                };
            }
        } else {
            let other = b.nodes[j];
            proof {
                assert forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask, c) && c != (mid_col as int)
                    implies col_in_mask(fused_read_mask, c)
                by {
                    lemma_clear_bit_membership(b.read_mask, mid_col, c);
                    lemma_or_mask_membership(a.read_mask, b.read_mask & !mid_bit, c);
                };
            }
            let emitted = remap_node_exec(other, &b_remap, j, b.read_mask, fused_read_mask, mid_col, out_len);
            nodes[out_len] = emitted;
            b_remap[j] = out_len as u8;
            out_len = out_len + 1;
            proof {
                lemma_prefix_cost_write_above(prev_nodes, nodes@, prev_len);
                assert(node_op_cost(emitted) == node_op_cost(b.nodes@[j as int]));
                assert forall|k: int, s: Seq<Seq<u64>>, nrows: int, row: int|
                    0 <= k < j && table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(nodes@, b_remap@[k] as int, s, row)
                    == eval_node(b.nodes@, k, eval_block(*a, s, nrows), row)
                by {
                    assert(b_remap@[k] == prev_remap[k]);
                    lemma_eval_node_write_above(prev_nodes, nodes@, prev_len, fused_read_mask, prev_remap[k] as int, s, row);
                };
                assert forall|s: Seq<Seq<u64>>, nrows: int, row: int|
                    table_wf(s, nrows) && 0 <= row < nrows implies
                    eval_node(nodes@, prev_len, s, row)
                    == eval_node(b.nodes@, j as int, eval_block(*a, s, nrows), row)
                by {
                    lemma_fuse_eval_cur(
                        *a, *b, prev_nodes, nodes@, prev_remap, prev_len,
                        fused_read_mask, j as int, other, emitted, s, nrows, row,
                    );
                };
            }
        }
        j = j + 1;
    }

    let final_len: usize = (b_remap[b.node_count - 1] as usize) + 1;
    proof {
        lemma_prefix_cost_monotone(nodes@, final_len as int, out_len as int);
    }

    let fused = BlockIr {
        nodes,
        node_count: final_len,
        read_mask: fused_read_mask,
        write_col: fused_wcol,
        domain_id: a.domain_id,
        cap_mask: a.cap_mask,
    };

    proof {
        assert forall|s: Seq<Seq<u64>>, nrows: int, c: int|
            table_wf(s, nrows) && 0 <= c < MAX_COLS && c != a.write_col_spec() as int implies
                eval_block(fused, s, nrows)[c]
                =~= eval_block(*b, eval_block(*a, s, nrows), nrows)[c]
        by {
            let mid = eval_block(*a, s, nrows);
            lemma_confinement_and_frame(*a, s, nrows);
            assert forall|r: int| 0 <= r < MAX_ROWS implies
                eval_block(fused, s, nrows)[c][r] == eval_block(*b, mid, nrows)[c][r]
            by {
                if c == b.write_col as int && 0 <= r < nrows {
                    assert(eval_node(nodes@, final_len as int - 1, s, r)
                        == eval_node(b.nodes@, b.node_count as int - 1, mid, r));
                } else {
                    assert(mid[c][r] == s[c][r]);
                }
            };
        };

        assert forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) implies
                observe_view(eval_block(fused, s, nrows), derived_observer_view(ctx), nrows)
                =~= observe_view(eval_block(*b, eval_block(*a, s, nrows), nrows), derived_observer_view(ctx), nrows)
        by {
            let vmask = derived_observer_view(ctx);
            let lhs = observe_view(eval_block(fused, s, nrows), vmask, nrows);
            let mid = eval_block(*a, s, nrows);
            let rhs = observe_view(eval_block(*b, mid, nrows), vmask, nrows);
            assert forall|c: int| 0 <= c < MAX_COLS implies lhs[c] =~= rhs[c] by {
                assert forall|r: int| 0 <= r < MAX_ROWS implies lhs[c][r] == rhs[c][r] by {
                    if col_in_mask(vmask, c) && 0 <= r < nrows {
                        assert(c != a.write_col as int);
                        assert(eval_block(fused, s, nrows)[c] =~= eval_block(*b, mid, nrows)[c]);
                    }
                };
            };
        };
    }

    Ok(fused)
}

pub open spec fn table_eq_except(
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    skip_col: int,
) -> bool {
    forall|c: int, r: int|
        0 <= c < MAX_COLS && c != skip_col && 0 <= r < MAX_ROWS ==> s1[c][r] == s2[c][r]
}

pub open spec fn eval_beat(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: int,
) -> Seq<Seq<u64>>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        s
    } else {
        eval_block(blocks.last(), eval_beat(blocks.drop_last(), s, nrows), nrows)
    }
}

pub open spec fn eval_beat_n(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: int,
    beats: nat,
) -> Seq<Seq<u64>>
    decreases beats,
{
    if beats == 0 {
        s
    } else {
        eval_beat(blocks, eval_beat_n(blocks, s, nrows, (beats - 1) as nat), nrows)
    }
}

pub open spec fn replace_adjacent_in_beat(
    blocks: Seq<BlockIr>,
    a_idx: int,
    fused: BlockIr,
) -> Seq<BlockIr> {
    blocks.subrange(0, a_idx) + seq![fused] + blocks.subrange(a_idx + 2, blocks.len() as int)
}

pub open spec fn beat_adjacent_fusion_legal(
    blocks: Seq<BlockIr>,
    a_idx: int,
    exported_mask: u8,
    pre_mask: u8,
) -> bool {
    &&& blocks.len() >= 2
    &&& 0 <= a_idx < blocks.len() - 1
    &&& {
        let a = blocks[a_idx];
        let b = blocks[a_idx + 1];
        &&& a.domain_id_spec() == b.domain_id_spec()
        &&& a.cap_mask_spec() == b.cap_mask_spec()
        &&& a.write_col_spec() != b.write_col_spec()
        &&& col_in_mask(b.read_mask_spec(), a.write_col_spec() as int)
        &&& !col_in_mask(exported_mask | pre_mask, a.write_col_spec() as int)
        &&& (forall|k: int| 0 <= k < blocks.len() && k != a_idx && k != a_idx + 1 ==>
                !col_in_mask(blocks[k].read_mask_spec(), a.write_col_spec() as int))
        &&& !col_in_mask(a.read_mask_spec(), b.write_col_spec() as int)
        &&& a.node_count_spec() + b.node_count_spec() <= MAX_NODES
    }
}

proof fn lemma_eval_beat_wf(blocks: Seq<BlockIr>, s: Seq<Seq<u64>>, nrows: int)
    requires
        table_wf(s, nrows),
        forall|k: int| 0 <= k < blocks.len() ==> blocks[k].wf(),
    ensures
        table_wf(eval_beat(blocks, s, nrows), nrows),
    decreases blocks.len(),
{
    if blocks.len() > 0 {
        lemma_eval_beat_wf(blocks.drop_last(), s, nrows);
        lemma_confinement_and_frame(blocks.last(), eval_beat(blocks.drop_last(), s, nrows), nrows);
    }
}

proof fn lemma_eval_beat_concat(
    b1: Seq<BlockIr>,
    b2: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: int,
)
    ensures
        eval_beat(b1 + b2, s, nrows) =~= eval_beat(b2, eval_beat(b1, s, nrows), nrows),
    decreases b2.len(),
{
    if b2.len() == 0 {
        assert((b1 + b2) =~= b1);
    } else {
        assert((b1 + b2).drop_last() =~= b1 + b2.drop_last());
        assert((b1 + b2).last() == b2.last());
        lemma_eval_beat_concat(b1, b2.drop_last(), s, nrows);
    }
}

proof fn lemma_eval_block_preserves_eq_except(
    b: BlockIr,
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    skip_col: int,
    nrows: int,
)
    requires
        b.wf(),
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        table_eq_except(s1, s2, skip_col),
        !col_in_mask(b.read_mask_spec(), skip_col),
    ensures
        table_eq_except(eval_block(b, s1, nrows), eval_block(b, s2, nrows), skip_col),
{
    assert(table_eq_on_mask(s1, s2, b.read_mask_spec(), nrows)) by {
        assert forall|c: int, r: int|
            0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c) && 0 <= r < nrows implies
            s1[c][r] == s2[c][r]
        by {
            assert(c != skip_col);
        };
    };
    lemma_determinism(b, s1, s2, nrows);
    assert forall|c: int, r: int|
        0 <= c < MAX_COLS && c != skip_col && 0 <= r < MAX_ROWS implies
        eval_block(b, s1, nrows)[c][r] == eval_block(b, s2, nrows)[c][r]
    by {
        if c == b.write_col_spec() as int && 0 <= r < nrows {
            assert(eval_block(b, s1, nrows)[c][r] == eval_block(b, s2, nrows)[c][r]);
        } else {
            assert(eval_block(b, s1, nrows)[c][r] == s1[c][r]);
            assert(eval_block(b, s2, nrows)[c][r] == s2[c][r]);
        }
    };
}

proof fn lemma_eval_beat_preserves_eq_except(
    blocks: Seq<BlockIr>,
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    skip_col: int,
    nrows: int,
)
    requires
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        table_eq_except(s1, s2, skip_col),
        forall|k: int| 0 <= k < blocks.len() ==>
            blocks[k].wf() && !col_in_mask(blocks[k].read_mask_spec(), skip_col),
    ensures
        table_eq_except(eval_beat(blocks, s1, nrows), eval_beat(blocks, s2, nrows), skip_col),
    decreases blocks.len(),
{
    if blocks.len() > 0 {
        let init = blocks.drop_last();
        lemma_eval_beat_wf(init, s1, nrows);
        lemma_eval_beat_wf(init, s2, nrows);
        lemma_eval_beat_preserves_eq_except(init, s1, s2, skip_col, nrows);
        lemma_eval_block_preserves_eq_except(
            blocks.last(),
            eval_beat(init, s1, nrows),
            eval_beat(init, s2, nrows),
            skip_col,
            nrows,
        );
    }
}

proof fn lemma_adjacent_beat_single_step(
    blocks: Seq<BlockIr>,
    a_idx: int,
    fused: BlockIr,
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    nrows: int,
)
    requires
        blocks.len() >= 2,
        0 <= a_idx < blocks.len() - 1,
        forall|k: int| 0 <= k < blocks.len() ==> blocks[k].wf(),
        fused.wf(),
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        table_eq_except(s1, s2, blocks[a_idx].write_col_spec() as int),
        !col_in_mask(fused.read_mask_spec(), blocks[a_idx].write_col_spec() as int),
        forall|k: int| 0 <= k < blocks.len() && k != a_idx && k != a_idx + 1 ==>
            !col_in_mask(blocks[k].read_mask_spec(), blocks[a_idx].write_col_spec() as int),
        forall|st: Seq<Seq<u64>>, nr: int, c: int|
            table_wf(st, nr) && 0 <= c < MAX_COLS && c != blocks[a_idx].write_col_spec() as int ==>
                eval_block(fused, st, nr)[c]
                =~= eval_block(blocks[a_idx + 1], eval_block(blocks[a_idx], st, nr), nr)[c],
    ensures
        table_wf(eval_beat(replace_adjacent_in_beat(blocks, a_idx, fused), s1, nrows), nrows),
        table_wf(eval_beat(blocks, s2, nrows), nrows),
        table_eq_except(
            eval_beat(replace_adjacent_in_beat(blocks, a_idx, fused), s1, nrows),
            eval_beat(blocks, s2, nrows),
            blocks[a_idx].write_col_spec() as int,
        ),
{
    let a = blocks[a_idx];
    let b = blocks[a_idx + 1];
    let skip_col = a.write_col_spec() as int;
    let prefix = blocks.subrange(0, a_idx);
    let suffix = blocks.subrange(a_idx + 2, blocks.len() as int);
    let rep = replace_adjacent_in_beat(blocks, a_idx, fused);

    assert(blocks =~= (prefix + seq![a, b]) + suffix);
    assert(rep =~= (prefix + seq![fused]) + suffix);

    // 1. Prefix preserves table_eq_except
    lemma_eval_beat_wf(prefix, s1, nrows);
    lemma_eval_beat_wf(prefix, s2, nrows);
    lemma_eval_beat_preserves_eq_except(prefix, s1, s2, skip_col, nrows);
    let p1 = eval_beat(prefix, s1, nrows);
    let p2 = eval_beat(prefix, s2, nrows);

    // 2. [fused] on p1 vs [a, b] on p2 preserves table_eq_except
    lemma_eval_block_preserves_eq_except(fused, p1, p2, skip_col, nrows);
    let f1 = eval_block(fused, p1, nrows);
    let f2 = eval_block(fused, p2, nrows);
    let ab2 = eval_block(b, eval_block(a, p2, nrows), nrows);
    lemma_confinement_and_frame(fused, p1, nrows);
    lemma_confinement_and_frame(a, p2, nrows);
    lemma_confinement_and_frame(b, eval_block(a, p2, nrows), nrows);
    assert(table_eq_except(f1, ab2, skip_col)) by {
        assert forall|c: int, r: int|
            0 <= c < MAX_COLS && c != skip_col && 0 <= r < MAX_ROWS implies
            f1[c][r] == ab2[c][r]
        by {
            assert(f1[c][r] == f2[c][r]);
            assert(f2[c] =~= ab2[c]);
        };
    };

    assert(eval_beat(seq![fused], p1, nrows) =~= f1) by {
        let s1_seq = seq![fused];
        assert(s1_seq.drop_last() =~= Seq::<BlockIr>::empty());
        assert(eval_beat(s1_seq.drop_last(), p1, nrows) == p1);
        assert(s1_seq.last() == fused);
    };
    assert(eval_beat(seq![a, b], p2, nrows) =~= ab2) by {
        let sab = seq![a, b];
        let sa = seq![a];
        assert(sa.drop_last() =~= Seq::<BlockIr>::empty());
        assert(eval_beat(sa.drop_last(), p2, nrows) == p2);
        assert(sa.last() == a);
        assert(eval_beat(sa, p2, nrows) == eval_block(a, p2, nrows));
        assert(sab.drop_last() =~= sa);
        assert(sab.last() == b);
    };
    lemma_eval_beat_concat(prefix, seq![fused], s1, nrows);
    lemma_eval_beat_concat(prefix + seq![fused], suffix, s1, nrows);
    lemma_eval_beat_concat(prefix, seq![a, b], s2, nrows);
    lemma_eval_beat_concat(prefix + seq![a, b], suffix, s2, nrows);

    // 3. Suffix preserves table_eq_except
    lemma_eval_beat_wf(suffix, f1, nrows);
    lemma_eval_beat_wf(suffix, ab2, nrows);
    lemma_eval_beat_preserves_eq_except(suffix, f1, ab2, skip_col, nrows);
}

proof fn lemma_adjacent_beat_multi_step(
    blocks: Seq<BlockIr>,
    a_idx: int,
    fused: BlockIr,
    s: Seq<Seq<u64>>,
    nrows: int,
    beats: nat,
)
    requires
        blocks.len() >= 2,
        0 <= a_idx < blocks.len() - 1,
        forall|k: int| 0 <= k < blocks.len() ==> blocks[k].wf(),
        fused.wf(),
        table_wf(s, nrows),
        !col_in_mask(fused.read_mask_spec(), blocks[a_idx].write_col_spec() as int),
        forall|k: int| 0 <= k < blocks.len() && k != a_idx && k != a_idx + 1 ==>
            !col_in_mask(blocks[k].read_mask_spec(), blocks[a_idx].write_col_spec() as int),
        forall|st: Seq<Seq<u64>>, nr: int, c: int|
            table_wf(st, nr) && 0 <= c < MAX_COLS && c != blocks[a_idx].write_col_spec() as int ==>
                eval_block(fused, st, nr)[c]
                =~= eval_block(blocks[a_idx + 1], eval_block(blocks[a_idx], st, nr), nr)[c],
    ensures
        table_wf(eval_beat_n(replace_adjacent_in_beat(blocks, a_idx, fused), s, nrows, beats), nrows),
        table_wf(eval_beat_n(blocks, s, nrows, beats), nrows),
        table_eq_except(
            eval_beat_n(replace_adjacent_in_beat(blocks, a_idx, fused), s, nrows, beats),
            eval_beat_n(blocks, s, nrows, beats),
            blocks[a_idx].write_col_spec() as int,
        ),
    decreases beats,
{
    if beats > 0 {
        let prev_beats = (beats - 1) as nat;
        lemma_adjacent_beat_multi_step(blocks, a_idx, fused, s, nrows, prev_beats);
        let rep = replace_adjacent_in_beat(blocks, a_idx, fused);
        lemma_adjacent_beat_single_step(
            blocks,
            a_idx,
            fused,
            eval_beat_n(rep, s, nrows, prev_beats),
            eval_beat_n(blocks, s, nrows, prev_beats),
            nrows,
        );
    }
}

/// Gate 8 total verified whole-beat adjacent fusion:
///   - Internally derives intra-beat `other_readers_mask` directly from `blocks`; `exported_mask`
///     and `pre_mask` are supplied by the trusted kernel admission/export layer.
///   - Enforces adjacency (`b_idx == a_idx + 1`, eliminating intervening interfering blocks).
///   - Proves COMPLETE `res.is_ok() <==> beat_adjacent_fusion_legal(...)`.
///   - When legal, proves multi-beat 60 Hz observational equivalence across ALL `beats: nat`
///     on EVERY column `c != blocks[a_idx].write_col` AND on `exported_mask | pre_mask`.
pub fn fuse_adjacent_in_beat(
    blocks: &[BlockIr],
    a_idx: usize,
    exported_mask: u8,
    pre_mask: u8,
) -> (res: Result<BlockIr, FusionReject>)
    ensures
        res.is_ok() <==> beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask),
        (blocks@.len() < 2 || (a_idx as int) >= blocks@.len() - 1)
            ==> res == Err(FusionReject::InvalidBeatIndex),
        match res {
            Ok(fused) => {
                let a = blocks@[a_idx as int];
                let b = blocks@[a_idx as int + 1];
                let rep = replace_adjacent_in_beat(blocks@, a_idx as int, fused);
                &&& contract_refines(fused, a, b)
                &&& !col_in_mask(exported_mask | pre_mask, a.write_col_spec() as int)
                &&& forall|s: Seq<Seq<u64>>, nrows: int, beats: nat|
                    table_wf(s, nrows) ==> (
                        table_eq_except(
                            eval_beat_n(rep, s, nrows, beats),
                            eval_beat_n(blocks@, s, nrows, beats),
                            a.write_col_spec() as int,
                        )
                        && observe_view(
                            eval_beat_n(rep, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        ) =~= observe_view(
                            eval_beat_n(blocks@, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        )
                    )
            },
            Err(_) => !beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask),
        },
{
    if blocks.len() < 2 || a_idx >= blocks.len() - 1 {
        return Err(FusionReject::InvalidBeatIndex);
    }
    let b_idx = a_idx + 1;
    let ctx = derive_system_context(blocks, a_idx, b_idx, exported_mask, pre_mask);
    let res = fuse_blocks(&blocks[a_idx], &blocks[b_idx], ctx);
    proof {
        let a = blocks@[a_idx as int];
        let wcol = a.write_col_spec() as int;
        lemma_or_mask_membership(exported_mask | pre_mask, ctx.other_readers_mask, wcol);
        assert(
            !col_in_mask(derived_observer_view(ctx), wcol)
            <==> (
                !col_in_mask(exported_mask | pre_mask, wcol)
                && forall|k: int| 0 <= k < blocks@.len() && k != a_idx as int && k != b_idx as int ==>
                    !col_in_mask(blocks@[k].read_mask_spec(), wcol)
            )
        ) by {
            assert(col_in_mask(ctx.other_readers_mask, wcol)
                <==> exists|k: int| 0 <= k < blocks@.len() && k != a_idx as int && k != b_idx as int
                    && col_in_mask(blocks@[k].read_mask_spec(), wcol));
        };
        assert(fusion_legal(blocks@[a_idx as int], blocks@[b_idx as int], ctx)
            <==> beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask));
    }
    match res {
        Ok(fused) => {
            proof {
                use_type_invariant(&fused);
                let a = blocks@[a_idx as int];
                let b = blocks@[b_idx as int];
                let wcol = a.write_col_spec() as int;
                assert(!col_in_mask(fused.read_mask_spec(), wcol)) by {
                    let a_rm = a.read_mask_spec();
                    let b_rm = b.read_mask_spec();
                    let wbit = col_bit_spec(wcol);
                    lemma_or_mask_membership(a_rm, b_rm & !wbit, wcol);
                    lemma_clear_bit_membership(b_rm, a.write_col_spec(), wcol);
                    if col_in_mask(fused.read_mask_spec(), wcol) {
                        lemma_mask_subset_implies_col(fused.read_mask_spec(), a_rm | (b_rm & !wbit), wcol);
                    }
                };
                assert forall|s: Seq<Seq<u64>>, nrows: int, beats: nat|
                    table_wf(s, nrows) implies (
                        table_eq_except(
                            eval_beat_n(replace_adjacent_in_beat(blocks@, a_idx as int, fused), s, nrows, beats),
                            eval_beat_n(blocks@, s, nrows, beats),
                            wcol,
                        )
                        && observe_view(
                            eval_beat_n(replace_adjacent_in_beat(blocks@, a_idx as int, fused), s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        ) =~= observe_view(
                            eval_beat_n(blocks@, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        )
                    )
                by {
                    lemma_adjacent_beat_multi_step(blocks@, a_idx as int, fused, s, nrows, beats);
                    let rep_s = eval_beat_n(replace_adjacent_in_beat(blocks@, a_idx as int, fused), s, nrows, beats);
                    let orig_s = eval_beat_n(blocks@, s, nrows, beats);
                    let vmask = exported_mask | pre_mask;
                    let lhs = observe_view(rep_s, vmask, nrows);
                    let rhs = observe_view(orig_s, vmask, nrows);
                    assert forall|c: int| 0 <= c < MAX_COLS implies lhs[c] =~= rhs[c] by {
                        assert forall|r: int| 0 <= r < MAX_ROWS implies lhs[c][r] == rhs[c][r] by {
                            if col_in_mask(vmask, c) && 0 <= r < nrows {
                                assert(c != wcol);
                                assert(rep_s[c][r] == orig_s[c][r]);
                            }
                        };
                    };
                };
            }
            Ok(fused)
        },
        Err(e) => Err(e),
    }
}

/// Slot congruence for single-beat evaluation: replacing slot `k` in `blocks` with any
/// semantically equivalent block `b2` produces the bit-identical table on every well-formed input.
pub proof fn lemma_eval_beat_update_equiv(
    blocks: Seq<BlockIr>,
    k: int,
    b2: BlockIr,
    s: Seq<Seq<u64>>,
    nrows: int,
)
    requires
        0 <= k < blocks.len(),
        forall|i: int| 0 <= i < blocks.len() ==> blocks[i].wf(),
        b2.wf(),
        table_wf(s, nrows),
        forall|t: Seq<Seq<u64>>| #[trigger] table_wf(t, nrows) ==>
            eval_block(b2, t, nrows) =~= eval_block(blocks[k], t, nrows),
    ensures
        eval_beat(blocks.update(k, b2), s, nrows) =~= eval_beat(blocks, s, nrows),
    decreases blocks.len(),
{
    let upd = blocks.update(k, b2);
    let last_idx = blocks.len() - 1;
    let init = blocks.drop_last();
    lemma_eval_beat_wf(init, s, nrows);
    if k == last_idx {
        assert(upd.drop_last() =~= init);
        assert(upd.last() == b2);
        assert(blocks.last() == blocks[k]);
        assert(table_wf(eval_beat(init, s, nrows), nrows));
    } else {
        assert(0 <= k < init.len());
        assert(upd.drop_last() =~= init.update(k, b2));
        assert(upd.last() == blocks.last());
        lemma_eval_beat_update_equiv(init, k, b2, s, nrows);
    }
}

proof fn lemma_eval_beat_n_wf(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: int,
    beats: nat,
)
    requires
        table_wf(s, nrows),
        forall|i: int| 0 <= i < blocks.len() ==> blocks[i].wf(),
    ensures
        table_wf(eval_beat_n(blocks, s, nrows, beats), nrows),
    decreases beats,
{
    if beats > 0 {
        let prev = (beats - 1) as nat;
        lemma_eval_beat_n_wf(blocks, s, nrows, prev);
        lemma_eval_beat_wf(blocks, eval_beat_n(blocks, s, nrows, prev), nrows);
    }
}

/// Slot congruence for multi-beat evaluation (`eval_beat_n`) across ALL `beats: nat`.
pub proof fn lemma_eval_beat_n_update_equiv(
    blocks: Seq<BlockIr>,
    k: int,
    b2: BlockIr,
    s: Seq<Seq<u64>>,
    nrows: int,
    beats: nat,
)
    requires
        0 <= k < blocks.len(),
        forall|i: int| 0 <= i < blocks.len() ==> blocks[i].wf(),
        b2.wf(),
        table_wf(s, nrows),
        forall|t: Seq<Seq<u64>>| #[trigger] table_wf(t, nrows) ==>
            eval_block(b2, t, nrows) =~= eval_block(blocks[k], t, nrows),
    ensures
        eval_beat_n(blocks.update(k, b2), s, nrows, beats) =~= eval_beat_n(blocks, s, nrows, beats),
    decreases beats,
{
    if beats > 0 {
        let prev = (beats - 1) as nat;
        let upd = blocks.update(k, b2);
        lemma_eval_beat_n_update_equiv(blocks, k, b2, s, nrows, prev);
        lemma_eval_beat_n_wf(blocks, s, nrows, prev);
        let mid = eval_beat_n(blocks, s, nrows, prev);
        assert(eval_beat_n(upd, s, nrows, prev) =~= mid);
        lemma_eval_beat_update_equiv(blocks, k, b2, mid, nrows);
    }
}

/// Gate 8 total composed whole-beat fuser + optimizer:
/// runs `fuse_adjacent_in_beat` followed immediately by `optimize_block`, and directly proves
/// multi-beat `eval_beat_n` observational equivalence of the fused+optimized beat across ALL `beats: nat`.
pub fn fuse_and_optimize_adjacent_in_beat(
    blocks: &[BlockIr],
    a_idx: usize,
    exported_mask: u8,
    pre_mask: u8,
) -> (res: Result<BlockIr, FusionReject>)
    ensures
        res.is_ok() <==> beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask),
        (blocks@.len() < 2 || (a_idx as int) >= blocks@.len() - 1)
            ==> res == Err(FusionReject::InvalidBeatIndex),
        match res {
            Ok(opt_fused) => {
                let a = blocks@[a_idx as int];
                let b = blocks@[a_idx as int + 1];
                let rep = replace_adjacent_in_beat(blocks@, a_idx as int, opt_fused);
                &&& contract_refines(opt_fused, a, b)
                &&& !col_in_mask(exported_mask | pre_mask, a.write_col_spec() as int)
                &&& forall|s: Seq<Seq<u64>>, nrows: int, beats: nat|
                    table_wf(s, nrows) ==> (
                        table_eq_except(
                            eval_beat_n(rep, s, nrows, beats),
                            eval_beat_n(blocks@, s, nrows, beats),
                            a.write_col_spec() as int,
                        )
                        && observe_view(
                            eval_beat_n(rep, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        ) =~= observe_view(
                            eval_beat_n(blocks@, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        )
                    )
            },
            Err(_) => !beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask),
        },
{
    match fuse_adjacent_in_beat(blocks, a_idx, exported_mask, pre_mask) {
        Ok(fused) => {
            let opt_fused = optimize_block(&fused);
            let mut idx: usize = 0;
            while idx < blocks.len()
                invariant
                    0 <= idx <= blocks.len(),
                    forall|i: int| 0 <= i < idx as int ==> blocks@[i].wf(),
                decreases blocks.len() - idx,
            {
                let bi = &blocks[idx];
                proof { use_type_invariant(bi); }
                idx = idx + 1;
            }
            proof {
                use_type_invariant(&fused);
                use_type_invariant(&opt_fused);
                let a = blocks@[a_idx as int];
                let b = blocks@[a_idx as int + 1];
                let wcol = a.write_col_spec() as int;
                let rep_raw = replace_adjacent_in_beat(blocks@, a_idx as int, fused);
                let rep_opt = replace_adjacent_in_beat(blocks@, a_idx as int, opt_fused);
                assert(rep_opt =~= rep_raw.update(a_idx as int, opt_fused));
                assert(forall|i: int| 0 <= i < rep_raw.len() ==> rep_raw[i].wf()) by {
                    assert forall|i: int| 0 <= i < rep_raw.len() implies rep_raw[i].wf() by {
                        if i < a_idx as int {
                            assert(rep_raw[i] == blocks@[i]);
                        } else if i == a_idx as int {
                            assert(rep_raw[i] == fused);
                        } else {
                            assert(rep_raw[i] == blocks@[i + 1]);
                        }
                    };
                };
                assert(contract_refines(opt_fused, a, b)) by {
                    let m1: u8 = opt_fused.read_mask_spec();
                    let m2: u8 = fused.read_mask_spec();
                    let m3: u8 = a.read_mask_spec() | (b.read_mask_spec() & !col_bit_spec(wcol));
                    assert(mask_subset(m1, m2));
                    assert(mask_subset(m2, m3));
                    assert((m1 & !m3) == 0u8) by (bit_vector)
                        requires
                            (m1 & !m2) == 0u8,
                            (m2 & !m3) == 0u8;
                };
                assert forall|s: Seq<Seq<u64>>, nrows: int, beats: nat|
                    table_wf(s, nrows) implies (
                        table_eq_except(
                            eval_beat_n(rep_opt, s, nrows, beats),
                            eval_beat_n(blocks@, s, nrows, beats),
                            wcol,
                        )
                        && observe_view(
                            eval_beat_n(rep_opt, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        ) =~= observe_view(
                            eval_beat_n(blocks@, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows,
                        )
                    )
                by {
                    assert(rep_raw[a_idx as int] == fused);
                    lemma_eval_beat_n_update_equiv(rep_raw, a_idx as int, opt_fused, s, nrows, beats);
                    assert(eval_beat_n(rep_opt, s, nrows, beats) =~= eval_beat_n(rep_raw, s, nrows, beats));
                };
            }
            Ok(opt_fused)
        },
        Err(e) => Err(e),
    }
}

// ============================================================================
// Section 7: Sound 1-Hop Functional Dependency Invalidation & Verified Early Cutoff
// ============================================================================

/// Executable equivalence checker: simplifies both blocks with `optimize_block` (constant fold +
/// ring/Boolean identities + DCE) and checks whether their canonical DAGs & output columns match.
/// Proves universally: returning `true` guarantees bit-exact semantic equivalence on EVERY table.
pub fn expr_node_eq(x: ExprNode, y: ExprNode) -> (eq: bool)
    ensures
        eq <==> (x == y),
{
    match (x, y) {
        (ExprNode::Const(a), ExprNode::Const(b)) => a == b,
        (ExprNode::ReadCol(a), ExprNode::ReadCol(b)) => a == b,
        (ExprNode::Add(a1, b1), ExprNode::Add(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Sub(a1, b1), ExprNode::Sub(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Mul(a1, b1), ExprNode::Mul(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Xor(a1, b1), ExprNode::Xor(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::And(a1, b1), ExprNode::And(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Or(a1, b1), ExprNode::Or(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Shl(a1, i1), ExprNode::Shl(a2, i2)) => a1 == a2 && i1 == i2,
        (ExprNode::Shr(a1, i1), ExprNode::Shr(a2, i2)) => a1 == a2 && i1 == i2,
        (ExprNode::Sar(a1, i1), ExprNode::Sar(a2, i2)) => a1 == a2 && i1 == i2,
        (ExprNode::Eq(a1, b1), ExprNode::Eq(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Lt(a1, b1), ExprNode::Lt(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Slt(a1, b1), ExprNode::Slt(a2, b2)) => a1 == a2 && b1 == b2,
        (ExprNode::Select(c1, t1, f1), ExprNode::Select(c2, t2, f2)) => c1 == c2 && t1 == t2 && f1 == f2,
        _ => false,
    }
}

pub fn blocks_equiv_after_opt(a: &BlockIr, b: &BlockIr) -> (eq: bool)
    ensures
        eq ==> forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) ==> eval_block(*a, s, nrows) =~= eval_block(*b, s, nrows),
{
    let oa = optimize_block(a);
    let ob = optimize_block(b);
    proof {
        use_type_invariant(&oa);
        use_type_invariant(&ob);
    }
    if oa.write_col != ob.write_col || oa.node_count != ob.node_count {
        return false;
    }
    let mut i: usize = 0;
    while i < oa.node_count
        invariant
            oa.wf(),
            ob.wf(),
            oa.write_col == ob.write_col,
            oa.node_count == ob.node_count,
            0 <= i <= oa.node_count <= MAX_NODES,
            forall|k: int| 0 <= k < i ==> oa.nodes@[k] == ob.nodes@[k],
        decreases oa.node_count - i,
    {
        if !expr_node_eq(oa.nodes[i], ob.nodes[i]) {
            return false;
        }
        i = i + 1;
    }
    proof {
        assert forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) implies eval_block(*a, s, nrows) =~= eval_block(*b, s, nrows)
        by {
            assert(eval_block(oa, s, nrows) =~= eval_block(*a, s, nrows));
            assert(eval_block(ob, s, nrows) =~= eval_block(*b, s, nrows));
            assert forall|c: int| 0 <= c < MAX_COLS implies
                eval_block(oa, s, nrows)[c] =~= eval_block(ob, s, nrows)[c]
            by {
                assert forall|r: int| 0 <= r < MAX_ROWS implies
                    eval_block(oa, s, nrows)[c][r] == eval_block(ob, s, nrows)[c][r]
                by {
                    if c == oa.write_col as int && 0 <= r < nrows {
                        lemma_eval_node_write_above(
                            oa.nodes@,
                            ob.nodes@,
                            oa.node_count as int,
                            oa.read_mask,
                            oa.node_count as int - 1,
                            s,
                            r,
                        );
                    }
                };
            };
        };
    }
    true
}

pub open spec fn needs_reverify_spec(
    consumer: BlockIr,
    old_block: BlockIr,
    new_block: BlockIr,
    semantics_preserved: bool,
) -> bool {
    !semantics_preserved
    && (col_in_mask(consumer.read_mask_spec(), old_block.write_col_spec() as int)
        || col_in_mask(consumer.read_mask_spec(), new_block.write_col_spec() as int))
}

/// Gate 8 total dependency-invalidation check checking BOTH `old_block.write_col` and
/// `new_block.write_col` (fixing single-column bypass when an edit changes write_col).
fn needs_reverify(
    consumer: &BlockIr,
    old_block: &BlockIr,
    new_block: &BlockIr,
    semantics_preserved: bool,
) -> (must_reverify: bool)
    ensures
        must_reverify <==> needs_reverify_spec(*consumer, *old_block, *new_block, semantics_preserved),
{
    proof {
        use_type_invariant(consumer);
        use_type_invariant(old_block);
        use_type_invariant(new_block);
    }
    if semantics_preserved {
        return false;
    }
    let reads_old = ((consumer.read_mask >> old_block.write_col) & 1u8) == 1u8;
    let reads_new = ((consumer.read_mask >> new_block.write_col) & 1u8) == 1u8;
    reads_old || reads_new
}

/// Direct Soundness Bridge for `needs_reverify`:
/// Whenever `!needs_reverify_spec(consumer, a_old, a_new, sem_eq)` (and `sem_eq` genuinely
/// certifies `eval_block(a_new) == eval_block(a_old)`), skipping re-verification of `consumer`
/// preserves `consumer`'s computed output column bit-for-bit.
pub proof fn lemma_needs_reverify_sound(
    a_old: BlockIr,
    a_new: BlockIr,
    consumer: BlockIr,
    semantics_preserved: bool,
    s: Seq<Seq<u64>>,
    nrows: int,
)
    requires
        a_old.wf(),
        a_new.wf(),
        consumer.wf(),
        table_wf(s, nrows),
        semantics_preserved ==> eval_block(a_new, s, nrows) =~= eval_block(a_old, s, nrows),
        !needs_reverify_spec(consumer, a_old, a_new, semantics_preserved),
    ensures
        forall|r: int| 0 <= r < nrows ==>
            eval_block(consumer, eval_block(a_new, s, nrows), nrows)[consumer.write_col_spec() as int][r]
            == eval_block(consumer, eval_block(a_old, s, nrows), nrows)[consumer.write_col_spec() as int][r],
{
    if semantics_preserved {
        assert(eval_block(a_new, s, nrows) =~= eval_block(a_old, s, nrows));
    } else {
        lemma_unrelated_edit_no_invalidation(a_old, a_new, consumer, s, nrows);
    }
}

/// Self-contained Gate 8 total early-cutoff + invalidation gate with ZERO caller-supplied `bool`:
/// Independently checks equivalence via `blocks_equiv_after_opt` AND both write columns.
/// Proves directly: returning `false` guarantees `consumer`'s output column is bit-identical
/// on EVERY well-formed table `s`.
pub fn check_edit_needs_reverify(
    consumer: &BlockIr,
    old_block: &BlockIr,
    new_block: &BlockIr,
) -> (must_reverify: bool)
    ensures
        !must_reverify ==> forall|s: Seq<Seq<u64>>, nrows: int, r: int|
            table_wf(s, nrows) && 0 <= r < nrows ==>
                eval_block(*consumer, eval_block(*new_block, s, nrows), nrows)[consumer.write_col_spec() as int][r]
                == eval_block(*consumer, eval_block(*old_block, s, nrows), nrows)[consumer.write_col_spec() as int][r],
{
    proof {
        use_type_invariant(consumer);
        use_type_invariant(old_block);
        use_type_invariant(new_block);
    }
    let sem_eq = blocks_equiv_after_opt(old_block, new_block);
    let must = needs_reverify(consumer, old_block, new_block, sem_eq);
    proof {
        if !must {
            assert forall|s: Seq<Seq<u64>>, nrows: int, r: int|
                table_wf(s, nrows) && 0 <= r < nrows implies
                eval_block(*consumer, eval_block(*new_block, s, nrows), nrows)[consumer.write_col_spec() as int][r]
                == eval_block(*consumer, eval_block(*old_block, s, nrows), nrows)[consumer.write_col_spec() as int][r]
            by {
                lemma_needs_reverify_sound(*old_block, *new_block, *consumer, sem_eq, s, nrows);
            };
        }
    }
    must
}

pub proof fn lemma_unrelated_edit_no_invalidation(
    a_old: BlockIr,
    a_new: BlockIr,
    consumer: BlockIr,
    s: Seq<Seq<u64>>,
    nrows: int,
)
    requires
        a_old.wf(),
        a_new.wf(),
        consumer.wf(),
        table_wf(s, nrows),
        !col_in_mask(consumer.read_mask_spec(), a_old.write_col_spec() as int),
        !col_in_mask(consumer.read_mask_spec(), a_new.write_col_spec() as int),
    ensures
        forall|r: int| 0 <= r < nrows ==>
            eval_block(consumer, eval_block(a_new, s, nrows), nrows)[consumer.write_col_spec() as int][r]
            == eval_block(consumer, eval_block(a_old, s, nrows), nrows)[consumer.write_col_spec() as int][r],
{
    let s_old = eval_block(a_old, s, nrows);
    let s_new = eval_block(a_new, s, nrows);
    lemma_confinement_and_frame(a_old, s, nrows);
    lemma_confinement_and_frame(a_new, s, nrows);
    assert(table_eq_on_mask(s_new, s_old, consumer.read_mask_spec(), nrows)) by {
        assert forall|c: int, r: int|
            0 <= c < MAX_COLS && col_in_mask(consumer.read_mask_spec(), c) && 0 <= r < nrows implies
            s_new[c][r] == s_old[c][r]
        by {
            assert(c != a_old.write_col_spec() as int);
            assert(c != a_new.write_col_spec() as int);
            assert(s_old[c][r] == s[c][r]);
            assert(s_new[c][r] == s[c][r]);
        };
    };
    lemma_determinism(consumer, s_new, s_old, nrows);
}

} // verus!

