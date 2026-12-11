//! CreateOS — Block Language IR v1 (`verified/block_ir_v1.rs`).
//!
//! Expressive, zero-UB, multi-region verified IR designed for general-purpose
//! Ring-3 programs on CreateOS (games, physics, UI, algorithms, AI-built apps).
//!
//! Guarantees proved in Verus (100% `#![no_std]`):
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO `admit`, ZERO floats, ZERO `std`
//!   - 100% Gate 8 total `pub` exec API (ZERO `requires` on any `pub fn`)
//!   - Total zero-UB scalar semantics (wrapping i64/u64, total div/rem, shifts, popcnt, bitrev32)
//!   - Pre-proved universal algebraic identities + RelCost monotonic simplifier (honest non-zero cost)
//!   - Multi-region arbitrary-length memory model (no 8-col / 64-row / 32-op ceiling)
//!   - Closed total operator set: Fill, Map, Reduce, Scan, Gather, Scatter, Compact, SortBy,
//!     total Load/Store/Swap, structured If, and fuel-bounded Repeat
//!   - Static CerCo + Parallel `(Work W, Span D)` cost certificate (`span <= work`, `steps <= work`)
//!   - Exact Region Footprint Non-Interference (unwritten regions are proved bit-for-bit untouched)
//!   - Proved stable in-place O(n log n) heapsort for `SortBy` (key/payload/tag length-checked,
//!     permutation, co-permuted payload, original-index tie-break stability, and uniqueness)

#![no_std]

use vstd::prelude::*;

verus! {

// ============================================================================
// Constants
// ============================================================================

pub const MAX_REGIONS: usize = 16;
pub const MAX_REGS: usize = 32;
pub const MAX_PROG_OPS: usize = 512;
pub const MAX_FUEL: u32 = 1_000_000;
pub const MAX_REGION_LEN: usize = 1_048_576;

// ============================================================================
// Section 1: Total Zero-UB Scalar Semantics (i64 / u64)
// ============================================================================

pub open spec fn spec_abs_u64(x: i64) -> u64 {
    if x >= 0i64 {
        x as u64
    } else {
        (0u64).wrapping_sub(x as u64)
    }
}

pub open spec fn spec_add_i64(a: i64, b: i64) -> i64 {
    a.wrapping_add(b)
}

pub open spec fn spec_sub_i64(a: i64, b: i64) -> i64 {
    a.wrapping_sub(b)
}

pub open spec fn spec_mul_i64(a: i64, b: i64) -> i64 {
    a.wrapping_mul(b)
}

pub open spec fn spec_div_s(a: i64, b: i64) -> i64 {
    if b == 0i64 {
        0i64
    } else if a == i64::MIN && b == -1i64 {
        i64::MIN
    } else {
        let ua = spec_abs_u64(a);
        let ub = spec_abs_u64(b);
        let uq = (ua as int / ub as int) as u64;
        if (a >= 0i64 && b > 0i64) || (a <= 0i64 && b < 0i64) {
            uq as i64
        } else {
            (0u64).wrapping_sub(uq) as i64
        }
    }
}

pub open spec fn spec_rem_s(a: i64, b: i64) -> i64 {
    if b == 0i64 {
        0i64
    } else if a == i64::MIN && b == -1i64 {
        0i64
    } else {
        let ua = spec_abs_u64(a);
        let ub = spec_abs_u64(b);
        let ur = (ua as int % ub as int) as u64;
        if a >= 0i64 {
            ur as i64
        } else {
            (0u64).wrapping_sub(ur) as i64
        }
    }
}

pub open spec fn spec_div_u(a: i64, b: i64) -> i64 {
    let ua = a as u64;
    let ub = b as u64;
    if ub == 0u64 {
        0i64
    } else {
        ((ua as int / ub as int) as u64) as i64
    }
}

pub open spec fn spec_rem_u(a: i64, b: i64) -> i64 {
    let ua = a as u64;
    let ub = b as u64;
    if ub == 0u64 {
        0i64
    } else {
        ((ua as int % ub as int) as u64) as i64
    }
}

pub open spec fn spec_shl_i64(a: i64, b: i64) -> i64 {
    let s: u64 = (b as u64) & 63u64;
    (((a as u64) << s)) as i64
}

pub open spec fn spec_shr_u_i64(a: i64, b: i64) -> i64 {
    let s: u64 = (b as u64) & 63u64;
    (((a as u64) >> s)) as i64
}

pub open spec fn spec_shr_s_i64(a: i64, b: i64) -> i64 {
    let x: u64 = a as u64;
    let s: u64 = (b as u64) & 63u64;
    if s == 0u64 {
        a
    } else if (x & 0x8000_0000_0000_0000u64) == 0u64 {
        (x >> s) as i64
    } else {
        ((x >> s) | (0xFFFF_FFFF_FFFF_FFFFu64 << (64u64 - s))) as i64
    }
}

pub open spec fn spec_popcnt_bits(x: u64, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0nat
    } else {
        let prev = (n - 1) as nat;
        spec_popcnt_bits(x, prev) + (if ((x >> (prev as u64)) & 1u64) != 0u64 { 1nat } else { 0nat })
    }
}

pub open spec fn spec_popcnt_i64(a: i64) -> i64 {
    spec_popcnt_bits(a as u64, 64nat) as i64
}

pub open spec fn spec_bitrev32_bits(x: u64, n: nat) -> u64
    decreases n,
{
    if n == 0 {
        0u64
    } else {
        let prev = (n - 1) as nat;
        let bit: u64 = (x >> (prev as u64)) & 1u64;
        let shift: u64 = (31int - (prev as int)) as u64;
        spec_bitrev32_bits(x, prev) | (bit << shift)
    }
}

pub open spec fn spec_bitrev32_i64(a: i64) -> i64 {
    spec_bitrev32_bits(a as u64, 32nat) as i64
}

pub open spec fn spec_ceil_log2(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0nat
    } else {
        1nat + spec_ceil_log2(((n + 1) / 2) as nat)
    }
}

// --- Exec total scalar primitives (Gate 8 total: zero requires) ---

pub fn abs_u64(x: i64) -> (out: u64)
    ensures
        out == spec_abs_u64(x),
{
    if x >= 0i64 {
        x as u64
    } else {
        (0u64).wrapping_sub(x as u64)
    }
}

pub fn total_div_s(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_div_s(a, b),
{
    if b == 0i64 {
        0i64
    } else if a == i64::MIN && b == -1i64 {
        i64::MIN
    } else {
        let ua = abs_u64(a);
        let ub = abs_u64(b);
        proof {
            assert(ub != 0u64) by (bit_vector)
                requires b != 0i64, ub == (if b >= 0i64 { b as u64 } else { (0u64).wrapping_sub(b as u64) });
        }
        let uq = ua / ub;
        if (a >= 0i64 && b > 0i64) || (a <= 0i64 && b < 0i64) {
            uq as i64
        } else {
            (0u64).wrapping_sub(uq) as i64
        }
    }
}

pub fn total_rem_s(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_rem_s(a, b),
{
    if b == 0i64 {
        0i64
    } else if a == i64::MIN && b == -1i64 {
        0i64
    } else {
        let ua = abs_u64(a);
        let ub = abs_u64(b);
        proof {
            assert(ub != 0u64) by (bit_vector)
                requires b != 0i64, ub == (if b >= 0i64 { b as u64 } else { (0u64).wrapping_sub(b as u64) });
        }
        let ur = ua % ub;
        if a >= 0i64 {
            ur as i64
        } else {
            (0u64).wrapping_sub(ur) as i64
        }
    }
}

pub fn total_div_u(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_div_u(a, b),
{
    let ua = a as u64;
    let ub = b as u64;
    if ub == 0u64 { 0i64 } else { (ua / ub) as i64 }
}

pub fn total_rem_u(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_rem_u(a, b),
{
    let ua = a as u64;
    let ub = b as u64;
    if ub == 0u64 { 0i64 } else { (ua % ub) as i64 }
}

pub fn total_shl_i64(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_shl_i64(a, b),
{
    let s: u64 = (b as u64) & 63u64;
    proof {
        assert(s < 64u64) by (bit_vector) requires s == ((b as u64) & 63u64);
    }
    let su: u32 = s as u32;
    let res = (a as u64).wrapping_shl(su);
    proof {
        assert((a as u64).wrapping_shl(su) == ((a as u64) << (su as u64))) by (bit_vector)
            requires su < 64u32;
    }
    res as i64
}

pub fn total_shr_u_i64(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_shr_u_i64(a, b),
{
    let s: u64 = (b as u64) & 63u64;
    proof {
        assert(s < 64u64) by (bit_vector) requires s == ((b as u64) & 63u64);
    }
    let su: u32 = s as u32;
    let res = (a as u64).wrapping_shr(su);
    proof {
        assert((a as u64).wrapping_shr(su) == ((a as u64) >> (su as u64))) by (bit_vector)
            requires su < 64u32;
    }
    res as i64
}

pub fn total_shr_s_i64(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_shr_s_i64(a, b),
{
    let x: u64 = a as u64;
    let s: u64 = (b as u64) & 63u64;
    proof {
        assert(s < 64u64) by (bit_vector) requires s == ((b as u64) & 63u64);
    }
    if s == 0u64 {
        a
    } else {
        let su: u32 = s as u32;
        let base = x.wrapping_shr(su);
        proof {
            assert(x.wrapping_shr(su) == (x >> (su as u64))) by (bit_vector) requires su < 64u32;
        }
        if (x & 0x8000_0000_0000_0000u64) == 0u64 {
            base as i64
        } else {
            let rem: u32 = (64u64 - s) as u32;
            let fill = 0xFFFF_FFFF_FFFF_FFFFu64.wrapping_shl(rem);
            proof {
                assert(0xFFFF_FFFF_FFFF_FFFFu64.wrapping_shl(rem) == (0xFFFF_FFFF_FFFF_FFFFu64 << (rem as u64)))
                    by (bit_vector) requires rem < 64u32;
            }
            (base | fill) as i64
        }
    }
}

proof fn lemma_popcnt_bits_bound(x: u64, n: nat)
    ensures
        spec_popcnt_bits(x, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_popcnt_bits_bound(x, (n - 1) as nat);
    }
}

pub fn popcnt_i64(a: i64) -> (out: i64)
    ensures
        out == spec_popcnt_i64(a),
        0 <= out <= 64,
{
    let x: u64 = a as u64;
    let mut cnt: u64 = 0u64;
    let mut i: u32 = 0u32;
    while i < 64u32
        invariant
            0 <= i <= 64,
            cnt as nat == spec_popcnt_bits(x, i as nat),
            cnt <= i as u64,
        decreases 64u32 - i,
    {
        let shifted = x.wrapping_shr(i);
        proof {
            assert(x.wrapping_shr(i) == (x >> (i as u64))) by (bit_vector) requires i < 64u32;
        }
        if (shifted & 1u64) != 0u64 {
            cnt = cnt + 1u64;
        }
        i = i + 1u32;
    }
    cnt as i64
}

pub fn bitrev32_i64(a: i64) -> (out: i64)
    ensures
        out == spec_bitrev32_i64(a),
{
    let x: u64 = a as u64;
    let mut acc: u64 = 0u64;
    let mut i: u32 = 0u32;
    while i < 32u32
        invariant
            0 <= i <= 32,
            acc == spec_bitrev32_bits(x, i as nat),
        decreases 32u32 - i,
    {
        let shifted = x.wrapping_shr(i);
        let bit = shifted & 1u64;
        let rev_shift: u32 = 31u32 - i;
        let placed = bit.wrapping_shl(rev_shift);
        proof {
            assert(x.wrapping_shr(i) == (x >> (i as u64))) by (bit_vector) requires i < 32u32;
            assert(bit.wrapping_shl(rev_shift) == (bit << (rev_shift as u64))) by (bit_vector)
                requires rev_shift < 32u32;
        }
        acc = acc | placed;
        i = i + 1u32;
    }
    acc as i64
}

pub open spec fn spec_pow2(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1nat } else { 2nat * spec_pow2((k - 1) as nat) }
}

proof fn lemma_ceil_log2_pow2(n: nat, k: nat)
    requires
        n <= spec_pow2(k),
    ensures
        spec_ceil_log2(n) <= k,
    decreases k,
{
    if n <= 1 {
    } else {
        assert(k > 0);
        let prev = (k - 1) as nat;
        let half = ((n + 1) / 2) as nat;
        assert(half <= spec_pow2(prev));
        lemma_ceil_log2_pow2(half, prev);
    }
}

proof fn lemma_pow2_add(a: nat, b: nat)
    ensures
        spec_pow2(a + b) == spec_pow2(a) * spec_pow2(b),
    decreases a,
{
    if a == 0 {
        assert(spec_pow2(0nat) == 1nat);
        assert(1nat * spec_pow2(b) == spec_pow2(b)) by (nonlinear_arith);
    } else {
        assert(((a + b) - 1) as nat == ((a - 1) as nat) + b);
        lemma_pow2_add((a - 1) as nat, b);
        let p = spec_pow2((a - 1) as nat);
        let q = spec_pow2(b);
        assert(spec_pow2(a + b) == 2nat * spec_pow2(((a - 1) as nat) + b));
        assert(spec_pow2(a) == 2nat * p);
        assert(2nat * (p * q) == (2nat * p) * q) by (nonlinear_arith);
    }
}

proof fn lemma_u64_le_pow2_64(n: u64)
    ensures
        (n as nat) <= spec_pow2(64nat),
{
    assert(spec_pow2(0nat) == 1nat);
    assert(spec_pow2(1nat) == 2nat);
    assert(spec_pow2(2nat) == 4nat);
    assert(spec_pow2(3nat) == 8nat);
    assert(spec_pow2(4nat) == 16nat);
    lemma_pow2_add(4nat, 4nat);
    assert(spec_pow2(8nat) == 256nat);
    lemma_pow2_add(8nat, 8nat);
    assert(spec_pow2(16nat) == 65536nat);
    lemma_pow2_add(16nat, 16nat);
    assert(spec_pow2(32nat) == 0x1_0000_0000nat);
    lemma_pow2_add(32nat, 32nat);
    assert(spec_pow2(64nat) == 0x1_0000_0000_0000_0000nat);
}

pub fn ceil_log2_u64(n: u64) -> (out: u64)
    ensures
        out as nat == spec_ceil_log2(n as nat),
        out <= 64,
{
    proof {
        lemma_u64_le_pow2_64(n);
        lemma_ceil_log2_pow2(n as nat, 64nat);
    }
    let mut cur: u64 = n;
    let mut lg: u64 = 0u64;
    while cur > 1u64
        invariant
            lg + spec_ceil_log2(cur as nat) == spec_ceil_log2(n as nat),
            spec_ceil_log2(n as nat) <= 64,
            cur <= n,
        decreases cur,
    {
        let next: u64 = (cur / 2u64) + (cur % 2u64);
        proof {
            assert(next as int == (cur as int + 1) / 2);
            assert(next < cur);
            assert(spec_ceil_log2(cur as nat) == 1nat + spec_ceil_log2(next as nat));
        }
        cur = next;
        lg = lg + 1u64;
    }
    lg
}

// ============================================================================
// Section 2: Operators, Pre-Proved Universal Algebraic Rules & RelCost Simplifier
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum UnOpV1 {
    Copy,
    Neg,
    BitNot,
    LogNot,
    Abs,
    Popcnt,
    BitRev32,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BinOpV1 {
    Add,
    Sub,
    Mul,
    DivS,
    RemS,
    DivU,
    RemU,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    Eq,
    Ne,
    LtS,
    LeS,
    LtU,
    MinS,
    MaxS,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RedOp {
    Add,
    Mul,
    Xor,
    And,
    Or,
    MinS,
    MaxS,
}

pub open spec fn spec_eval_un(op: UnOpV1, x: i64) -> i64 {
    match op {
        UnOpV1::Copy => x,
        UnOpV1::Neg => (0i64).wrapping_sub(x),
        UnOpV1::BitNot => !x,
        UnOpV1::LogNot => if x == 0i64 { 1i64 } else { 0i64 },
        UnOpV1::Abs => if x >= 0i64 { x } else { (0i64).wrapping_sub(x) },
        UnOpV1::Popcnt => spec_popcnt_i64(x),
        UnOpV1::BitRev32 => spec_bitrev32_i64(x),
    }
}

pub open spec fn spec_eval_bin(op: BinOpV1, a: i64, b: i64) -> i64 {
    match op {
        BinOpV1::Add => spec_add_i64(a, b),
        BinOpV1::Sub => spec_sub_i64(a, b),
        BinOpV1::Mul => spec_mul_i64(a, b),
        BinOpV1::DivS => spec_div_s(a, b),
        BinOpV1::RemS => spec_rem_s(a, b),
        BinOpV1::DivU => spec_div_u(a, b),
        BinOpV1::RemU => spec_rem_u(a, b),
        BinOpV1::And => a & b,
        BinOpV1::Or => a | b,
        BinOpV1::Xor => a ^ b,
        BinOpV1::Shl => spec_shl_i64(a, b),
        BinOpV1::ShrU => spec_shr_u_i64(a, b),
        BinOpV1::ShrS => spec_shr_s_i64(a, b),
        BinOpV1::Eq => if a == b { 1i64 } else { 0i64 },
        BinOpV1::Ne => if a != b { 1i64 } else { 0i64 },
        BinOpV1::LtS => if a < b { 1i64 } else { 0i64 },
        BinOpV1::LeS => if a <= b { 1i64 } else { 0i64 },
        BinOpV1::LtU => if (a as u64) < (b as u64) { 1i64 } else { 0i64 },
        BinOpV1::MinS => if a < b { a } else { b },
        BinOpV1::MaxS => if a > b { a } else { b },
    }
}

pub open spec fn spec_red_identity(op: RedOp) -> i64 {
    match op {
        RedOp::Add => 0i64,
        RedOp::Mul => 1i64,
        RedOp::Xor => 0i64,
        RedOp::And => -1i64,
        RedOp::Or => 0i64,
        RedOp::MinS => i64::MAX,
        RedOp::MaxS => i64::MIN,
    }
}

pub open spec fn spec_eval_red(op: RedOp, a: i64, b: i64) -> i64 {
    match op {
        RedOp::Add => spec_add_i64(a, b),
        RedOp::Mul => spec_mul_i64(a, b),
        RedOp::Xor => a ^ b,
        RedOp::And => a & b,
        RedOp::Or => a | b,
        RedOp::MinS => if a < b { a } else { b },
        RedOp::MaxS => if a > b { a } else { b },
    }
}

pub fn eval_un(op: UnOpV1, x: i64) -> (out: i64)
    ensures
        out == spec_eval_un(op, x),
{
    match op {
        UnOpV1::Copy => x,
        UnOpV1::Neg => (0i64).wrapping_sub(x),
        UnOpV1::BitNot => !x,
        UnOpV1::LogNot => if x == 0i64 { 1i64 } else { 0i64 },
        UnOpV1::Abs => if x >= 0i64 { x } else { (0i64).wrapping_sub(x) },
        UnOpV1::Popcnt => popcnt_i64(x),
        UnOpV1::BitRev32 => bitrev32_i64(x),
    }
}

pub fn eval_bin(op: BinOpV1, a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_eval_bin(op, a, b),
{
    match op {
        BinOpV1::Add => a.wrapping_add(b),
        BinOpV1::Sub => a.wrapping_sub(b),
        BinOpV1::Mul => a.wrapping_mul(b),
        BinOpV1::DivS => total_div_s(a, b),
        BinOpV1::RemS => total_rem_s(a, b),
        BinOpV1::DivU => total_div_u(a, b),
        BinOpV1::RemU => total_rem_u(a, b),
        BinOpV1::And => a & b,
        BinOpV1::Or => a | b,
        BinOpV1::Xor => a ^ b,
        BinOpV1::Shl => total_shl_i64(a, b),
        BinOpV1::ShrU => total_shr_u_i64(a, b),
        BinOpV1::ShrS => total_shr_s_i64(a, b),
        BinOpV1::Eq => if a == b { 1i64 } else { 0i64 },
        BinOpV1::Ne => if a != b { 1i64 } else { 0i64 },
        BinOpV1::LtS => if a < b { 1i64 } else { 0i64 },
        BinOpV1::LeS => if a <= b { 1i64 } else { 0i64 },
        BinOpV1::LtU => if (a as u64) < (b as u64) { 1i64 } else { 0i64 },
        BinOpV1::MinS => if a < b { a } else { b },
        BinOpV1::MaxS => if a > b { a } else { b },
    }
}

pub fn red_identity(op: RedOp) -> (out: i64)
    ensures
        out == spec_red_identity(op),
{
    match op {
        RedOp::Add => 0i64,
        RedOp::Mul => 1i64,
        RedOp::Xor => 0i64,
        RedOp::And => -1i64,
        RedOp::Or => 0i64,
        RedOp::MinS => i64::MAX,
        RedOp::MaxS => i64::MIN,
    }
}

pub fn eval_red(op: RedOp, a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_eval_red(op, a, b),
{
    match op {
        RedOp::Add => a.wrapping_add(b),
        RedOp::Mul => a.wrapping_mul(b),
        RedOp::Xor => a ^ b,
        RedOp::And => a & b,
        RedOp::Or => a | b,
        RedOp::MinS => if a < b { a } else { b },
        RedOp::MaxS => if a > b { a } else { b },
    }
}

// --- Pre-proved universal algebraic identities (proved once, reused forever) ---

pub proof fn lemma_add_zero(x: i64)
    ensures spec_add_i64(x, 0i64) == x,
{
    assert(x.wrapping_add(0i64) == x) by (bit_vector);
}

pub proof fn lemma_sub_zero(x: i64)
    ensures spec_sub_i64(x, 0i64) == x,
{
    assert(x.wrapping_sub(0i64) == x) by (bit_vector);
}

pub proof fn lemma_sub_self(x: i64)
    ensures spec_sub_i64(x, x) == 0i64,
{
    assert(x.wrapping_sub(x) == 0i64) by (bit_vector);
}

pub proof fn lemma_mul_one(x: i64)
    ensures spec_mul_i64(x, 1i64) == x,
{
    assert(x.wrapping_mul(1i64) == x) by (bit_vector);
}

pub proof fn lemma_mul_zero(x: i64)
    ensures spec_mul_i64(x, 0i64) == 0i64,
{
    assert(x.wrapping_mul(0i64) == 0i64) by (bit_vector);
}

pub proof fn lemma_xor_self(x: i64)
    ensures (x ^ x) == 0i64,
{
    assert((x ^ x) == 0i64) by (bit_vector);
}

pub proof fn lemma_xor_zero(x: i64)
    ensures (x ^ 0i64) == x,
{
    assert((x ^ 0i64) == x) by (bit_vector);
}

pub proof fn lemma_and_zero(x: i64)
    ensures (x & 0i64) == 0i64,
{
    assert((x & 0i64) == 0i64) by (bit_vector);
}

pub proof fn lemma_or_zero(x: i64)
    ensures (x | 0i64) == x,
{
    assert((x | 0i64) == x) by (bit_vector);
}

pub proof fn lemma_and_self(x: i64)
    ensures (x & x) == x,
{
    assert((x & x) == x) by (bit_vector);
}

pub proof fn lemma_or_self(x: i64)
    ensures (x | x) == x,
{
    assert((x | x) == x) by (bit_vector);
}

pub proof fn lemma_add_comm(a: i64, b: i64)
    ensures spec_add_i64(a, b) == spec_add_i64(b, a),
{
    assert(a.wrapping_add(b) == b.wrapping_add(a)) by (bit_vector);
}

pub proof fn lemma_mul_comm(a: i64, b: i64)
    ensures spec_mul_i64(a, b) == spec_mul_i64(b, a),
{
    assert(a.wrapping_mul(b) == b.wrapping_mul(a)) by (bit_vector);
}

pub proof fn lemma_add_assoc(a: i64, b: i64, c: i64)
    ensures spec_add_i64(spec_add_i64(a, b), c) == spec_add_i64(a, spec_add_i64(b, c)),
{
    assert(a.wrapping_add(b).wrapping_add(c) == a.wrapping_add(b.wrapping_add(c))) by (bit_vector);
}

pub proof fn lemma_mul_two_eq_add(x: i64)
    ensures spec_mul_i64(x, 2i64) == spec_add_i64(x, x),
{
    assert(x.wrapping_mul(2i64) == x.wrapping_add(x)) by (bit_vector);
}

pub proof fn lemma_and_dist_xor(x: i64, y: i64, z: i64)
    ensures (x & (y ^ z)) == ((x & y) ^ (x & z)),
{
    assert((x & (y ^ z)) == ((x & y) ^ (x & z))) by (bit_vector);
}

// --- Commutative Monoid Library for `RedOp` & Formal `Reduce`/`Scan` Fold Theory ---

pub proof fn lemma_xor_comm(a: i64, b: i64)
    ensures (a ^ b) == (b ^ a),
{
    assert((a ^ b) == (b ^ a)) by (bit_vector);
}

pub proof fn lemma_xor_assoc(a: i64, b: i64, c: i64)
    ensures ((a ^ b) ^ c) == (a ^ (b ^ c)),
{
    assert(((a ^ b) ^ c) == (a ^ (b ^ c))) by (bit_vector);
}

pub proof fn lemma_and_comm(a: i64, b: i64)
    ensures (a & b) == (b & a),
{
    assert((a & b) == (b & a)) by (bit_vector);
}

pub proof fn lemma_and_assoc(a: i64, b: i64, c: i64)
    ensures ((a & b) & c) == (a & (b & c)),
{
    assert(((a & b) & c) == (a & (b & c))) by (bit_vector);
}

pub proof fn lemma_and_neg_one(x: i64)
    ensures (x & -1i64) == x,
{
    assert((x & -1i64) == x) by (bit_vector);
}

pub proof fn lemma_or_comm(a: i64, b: i64)
    ensures (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_or_assoc(a: i64, b: i64, c: i64)
    ensures ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

/// Exact congruence of 64-bit signed wrapping multiplication modulo `2^64` (zero bit-blasting).
proof fn lemma_wrapping_mul_congruent_mod_2p64(a: i64, b: i64) -> (k: int)
    ensures
        (spec_mul_i64(a, b) as int) == (a as int) * (b as int) - k * 0x1_0000_0000_0000_0000int,
{
    let m: int = 0x1_0000_0000_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;
    let p: int = (a as int) * (b as int);
    let r: int = p % m;
    let q: int = p / m;
    assert(p == q * m + r && 0 <= r < m) by (nonlinear_arith)
        requires p == (a as int) * (b as int), m == 0x1_0000_0000_0000_0000int, q == p / m, r == p % m;
    let prod = a.wrapping_mul(b);
    assert(prod as int == if r < half { r } else { r - m });
    if r < half {
        assert((prod as int) == p - q * m);
        q
    } else {
        let k = q + 1;
        assert((prod as int) == p - k * m) by (nonlinear_arith)
            requires prod as int == r - m, p == q * m + r, k == q + 1;
        k
    }
}

/// 64-bit wrapping multiplication associativity via exact integer arithmetic modulo `2^64`.
pub proof fn lemma_mul_assoc(a: i64, b: i64, c: i64)
    ensures spec_mul_i64(spec_mul_i64(a, b), c) == spec_mul_i64(a, spec_mul_i64(b, c)),
{
    let m: int = 0x1_0000_0000_0000_0000int;
    let ab = spec_mul_i64(a, b);
    let bc = spec_mul_i64(b, c);
    let lhs = spec_mul_i64(ab, c);
    let rhs = spec_mul_i64(a, bc);

    let k1 = lemma_wrapping_mul_congruent_mod_2p64(a, b);
    let k2 = lemma_wrapping_mul_congruent_mod_2p64(ab, c);
    let k3 = lemma_wrapping_mul_congruent_mod_2p64(b, c);
    let k4 = lemma_wrapping_mul_congruent_mod_2p64(a, bc);

    let kd: int = (a as int) * k3 + k4 - (k1 * (c as int) + k2);
    assert((lhs as int) - (rhs as int) == kd * m) by (nonlinear_arith)
        requires
            (ab as int) == (a as int) * (b as int) - k1 * m,
            (lhs as int) == (ab as int) * (c as int) - k2 * m,
            (bc as int) == (b as int) * (c as int) - k3 * m,
            (rhs as int) == (a as int) * (bc as int) - k4 * m,
            kd == (a as int) * k3 + k4 - (k1 * (c as int) + k2);
    assert(kd == 0) by (nonlinear_arith)
        requires
            (lhs as int) - (rhs as int) == kd * m,
            m == 0x1_0000_0000_0000_0000int,
            -0x8000_0000_0000_0000int <= (lhs as int) < 0x8000_0000_0000_0000int,
            -0x8000_0000_0000_0000int <= (rhs as int) < 0x8000_0000_0000_0000int;
    assert(lhs == rhs);
}

/// Associativity for every `RedOp` monoid (`Add`, `Mul`, `Xor`, `And`, `Or`, `MinS`, `MaxS`).
pub proof fn lemma_red_assoc(op: RedOp, a: i64, b: i64, c: i64)
    ensures
        spec_eval_red(op, spec_eval_red(op, a, b), c)
            == spec_eval_red(op, a, spec_eval_red(op, b, c)),
{
    match op {
        RedOp::Add => lemma_add_assoc(a, b, c),
        RedOp::Mul => lemma_mul_assoc(a, b, c),
        RedOp::Xor => lemma_xor_assoc(a, b, c),
        RedOp::And => lemma_and_assoc(a, b, c),
        RedOp::Or => lemma_or_assoc(a, b, c),
        RedOp::MinS => {}
        RedOp::MaxS => {}
    }
}

/// Commutativity for every `RedOp` monoid.
pub proof fn lemma_red_comm(op: RedOp, a: i64, b: i64)
    ensures
        spec_eval_red(op, a, b) == spec_eval_red(op, b, a),
{
    match op {
        RedOp::Add => lemma_add_comm(a, b),
        RedOp::Mul => lemma_mul_comm(a, b),
        RedOp::Xor => lemma_xor_comm(a, b),
        RedOp::And => lemma_and_comm(a, b),
        RedOp::Or => lemma_or_comm(a, b),
        RedOp::MinS => {}
        RedOp::MaxS => {}
    }
}

/// Left and right identity for every `RedOp` monoid.
pub proof fn lemma_red_identity(op: RedOp, a: i64)
    ensures
        spec_eval_red(op, spec_red_identity(op), a) == a,
        spec_eval_red(op, a, spec_red_identity(op)) == a,
{
    match op {
        RedOp::Add => {
            lemma_add_zero(a);
            lemma_add_comm(0i64, a);
        }
        RedOp::Mul => {
            lemma_mul_one(a);
            lemma_mul_comm(1i64, a);
        }
        RedOp::Xor => {
            lemma_xor_zero(a);
            lemma_xor_comm(0i64, a);
        }
        RedOp::And => {
            lemma_and_neg_one(a);
            lemma_and_comm(-1i64, a);
        }
        RedOp::Or => {
            lemma_or_zero(a);
            lemma_or_comm(0i64, a);
        }
        RedOp::MinS => {}
        RedOp::MaxS => {}
    }
}

/// Canonical left fold of a sequence under a `RedOp` monoid.
pub open spec fn spec_fold(op: RedOp, s: Seq<i64>) -> i64
    decreases s.len(),
{
    if s.len() == 0 {
        spec_red_identity(op)
    } else {
        spec_eval_red(op, spec_fold(op, s.drop_last()), s.last())
    }
}

pub proof fn lemma_fold_push(op: RedOp, s: Seq<i64>, x: i64)
    ensures
        spec_fold(op, s.push(x)) == spec_eval_red(op, spec_fold(op, s), x),
{
    let sp = s.push(x);
    assert(sp.len() == s.len() + 1);
    assert(sp.drop_last() =~= s);
    assert(sp.last() == x);
}

/// Fundamental monoid split theorem (formal soundness license for O(log n)-span
/// tree reductions and Blelloch parallel prefix scans).
pub proof fn lemma_fold_split(op: RedOp, s: Seq<i64>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        spec_fold(op, s) == spec_eval_red(op, spec_fold(op, s.take(k)), spec_fold(op, s.skip(k))),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.take(k) =~= s);
        assert(s.skip(k).len() == 0);
        lemma_red_identity(op, spec_fold(op, s));
    } else {
        let init = s.drop_last();
        let last = s.last();
        assert(init.take(k) =~= s.take(k));
        assert(s.skip(k).drop_last() =~= init.skip(k));
        assert(s.skip(k).last() == last);
        lemma_fold_split(op, init, k);
        lemma_red_assoc(op, spec_fold(op, s.take(k)), spec_fold(op, init.skip(k)), last);
    }
}

/// Cons lemma: prepending an element `x` to `s` folds as `op(x, spec_fold(op, s))`.
pub proof fn lemma_fold_cons(op: RedOp, x: i64, s: Seq<i64>)
    ensures
        spec_fold(op, seq![x] + s) == spec_eval_red(op, x, spec_fold(op, s)),
{
    let one = seq![x];
    let xs = one + s;
    assert(xs.take(1) =~= one);
    assert(xs.skip(1) =~= s);
    lemma_fold_split(op, xs, 1);
    assert(one =~= Seq::<i64>::empty().push(x));
    lemma_fold_push(op, Seq::empty(), x);
    lemma_red_identity(op, x);
}

/// Padded input sequence for `Scan`: reads `src[i]` when in bounds, else `spec_red_identity(op)`.
pub open spec fn spec_scan_input(src_seq: Seq<i64>, dst_len: int, op: RedOp) -> Seq<i64> {
    Seq::new(
        dst_len as nat,
        |i: int| if i < src_seq.len() { src_seq[i] } else { spec_red_identity(op) },
    )
}

/// Exact element-wise mathematical meaning of `Scan` at output index `i` across all 4 modes
/// (`inclusive` x `reverse`).
pub open spec fn spec_scan_elem_result(
    src_seq: Seq<i64>,
    dst_len: int,
    op: RedOp,
    inclusive: bool,
    reverse: bool,
    i: int,
) -> i64 {
    let padded = spec_scan_input(src_seq, dst_len, op);
    if !reverse {
        if inclusive {
            spec_fold(op, padded.subrange(0, i + 1))
        } else {
            spec_fold(op, padded.subrange(0, i))
        }
    } else {
        if inclusive {
            spec_fold(op, padded.subrange(i, dst_len))
        } else {
            spec_fold(op, padded.subrange(i + 1, dst_len))
        }
    }
}

// --- Honest Non-Zero RelCost Model & Monotonic Scalar Peephole Optimizer ---

pub open spec fn spec_bin_cost(op: BinOpV1) -> nat {
    match op {
        BinOpV1::DivS | BinOpV1::RemS | BinOpV1::DivU | BinOpV1::RemU => 3nat,
        _ => 2nat,
    }
}

pub open spec fn spec_un_cost(op: UnOpV1) -> nat {
    match op {
        UnOpV1::Copy => 1nat,
        UnOpV1::Popcnt | UnOpV1::BitRev32 => 3nat,
        _ => 2nat,
    }
}

pub open spec fn spec_op_scalar_cost(op: OpV1) -> nat {
    match op {
        OpV1::SetConst { .. } => 1nat,
        OpV1::SetUn { op: uop, .. } => spec_un_cost(uop),
        OpV1::SetBin { op: bop, .. } => spec_bin_cost(bop),
        OpV1::SetBinImm { op: bop, .. } => spec_bin_cost(bop),
        OpV1::SetSelect { .. } => 2nat,
        OpV1::SetRegionLen { .. } => 1nat,
        _ => 1nat,
    }
}

/// Peephole-simplify a single scalar `OpV1` using pre-proved identities,
/// proving BOTH semantic equivalence AND honest RelCost non-increase (`cost(out) <= cost(op)`).
pub fn simplify_scalar_op(op: OpV1) -> (out: OpV1)
    ensures
        spec_op_scalar_cost(out) <= spec_op_scalar_cost(op),
        spec_op_reads_mask(out) == spec_op_reads_mask(op),
        spec_op_writes_mask(out) == spec_op_writes_mask(op),
        forall|regs: Seq<i64>| regs.len() == MAX_REGS ==>
            spec_eval_scalar_op(out, regs) == spec_eval_scalar_op(op, regs),
{
    match op {
        OpV1::SetBinImm { dst, op: bop, a, imm } => {
            match bop {
                BinOpV1::Add if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_add_zero(regs[a as int]);
                            } else {
                                lemma_add_zero(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::Sub if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_sub_zero(regs[a as int]);
                            } else {
                                lemma_sub_zero(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::Mul if imm == 1i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_mul_one(regs[a as int]);
                            } else {
                                lemma_mul_one(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::Mul if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetConst { dst, val: 0i64 }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_mul_zero(regs[a as int]);
                            } else {
                                lemma_mul_zero(0i64);
                            }
                        };
                    }
                    OpV1::SetConst { dst, val: 0i64 }
                }
                BinOpV1::Xor if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_xor_zero(regs[a as int]);
                            } else {
                                lemma_xor_zero(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::And if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetConst { dst, val: 0i64 }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_and_zero(regs[a as int]);
                            } else {
                                lemma_and_zero(0i64);
                            }
                        };
                    }
                    OpV1::SetConst { dst, val: 0i64 }
                }
                BinOpV1::Or if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_or_zero(regs[a as int]);
                            } else {
                                lemma_or_zero(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                _ => op,
            }
        }
        OpV1::SetBin { dst, op: bop, a, b } if a == b => {
            match bop {
                BinOpV1::Sub => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetConst { dst, val: 0i64 }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_sub_self(regs[a as int]);
                            } else {
                                lemma_sub_self(0i64);
                            }
                        };
                    }
                    OpV1::SetConst { dst, val: 0i64 }
                }
                BinOpV1::Xor => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetConst { dst, val: 0i64 }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_xor_self(regs[a as int]);
                            } else {
                                lemma_xor_self(0i64);
                            }
                        };
                    }
                    OpV1::SetConst { dst, val: 0i64 }
                }
                BinOpV1::And => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_and_self(regs[a as int]);
                            } else {
                                lemma_and_self(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::Or => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_or_self(regs[a as int]);
                            } else {
                                lemma_or_self(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::MinS | BinOpV1::MaxS => {
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                _ => op,
            }
        }
        OpV1::SetSelect { dst, cond: _, t, f } if t == f => {
            OpV1::SetUn { dst, op: UnOpV1::Copy, src: t }
        }
        _ => op,
    }
}

// ============================================================================
// Section 3: Multi-Region Memory Layout & Closed Total IR v1 Operator Set
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RegionDesc {
    pub offset: usize,
    pub len: usize,
}

#[derive(Copy, Clone, PartialEq, Eq)]
#[allow(inconsistent_fields)]
pub enum OpV1 {
    // Pure scalar ops (reads_mask = 0, writes_mask = 0)
    SetConst { dst: u8, val: i64 },
    SetUn { dst: u8, op: UnOpV1, src: u8 },
    SetBin { dst: u8, op: BinOpV1, a: u8, b: u8 },
    SetBinImm { dst: u8, op: BinOpV1, a: u8, imm: i64 },
    SetSelect { dst: u8, cond: u8, t: u8, f: u8 },
    SetRegionLen { dst: u8, region: u8 },

    // Total single-element region ops (OOB read -> 0, OOB write/swap -> no-op)
    Load { dst: u8, region: u8, idx_reg: u8 },
    Store { region: u8, idx_reg: u8, val_reg: u8 },
    Swap { region: u8, idx_a_reg: u8, idx_b_reg: u8 },

    // Data-parallel region operators (explicit footprint + O(1) or O(log n) span!)
    Fill { dst: u8, val_reg: u8 },
    MapUn { dst: u8, src: u8, op: UnOpV1 },
    MapBin { dst: u8, a: u8, b: u8, op: BinOpV1 },
    Reduce { dst_reg: u8, src: u8, op: RedOp },
    Scan { dst: u8, src: u8, op: RedOp, inclusive: bool, reverse: bool },
    Gather { dst: u8, table: u8, idx: u8 },
    Scatter { dst: u8, idx: u8, val: u8 },
    Compact { dst: u8, dst_len_reg: u8, src: u8, mask: u8 },
    SortBy { key: u8, payload: u8, has_payload: bool, tag: u8 },

    // Structured control flow (strictly nested in flat `&[OpV1]`, ZERO backward jumps)
    If { cond_reg: u8, then_len: u16, else_len: u16 },
    Repeat { fuel: u32, cond_reg: u8, body_len: u16 },
}

pub open spec fn spec_reg_get(regs: Seq<i64>, r: u8) -> i64 {
    if (r as int) < regs.len() { regs[r as int] } else { 0i64 }
}

pub open spec fn spec_eval_scalar_op(op: OpV1, regs: Seq<i64>) -> Option<(u8, i64)> {
    match op {
        OpV1::SetConst { dst, val } => Some((dst, val)),
        OpV1::SetUn { dst, op: uop, src } => Some((dst, spec_eval_un(uop, spec_reg_get(regs, src)))),
        OpV1::SetBin { dst, op: bop, a, b } =>
            Some((dst, spec_eval_bin(bop, spec_reg_get(regs, a), spec_reg_get(regs, b)))),
        OpV1::SetBinImm { dst, op: bop, a, imm } =>
            Some((dst, spec_eval_bin(bop, spec_reg_get(regs, a), imm))),
        OpV1::SetSelect { dst, cond, t, f } =>
            Some((dst, if spec_reg_get(regs, cond) != 0i64 { spec_reg_get(regs, t) } else { spec_reg_get(regs, f) })),
        _ => None,
    }
}

pub open spec fn spec_region_bit(r: u8) -> u16 {
    if (r as int) < MAX_REGIONS {
        (1u16 << (r as u16))
    } else {
        0u16
    }
}

pub fn region_bit(r: u8) -> (out: u16)
    ensures
        out == spec_region_bit(r),
{
    if (r as usize) < MAX_REGIONS {
        let su: u32 = r as u32;
        let out = 1u16.wrapping_shl(su);
        proof {
            assert(1u16.wrapping_shl(su) == (1u16 << (su as u16))) by (bit_vector)
                requires su < 16u32;
        }
        out
    } else {
        0u16
    }
}

pub open spec fn spec_op_reads_mask(op: OpV1) -> u16 {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Store { .. }
        | OpV1::Fill { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u16,
        OpV1::Load { region, .. } => spec_region_bit(region),
        OpV1::Swap { region, .. } => spec_region_bit(region),
        OpV1::MapUn { src, .. } => spec_region_bit(src),
        OpV1::MapBin { a, b, .. } => spec_region_bit(a) | spec_region_bit(b),
        OpV1::Reduce { src, .. } => spec_region_bit(src),
        OpV1::Scan { src, .. } => spec_region_bit(src),
        OpV1::Gather { table, idx, .. } => spec_region_bit(table) | spec_region_bit(idx),
        OpV1::Scatter { idx, val, .. } => spec_region_bit(idx) | spec_region_bit(val),
        OpV1::Compact { src, mask, .. } => spec_region_bit(src) | spec_region_bit(mask),
        OpV1::SortBy { key, payload, has_payload, tag } =>
            if has_payload {
                spec_region_bit(key) | spec_region_bit(payload) | spec_region_bit(tag)
            } else {
                spec_region_bit(key) | spec_region_bit(tag)
            },
    }
}

pub open spec fn spec_op_writes_mask(op: OpV1) -> u16 {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Reduce { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u16,
        OpV1::Store { region, .. } => spec_region_bit(region),
        OpV1::Swap { region, .. } => spec_region_bit(region),
        OpV1::Fill { dst, .. } => spec_region_bit(dst),
        OpV1::MapUn { dst, .. } => spec_region_bit(dst),
        OpV1::MapBin { dst, .. } => spec_region_bit(dst),
        OpV1::Scan { dst, .. } => spec_region_bit(dst),
        OpV1::Gather { dst, .. } => spec_region_bit(dst),
        OpV1::Scatter { dst, .. } => spec_region_bit(dst),
        OpV1::Compact { dst, .. } => spec_region_bit(dst),
        OpV1::SortBy { key, payload, has_payload, tag } =>
            if has_payload {
                spec_region_bit(key) | spec_region_bit(payload) | spec_region_bit(tag)
            } else {
                spec_region_bit(key) | spec_region_bit(tag)
            },
    }
}

pub fn op_reads_mask(op: OpV1) -> (out: u16)
    ensures out == spec_op_reads_mask(op),
{
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Store { .. }
        | OpV1::Fill { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u16,
        OpV1::Load { region, .. } => region_bit(region),
        OpV1::Swap { region, .. } => region_bit(region),
        OpV1::MapUn { src, .. } => region_bit(src),
        OpV1::MapBin { a, b, .. } => region_bit(a) | region_bit(b),
        OpV1::Reduce { src, .. } => region_bit(src),
        OpV1::Scan { src, .. } => region_bit(src),
        OpV1::Gather { table, idx, .. } => region_bit(table) | region_bit(idx),
        OpV1::Scatter { idx, val, .. } => region_bit(idx) | region_bit(val),
        OpV1::Compact { src, mask, .. } => region_bit(src) | region_bit(mask),
        OpV1::SortBy { key, payload, has_payload, tag } =>
            if has_payload {
                region_bit(key) | region_bit(payload) | region_bit(tag)
            } else {
                region_bit(key) | region_bit(tag)
            },
    }
}

pub fn op_writes_mask(op: OpV1) -> (out: u16)
    ensures out == spec_op_writes_mask(op),
{
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Reduce { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u16,
        OpV1::Store { region, .. } => region_bit(region),
        OpV1::Swap { region, .. } => region_bit(region),
        OpV1::Fill { dst, .. } => region_bit(dst),
        OpV1::MapUn { dst, .. } => region_bit(dst),
        OpV1::MapBin { dst, .. } => region_bit(dst),
        OpV1::Scan { dst, .. } => region_bit(dst),
        OpV1::Gather { dst, .. } => region_bit(dst),
        OpV1::Scatter { dst, .. } => region_bit(dst),
        OpV1::Compact { dst, .. } => region_bit(dst),
        OpV1::SortBy { key, payload, has_payload, tag } =>
            if has_payload {
                region_bit(key) | region_bit(payload) | region_bit(tag)
            } else {
                region_bit(key) | region_bit(tag)
            },
    }
}

pub open spec fn spec_regions_disjoint_pair(a: RegionDesc, b: RegionDesc) -> bool {
    a.len == 0 || b.len == 0
        || (a.offset as int + a.len as int <= b.offset as int)
        || (b.offset as int + b.len as int <= a.offset as int)
}

pub open spec fn spec_regions_wf(regions: Seq<RegionDesc>, mem_len: int) -> bool {
    &&& regions.len() == MAX_REGIONS
    &&& forall|r: int| 0 <= r < MAX_REGIONS ==> {
        &&& regions[r].len <= MAX_REGION_LEN
        &&& (regions[r].offset as int) + (regions[r].len as int) <= mem_len
    }
    &&& forall|r1: int, r2: int| 0 <= r1 < MAX_REGIONS && 0 <= r2 < MAX_REGIONS && r1 != r2 ==>
        spec_regions_disjoint_pair(regions[r1], regions[r2])
}

pub fn check_regions_wf(regions: &[RegionDesc; MAX_REGIONS], mem_len: usize) -> (ok: bool)
    ensures
        ok <==> spec_regions_wf(regions@, mem_len as int),
{
    let mut r: usize = 0;
    while r < MAX_REGIONS
        invariant
            0 <= r <= MAX_REGIONS,
            forall|k: int| 0 <= k < r ==> {
                &&& regions@[k].len <= MAX_REGION_LEN
                &&& (regions@[k].offset as int) + (regions@[k].len as int) <= mem_len as int
            },
        decreases MAX_REGIONS - r,
    {
        let rd = regions[r];
        if rd.len > MAX_REGION_LEN || rd.offset > mem_len || rd.len > mem_len - rd.offset {
            return false;
        }
        r = r + 1;
    }

    let mut r1: usize = 0;
    while r1 < MAX_REGIONS
        invariant
            0 <= r1 <= MAX_REGIONS,
            forall|k: int| 0 <= k < MAX_REGIONS ==> {
                &&& regions@[k].len <= MAX_REGION_LEN
                &&& (regions@[k].offset as int) + (regions@[k].len as int) <= mem_len as int
            },
            forall|a: int, b: int| 0 <= a < r1 && 0 <= b < MAX_REGIONS && a != b ==>
                spec_regions_disjoint_pair(regions@[a], regions@[b]),
        decreases MAX_REGIONS - r1,
    {
        let mut r2: usize = 0;
        while r2 < MAX_REGIONS
            invariant
                0 <= r1 < MAX_REGIONS,
                0 <= r2 <= MAX_REGIONS,
                forall|k: int| 0 <= k < MAX_REGIONS ==> {
                    &&& regions@[k].len <= MAX_REGION_LEN
                    &&& (regions@[k].offset as int) + (regions@[k].len as int) <= mem_len as int
                },
                forall|a: int, b: int| 0 <= a < r1 && 0 <= b < MAX_REGIONS && a != b ==>
                    spec_regions_disjoint_pair(regions@[a], regions@[b]),
                forall|b: int| 0 <= b < r2 && r1 as int != b ==>
                    spec_regions_disjoint_pair(regions@[r1 as int], regions@[b]),
            decreases MAX_REGIONS - r2,
        {
            if r1 != r2 {
                let a = regions[r1];
                let b = regions[r2];
                let ok_pair = a.len == 0 || b.len == 0
                    || (a.offset + a.len <= b.offset)
                    || (b.offset + b.len <= a.offset);
                if !ok_pair {
                    proof {
                        assert(!spec_regions_disjoint_pair(regions@[r1 as int], regions@[r2 as int]));
                    }
                    return false;
                }
            }
            r2 = r2 + 1;
        }
        r1 = r1 + 1;
    }
    true
}

/// Memory preservation predicate: every region `r` whose bit is NOT in `mask` is untouched.
pub open spec fn spec_region_elem(regions: Seq<RegionDesc>, mem: Seq<i64>, r: int, k: int) -> i64 {
    mem[regions[r].offset as int + k]
}

pub open spec fn spec_region_seq(regions: Seq<RegionDesc>, mem: Seq<i64>, r: int) -> Seq<i64> {
    mem.subrange(regions[r].offset as int, regions[r].offset as int + regions[r].len as int)
}

pub open spec fn spec_unmasked_preserved(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    mask: u16,
) -> bool {
    &&& new_mem.len() == old_mem.len()
    &&& forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (mask & spec_region_bit(r as u8)) == 0u16
        && 0 <= k < regions[r].len as int
        ==> #[trigger] spec_region_elem(regions, new_mem, r, k)
            == spec_region_elem(regions, old_mem, r, k)
}

proof fn lemma_region_bit_disjoint(r1: u8, r2: u8)
    requires
        (r1 as int) < MAX_REGIONS,
        (r2 as int) < MAX_REGIONS,
        r1 != r2,
    ensures
        (spec_region_bit(r1) & spec_region_bit(r2)) == 0u16,
{
    assert(((1u16 << (r1 as u16)) & (1u16 << (r2 as u16))) == 0u16) by (bit_vector)
        requires r1 < 16u8, r2 < 16u8, r1 != r2;
}

proof fn lemma_mask_sub_zero(m_small: u16, m_big: u16, bit: u16)
    requires
        (m_small & (!m_big)) == 0u16,
        (m_big & bit) == 0u16,
    ensures
        (m_small & bit) == 0u16,
{
    assert((m_small & bit) == 0u16) by (bit_vector)
        requires (m_small & (!m_big)) == 0u16, (m_big & bit) == 0u16;
}

proof fn lemma_mask_or_contains_left(a: u16, b: u16)
    ensures
        (a & (!(a | b))) == 0u16,
        (b & (!(a | b))) == 0u16,
{
    assert((a & (!(a | b))) == 0u16 && (b & (!(a | b))) == 0u16) by (bit_vector);
}

proof fn lemma_unmasked_trans(
    regions: Seq<RegionDesc>,
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    mask1: u16,
    mask2: u16,
    mask_all: u16,
)
    requires
        spec_unmasked_preserved(regions, m0, m1, mask1),
        spec_unmasked_preserved(regions, m1, m2, mask2),
        (mask1 & (!mask_all)) == 0u16,
        (mask2 & (!mask_all)) == 0u16,
    ensures
        spec_unmasked_preserved(regions, m0, m2, mask_all),
{
    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (mask_all & spec_region_bit(r as u8)) == 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, m2, r, k) == spec_region_elem(regions, m0, r, k)
    by {
        let bit = spec_region_bit(r as u8);
        lemma_mask_sub_zero(mask1, mask_all, bit);
        lemma_mask_sub_zero(mask2, mask_all, bit);
        assert(spec_region_elem(regions, m1, r, k) == spec_region_elem(regions, m0, r, k));
        assert(spec_region_elem(regions, m2, r, k) == spec_region_elem(regions, m1, r, k));
    };
}

proof fn lemma_write_only_in_region_preserves_unmasked(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    wr: u8,
)
    requires
        spec_regions_wf(regions, old_mem.len() as int),
        new_mem.len() == old_mem.len(),
        (wr as int) < MAX_REGIONS,
        forall|idx: int| 0 <= idx < old_mem.len()
            && !(regions[wr as int].offset as int <= idx && idx < regions[wr as int].offset as int + regions[wr as int].len as int)
            ==> new_mem[idx] == old_mem[idx],
    ensures
        spec_unmasked_preserved(regions, old_mem, new_mem, spec_region_bit(wr)),
{
    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (spec_region_bit(wr) & spec_region_bit(r as u8)) == 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, new_mem, r, k) == spec_region_elem(regions, old_mem, r, k)
    by {
        if r == wr as int {
            assert(((1u16 << (wr as u16)) & (1u16 << (wr as u16))) != 0u16) by (bit_vector)
                requires wr < 16u8;
        }
        assert(r != wr as int);
        assert(spec_regions_disjoint_pair(regions[wr as int], regions[r]));
        let idx = regions[r].offset as int + k;
        assert(!(regions[wr as int].offset as int <= idx && idx < regions[wr as int].offset as int + regions[wr as int].len as int));
    };
}

proof fn lemma_write_only_in_two_regions_preserves_unmasked(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    w1: u8,
    w2: u8,
)
    requires
        spec_regions_wf(regions, old_mem.len() as int),
        new_mem.len() == old_mem.len(),
        (w1 as int) < MAX_REGIONS,
        (w2 as int) < MAX_REGIONS,
        forall|idx: int| 0 <= idx < old_mem.len()
            && !(regions[w1 as int].offset as int <= idx && idx < regions[w1 as int].offset as int + regions[w1 as int].len as int)
            && !(regions[w2 as int].offset as int <= idx && idx < regions[w2 as int].offset as int + regions[w2 as int].len as int)
            ==> new_mem[idx] == old_mem[idx],
    ensures
        spec_unmasked_preserved(regions, old_mem, new_mem, spec_region_bit(w1) | spec_region_bit(w2)),
{
    let m = spec_region_bit(w1) | spec_region_bit(w2);
    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (m & spec_region_bit(r as u8)) == 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, new_mem, r, k) == spec_region_elem(regions, old_mem, r, k)
    by {
        if r == w1 as int {
            assert((((1u16 << (w1 as u16)) | (1u16 << (w2 as u16))) & (1u16 << (w1 as u16))) != 0u16)
                by (bit_vector) requires w1 < 16u8, w2 < 16u8;
        }
        if r == w2 as int {
            assert((((1u16 << (w1 as u16)) | (1u16 << (w2 as u16))) & (1u16 << (w2 as u16))) != 0u16)
                by (bit_vector) requires w1 < 16u8, w2 < 16u8;
        }
        assert(r != w1 as int && r != w2 as int);
        assert(spec_regions_disjoint_pair(regions[w1 as int], regions[r]));
        assert(spec_regions_disjoint_pair(regions[w2 as int], regions[r]));
    };
}

proof fn lemma_write_only_in_three_regions_preserves_unmasked(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    w1: u8,
    w2: u8,
    w3: u8,
)
    requires
        spec_regions_wf(regions, old_mem.len() as int),
        new_mem.len() == old_mem.len(),
        (w1 as int) < MAX_REGIONS,
        (w2 as int) < MAX_REGIONS,
        (w3 as int) < MAX_REGIONS,
        forall|idx: int| 0 <= idx < old_mem.len()
            && !(regions[w1 as int].offset as int <= idx && idx < regions[w1 as int].offset as int + regions[w1 as int].len as int)
            && !(regions[w2 as int].offset as int <= idx && idx < regions[w2 as int].offset as int + regions[w2 as int].len as int)
            && !(regions[w3 as int].offset as int <= idx && idx < regions[w3 as int].offset as int + regions[w3 as int].len as int)
            ==> new_mem[idx] == old_mem[idx],
    ensures
        spec_unmasked_preserved(
            regions,
            old_mem,
            new_mem,
            spec_region_bit(w1) | spec_region_bit(w2) | spec_region_bit(w3),
        ),
{
    let m = spec_region_bit(w1) | spec_region_bit(w2) | spec_region_bit(w3);
    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (m & spec_region_bit(r as u8)) == 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, new_mem, r, k) == spec_region_elem(regions, old_mem, r, k)
    by {
        if r == w1 as int {
            assert(((((1u16 << (w1 as u16)) | (1u16 << (w2 as u16))) | (1u16 << (w3 as u16))) & (1u16 << (w1 as u16))) != 0u16)
                by (bit_vector) requires w1 < 16u8, w2 < 16u8, w3 < 16u8;
        }
        if r == w2 as int {
            assert(((((1u16 << (w1 as u16)) | (1u16 << (w2 as u16))) | (1u16 << (w3 as u16))) & (1u16 << (w2 as u16))) != 0u16)
                by (bit_vector) requires w1 < 16u8, w2 < 16u8, w3 < 16u8;
        }
        if r == w3 as int {
            assert(((((1u16 << (w1 as u16)) | (1u16 << (w2 as u16))) | (1u16 << (w3 as u16))) & (1u16 << (w3 as u16))) != 0u16)
                by (bit_vector) requires w1 < 16u8, w2 < 16u8, w3 < 16u8;
        }
        assert(r != w1 as int && r != w2 as int && r != w3 as int);
        assert(spec_regions_disjoint_pair(regions[w1 as int], regions[r]));
        assert(spec_regions_disjoint_pair(regions[w2 as int], regions[r]));
        assert(spec_regions_disjoint_pair(regions[w3 as int], regions[r]));
    };
}

// ============================================================================
// Section 4: CerCo + Parallel `(Work W, Span D)` Certificate & Validator
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ProgCert {
    pub reads_mask: u16,
    pub writes_mask: u16,
    pub work_bound: u64,
    pub span_bound: u64,
}

pub open spec fn spec_op_single_work(op: OpV1, regions: Seq<RegionDesc>) -> nat {
    match op {
        OpV1::Fill { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::MapUn { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::MapBin { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::Reduce { src, .. } =>
            if (src as int) < MAX_REGIONS { 1nat + regions[src as int].len as nat } else { 1nat },
        OpV1::Scan { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::Gather { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::Scatter { idx, .. } =>
            if (idx as int) < MAX_REGIONS { 1nat + regions[idx as int].len as nat } else { 1nat },
        OpV1::Compact { src, .. } =>
            if (src as int) < MAX_REGIONS { 1nat + regions[src as int].len as nat } else { 1nat },
        OpV1::SortBy { key, .. } =>
            if (key as int) < MAX_REGIONS {
                let n = regions[key as int].len as nat;
                // Heapsort worst-case sift steps <= 1 + 3 * n * (ceil_log2(n) + 1)
                1nat + 3nat * n * (spec_ceil_log2(n) + 1nat)
            } else {
                1nat
            },
        _ => 1nat,
    }
}

pub open spec fn spec_op_single_span(op: OpV1, regions: Seq<RegionDesc>) -> nat {
    match op {
        // Embarrassingly parallel: O(1) span
        OpV1::Fill { .. } | OpV1::MapUn { .. } | OpV1::MapBin { .. } | OpV1::Gather { .. } => 1nat,
        // Tree-parallel: O(log n) span
        OpV1::Reduce { src, .. } =>
            if (src as int) < MAX_REGIONS {
                let n = regions[src as int].len as nat;
                let s = 1nat + spec_ceil_log2(n);
                if s <= 1nat + n { s } else { 1nat + n }
            } else { 1nat },
        OpV1::Scan { dst, .. } =>
            if (dst as int) < MAX_REGIONS {
                let n = regions[dst as int].len as nat;
                let s = 1nat + spec_ceil_log2(n);
                if s <= 1nat + n { s } else { 1nat + n }
            } else { 1nat },
        OpV1::Compact { src, .. } =>
            if (src as int) < MAX_REGIONS {
                let n = regions[src as int].len as nat;
                let s = 1nat + spec_ceil_log2(n);
                if s <= 1nat + n { s } else { 1nat + n }
            } else { 1nat },
        // Scatter/SortBy: sequentialized span <= work
        OpV1::Scatter { .. } | OpV1::SortBy { .. } => spec_op_single_work(op, regions),
        _ => 1nat,
    }
}

pub open spec fn spec_op_wf_indices(op: OpV1) -> bool {
    match op {
        OpV1::SetConst { dst, .. } => (dst as int) < MAX_REGS,
        OpV1::SetUn { dst, src, .. } => (dst as int) < MAX_REGS && (src as int) < MAX_REGS,
        OpV1::SetBin { dst, a, b, .. } => (dst as int) < MAX_REGS && (a as int) < MAX_REGS && (b as int) < MAX_REGS,
        OpV1::SetBinImm { dst, a, .. } => (dst as int) < MAX_REGS && (a as int) < MAX_REGS,
        OpV1::SetSelect { dst, cond, t, f } =>
            (dst as int) < MAX_REGS && (cond as int) < MAX_REGS && (t as int) < MAX_REGS && (f as int) < MAX_REGS,
        OpV1::SetRegionLen { dst, region } => (dst as int) < MAX_REGS && (region as int) < MAX_REGIONS,
        OpV1::Load { dst, region, idx_reg } =>
            (dst as int) < MAX_REGS && (region as int) < MAX_REGIONS && (idx_reg as int) < MAX_REGS,
        OpV1::Store { region, idx_reg, val_reg } =>
            (region as int) < MAX_REGIONS && (idx_reg as int) < MAX_REGS && (val_reg as int) < MAX_REGS,
        OpV1::Swap { region, idx_a_reg, idx_b_reg } =>
            (region as int) < MAX_REGIONS && (idx_a_reg as int) < MAX_REGS && (idx_b_reg as int) < MAX_REGS,
        OpV1::Fill { dst, val_reg } => (dst as int) < MAX_REGIONS && (val_reg as int) < MAX_REGS,
        OpV1::MapUn { dst, src, .. } => (dst as int) < MAX_REGIONS && (src as int) < MAX_REGIONS,
        OpV1::MapBin { dst, a, b, .. } =>
            (dst as int) < MAX_REGIONS && (a as int) < MAX_REGIONS && (b as int) < MAX_REGIONS,
        OpV1::Reduce { dst_reg, src, .. } => (dst_reg as int) < MAX_REGS && (src as int) < MAX_REGIONS,
        OpV1::Scan { dst, src, .. } => (dst as int) < MAX_REGIONS && (src as int) < MAX_REGIONS,
        OpV1::Gather { dst, table, idx } =>
            (dst as int) < MAX_REGIONS && (table as int) < MAX_REGIONS && (idx as int) < MAX_REGIONS
            && dst != table && dst != idx,
        OpV1::Scatter { dst, idx, val } =>
            (dst as int) < MAX_REGIONS && (idx as int) < MAX_REGIONS && (val as int) < MAX_REGIONS
            && dst != idx && dst != val,
        OpV1::Compact { dst, dst_len_reg, src, mask } =>
            (dst as int) < MAX_REGIONS && (dst_len_reg as int) < MAX_REGS
            && (src as int) < MAX_REGIONS && (mask as int) < MAX_REGIONS
            && dst != src && dst != mask,
        OpV1::SortBy { key, payload, has_payload, tag } =>
            (key as int) < MAX_REGIONS
            && (payload as int) < MAX_REGIONS
            && (tag as int) < MAX_REGIONS
            && tag != key
            && (!has_payload || (key != payload && tag != payload)),
        OpV1::If { cond_reg, .. } => (cond_reg as int) < MAX_REGS,
        OpV1::Repeat { fuel, cond_reg, .. } => fuel <= MAX_FUEL && (cond_reg as int) < MAX_REGS,
    }
}

pub open spec fn spec_op_wf_regions(op: OpV1, regions: Seq<RegionDesc>) -> bool {
    match op {
        OpV1::SortBy { key, payload, has_payload, tag } =>
            regions.len() == MAX_REGIONS
            && (key as int) < MAX_REGIONS
            && (payload as int) < MAX_REGIONS
            && (tag as int) < MAX_REGIONS
            && regions[tag as int].len == regions[key as int].len
            && (!has_payload || regions[payload as int].len == regions[key as int].len),
        _ => true,
    }
}

pub open spec fn spec_slice_wf_regions(prog: Seq<OpV1>, regions: Seq<RegionDesc>, start: int, end: int) -> bool {
    forall|i: int| start <= i < end ==> #[trigger] spec_op_wf_regions(prog[i], regions)
}

pub open spec fn spec_slice_wf(prog: Seq<OpV1>, start: int, end: int) -> bool
    decreases end - start,
{
    if start < 0 || end < start || end > prog.len() {
        false
    } else if start == end {
        true
    } else {
        let op = prog[start];
        if !spec_op_wf_indices(op) {
            false
        } else {
            match op {
                OpV1::If { then_len, else_len, .. } => {
                    let t_start = start + 1;
                    let t_end = t_start + then_len as int;
                    let e_end = t_end + else_len as int;
                    &&& e_end <= end
                    &&& spec_slice_wf(prog, t_start, t_end)
                    &&& spec_slice_wf(prog, t_end, e_end)
                    &&& spec_slice_wf(prog, e_end, end)
                }
                OpV1::Repeat { body_len, .. } => {
                    let b_start = start + 1;
                    let b_end = b_start + body_len as int;
                    &&& b_end <= end
                    &&& spec_slice_wf(prog, b_start, b_end)
                    &&& spec_slice_wf(prog, b_end, end)
                }
                _ => spec_slice_wf(prog, start + 1, end),
            }
        }
    }
}

pub open spec fn spec_slice_reads(prog: Seq<OpV1>, start: int, end: int) -> u16
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
        0u16
    } else {
        spec_op_reads_mask(prog[start]) | spec_slice_reads(prog, start + 1, end)
    }
}

pub open spec fn spec_slice_writes(prog: Seq<OpV1>, start: int, end: int) -> u16
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
        0u16
    } else {
        spec_op_writes_mask(prog[start]) | spec_slice_writes(prog, start + 1, end)
    }
}

pub open spec fn spec_slice_work(prog: Seq<OpV1>, regions: Seq<RegionDesc>, start: int, end: int) -> nat
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
        0nat
    } else {
        let op = prog[start];
        match op {
            OpV1::If { then_len, else_len, .. } => {
                let t_start = start + 1;
                let t_end = t_start + then_len as int;
                let e_end = t_end + else_len as int;
                if e_end <= end {
                    let wt = spec_slice_work(prog, regions, t_start, t_end);
                    let we = spec_slice_work(prog, regions, t_end, e_end);
                    let br = if wt >= we { wt } else { we };
                    1nat + br + spec_slice_work(prog, regions, e_end, end)
                } else {
                    1nat
                }
            }
            OpV1::Repeat { fuel, body_len, .. } => {
                let b_start = start + 1;
                let b_end = b_start + body_len as int;
                if b_end <= end {
                    let wb = spec_slice_work(prog, regions, b_start, b_end);
                    1nat + (fuel as nat) * (1nat + wb) + spec_slice_work(prog, regions, b_end, end)
                } else {
                    1nat
                }
            }
            _ => spec_op_single_work(op, regions) + spec_slice_work(prog, regions, start + 1, end),
        }
    }
}

pub open spec fn spec_slice_span(prog: Seq<OpV1>, regions: Seq<RegionDesc>, start: int, end: int) -> nat
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
        0nat
    } else {
        let op = prog[start];
        match op {
            OpV1::If { then_len, else_len, .. } => {
                let t_start = start + 1;
                let t_end = t_start + then_len as int;
                let e_end = t_end + else_len as int;
                if e_end <= end {
                    let st = spec_slice_span(prog, regions, t_start, t_end);
                    let se = spec_slice_span(prog, regions, t_end, e_end);
                    let br = if st >= se { st } else { se };
                    1nat + br + spec_slice_span(prog, regions, e_end, end)
                } else {
                    1nat
                }
            }
            OpV1::Repeat { fuel, body_len, .. } => {
                let b_start = start + 1;
                let b_end = b_start + body_len as int;
                if b_end <= end {
                    let sb = spec_slice_span(prog, regions, b_start, b_end);
                    1nat + (fuel as nat) * (1nat + sb) + spec_slice_span(prog, regions, b_end, end)
                } else {
                    1nat
                }
            }
            _ => spec_op_single_span(op, regions) + spec_slice_span(prog, regions, start + 1, end),
        }
    }
}

proof fn lemma_slice_span_le_work(prog: Seq<OpV1>, regions: Seq<RegionDesc>, start: int, end: int)
    ensures
        spec_slice_span(prog, regions, start, end) <= spec_slice_work(prog, regions, start, end),
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
    } else {
        let op = prog[start];
        match op {
            OpV1::If { then_len, else_len, .. } => {
                let t_start = start + 1;
                let t_end = t_start + then_len as int;
                let e_end = t_end + else_len as int;
                if e_end <= end {
                    lemma_slice_span_le_work(prog, regions, t_start, t_end);
                    lemma_slice_span_le_work(prog, regions, t_end, e_end);
                    lemma_slice_span_le_work(prog, regions, e_end, end);
                }
            }
            OpV1::Repeat { fuel, body_len, .. } => {
                let b_start = start + 1;
                let b_end = b_start + body_len as int;
                if b_end <= end {
                    lemma_slice_span_le_work(prog, regions, b_start, b_end);
                    lemma_slice_span_le_work(prog, regions, b_end, end);
                    let sb = spec_slice_span(prog, regions, b_start, b_end);
                    let wb = spec_slice_work(prog, regions, b_start, b_end);
                    assert((fuel as nat) * (1nat + sb) <= (fuel as nat) * (1nat + wb)) by (nonlinear_arith)
                        requires sb <= wb;
                }
            }
            _ => {
                lemma_slice_span_le_work(prog, regions, start + 1, end);
            }
        }
    }
}

proof fn lemma_slice_writes_split(prog: Seq<OpV1>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= prog.len(),
    ensures
        spec_slice_writes(prog, a, c) == (spec_slice_writes(prog, a, b) | spec_slice_writes(prog, b, c)),
    decreases b - a,
{
    if a == b {
        let w = spec_slice_writes(prog, b, c);
        assert((0u16 | w) == w) by (bit_vector);
    } else {
        lemma_slice_writes_split(prog, a + 1, b, c);
        let x = spec_op_writes_mask(prog[a]);
        let y = spec_slice_writes(prog, a + 1, b);
        let z = spec_slice_writes(prog, b, c);
        assert((x | (y | z)) == ((x | y) | z)) by (bit_vector);
    }
}

proof fn lemma_slice_reads_split(prog: Seq<OpV1>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= prog.len(),
    ensures
        spec_slice_reads(prog, a, c) == (spec_slice_reads(prog, a, b) | spec_slice_reads(prog, b, c)),
    decreases b - a,
{
    if a == b {
        let r = spec_slice_reads(prog, b, c);
        assert((0u16 | r) == r) by (bit_vector);
    } else {
        lemma_slice_reads_split(prog, a + 1, b, c);
        let x = spec_op_reads_mask(prog[a]);
        let y = spec_slice_reads(prog, a + 1, b);
        let z = spec_slice_reads(prog, b, c);
        assert((x | (y | z)) == ((x | y) | z)) by (bit_vector);
    }
}

fn check_op_wf_indices(op: OpV1) -> (ok: bool)
    ensures ok == spec_op_wf_indices(op),
{
    match op {
        OpV1::SetConst { dst, .. } => (dst as usize) < MAX_REGS,
        OpV1::SetUn { dst, src, .. } => (dst as usize) < MAX_REGS && (src as usize) < MAX_REGS,
        OpV1::SetBin { dst, a, b, .. } =>
            (dst as usize) < MAX_REGS && (a as usize) < MAX_REGS && (b as usize) < MAX_REGS,
        OpV1::SetBinImm { dst, a, .. } => (dst as usize) < MAX_REGS && (a as usize) < MAX_REGS,
        OpV1::SetSelect { dst, cond, t, f } =>
            (dst as usize) < MAX_REGS && (cond as usize) < MAX_REGS && (t as usize) < MAX_REGS && (f as usize) < MAX_REGS,
        OpV1::SetRegionLen { dst, region } => (dst as usize) < MAX_REGS && (region as usize) < MAX_REGIONS,
        OpV1::Load { dst, region, idx_reg } =>
            (dst as usize) < MAX_REGS && (region as usize) < MAX_REGIONS && (idx_reg as usize) < MAX_REGS,
        OpV1::Store { region, idx_reg, val_reg } =>
            (region as usize) < MAX_REGIONS && (idx_reg as usize) < MAX_REGS && (val_reg as usize) < MAX_REGS,
        OpV1::Swap { region, idx_a_reg, idx_b_reg } =>
            (region as usize) < MAX_REGIONS && (idx_a_reg as usize) < MAX_REGS && (idx_b_reg as usize) < MAX_REGS,
        OpV1::Fill { dst, val_reg } => (dst as usize) < MAX_REGIONS && (val_reg as usize) < MAX_REGS,
        OpV1::MapUn { dst, src, .. } => (dst as usize) < MAX_REGIONS && (src as usize) < MAX_REGIONS,
        OpV1::MapBin { dst, a, b, .. } =>
            (dst as usize) < MAX_REGIONS && (a as usize) < MAX_REGIONS && (b as usize) < MAX_REGIONS,
        OpV1::Reduce { dst_reg, src, .. } => (dst_reg as usize) < MAX_REGS && (src as usize) < MAX_REGIONS,
        OpV1::Scan { dst, src, .. } => (dst as usize) < MAX_REGIONS && (src as usize) < MAX_REGIONS,
        OpV1::Gather { dst, table, idx } =>
            (dst as usize) < MAX_REGIONS && (table as usize) < MAX_REGIONS && (idx as usize) < MAX_REGIONS
            && dst != table && dst != idx,
        OpV1::Scatter { dst, idx, val } =>
            (dst as usize) < MAX_REGIONS && (idx as usize) < MAX_REGIONS && (val as usize) < MAX_REGIONS
            && dst != idx && dst != val,
        OpV1::Compact { dst, dst_len_reg, src, mask } =>
            (dst as usize) < MAX_REGIONS && (dst_len_reg as usize) < MAX_REGS
            && (src as usize) < MAX_REGIONS && (mask as usize) < MAX_REGIONS
            && dst != src && dst != mask,
        OpV1::SortBy { key, payload, has_payload, tag } =>
            (key as usize) < MAX_REGIONS
            && (payload as usize) < MAX_REGIONS
            && (tag as usize) < MAX_REGIONS
            && tag != key
            && (!has_payload || (key != payload && tag != payload)),
        OpV1::If { cond_reg, .. } => (cond_reg as usize) < MAX_REGS,
        OpV1::Repeat { fuel, cond_reg, .. } => fuel <= MAX_FUEL && (cond_reg as usize) < MAX_REGS,
    }
}

fn check_op_wf_regions(op: OpV1, regions: &[RegionDesc; MAX_REGIONS]) -> (ok: bool)
    ensures ok == spec_op_wf_regions(op, regions@),
{
    match op {
        OpV1::SortBy { key, payload, has_payload, tag } =>
            (key as usize) < MAX_REGIONS
            && (payload as usize) < MAX_REGIONS
            && (tag as usize) < MAX_REGIONS
            && regions[tag as usize].len == regions[key as usize].len
            && (!has_payload || regions[payload as usize].len == regions[key as usize].len),
        _ => true,
    }
}

fn check_slice_wf_regions(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    start: usize,
    end: usize,
) -> (ok: bool)
    requires
        start <= end <= prog.len(),
    ensures
        ok == spec_slice_wf_regions(prog@, regions@, start as int, end as int),
{
    let mut i: usize = start;
    while i < end
        invariant
            start <= i <= end <= prog.len(),
            forall|k: int| start as int <= k < i as int ==> #[trigger] spec_op_wf_regions(prog@[k], regions@),
        decreases end - i,
    {
        if !check_op_wf_regions(prog[i], regions) {
            proof {
                assert(!spec_op_wf_regions(prog@[i as int], regions@));
            }
            return false;
        }
        i = i + 1;
    }
    true
}

fn check_slice_wf(prog: &[OpV1], start: usize, end: usize) -> (ok: bool)
    requires
        start <= end <= prog.len(),
    ensures
        ok == spec_slice_wf(prog@, start as int, end as int),
    decreases end - start,
{
    if start == end {
        return true;
    }
    let op = prog[start];
    if !check_op_wf_indices(op) {
        return false;
    }
    match op {
        OpV1::If { then_len, else_len, .. } => {
            let t_start = start + 1;
            let tl = then_len as usize;
            let el = else_len as usize;
            if tl > end - t_start {
                return false;
            }
            let t_end = t_start + tl;
            if el > end - t_end {
                return false;
            }
            let e_end = t_end + el;
            check_slice_wf(prog, t_start, t_end)
                && check_slice_wf(prog, t_end, e_end)
                && check_slice_wf(prog, e_end, end)
        }
        OpV1::Repeat { body_len, .. } => {
            let b_start = start + 1;
            let bl = body_len as usize;
            if bl > end - b_start {
                return false;
            }
            let b_end = b_start + bl;
            check_slice_wf(prog, b_start, b_end) && check_slice_wf(prog, b_end, end)
        }
        _ => check_slice_wf(prog, start + 1, end),
    }
}

fn op_single_work_exec(op: OpV1, regions: &[RegionDesc; MAX_REGIONS]) -> (w: u64)
    requires
        forall|r: int| 0 <= r < MAX_REGIONS ==> regions@[r].len <= MAX_REGION_LEN,
    ensures
        w as nat == spec_op_single_work(op, regions@),
{
    match op {
        OpV1::Fill { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::MapUn { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::MapBin { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::Reduce { src, .. } =>
            if (src as usize) < MAX_REGIONS { 1u64 + regions[src as usize].len as u64 } else { 1u64 },
        OpV1::Scan { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::Gather { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::Scatter { idx, .. } =>
            if (idx as usize) < MAX_REGIONS { 1u64 + regions[idx as usize].len as u64 } else { 1u64 },
        OpV1::Compact { src, .. } =>
            if (src as usize) < MAX_REGIONS { 1u64 + regions[src as usize].len as u64 } else { 1u64 },
        OpV1::SortBy { key, .. } =>
            if (key as usize) < MAX_REGIONS {
                let n = regions[key as usize].len as u64;
                let lg = ceil_log2_u64(n);
                proof {
                    assert(n <= MAX_REGION_LEN as u64);
                    assert(lg <= 64u64);
                    assert(3int * (n as int) <= 3int * (MAX_REGION_LEN as int));
                    assert(1int + 3int * (n as int) * (lg as int + 1) <= u64::MAX as int) by (nonlinear_arith)
                        requires n <= MAX_REGION_LEN as u64, lg <= 64u64;
                }
                1u64 + 3u64 * n * (lg + 1u64)
            } else {
                1u64
            },
        _ => 1u64,
    }
}

fn op_single_span_exec(op: OpV1, regions: &[RegionDesc; MAX_REGIONS]) -> (s: u64)
    requires
        forall|r: int| 0 <= r < MAX_REGIONS ==> regions@[r].len <= MAX_REGION_LEN,
    ensures
        s as nat == spec_op_single_span(op, regions@),
{
    match op {
        OpV1::Fill { .. } | OpV1::MapUn { .. } | OpV1::MapBin { .. } | OpV1::Gather { .. } => 1u64,
        OpV1::Reduce { src, .. } =>
            if (src as usize) < MAX_REGIONS {
                let n = regions[src as usize].len as u64;
                let s = 1u64 + ceil_log2_u64(n);
                if s <= 1u64 + n { s } else { 1u64 + n }
            } else { 1u64 },
        OpV1::Scan { dst, .. } =>
            if (dst as usize) < MAX_REGIONS {
                let n = regions[dst as usize].len as u64;
                let s = 1u64 + ceil_log2_u64(n);
                if s <= 1u64 + n { s } else { 1u64 + n }
            } else { 1u64 },
        OpV1::Compact { src, .. } =>
            if (src as usize) < MAX_REGIONS {
                let n = regions[src as usize].len as u64;
                let s = 1u64 + ceil_log2_u64(n);
                if s <= 1u64 + n { s } else { 1u64 + n }
            } else { 1u64 },
        OpV1::Scatter { .. } | OpV1::SortBy { .. } => op_single_work_exec(op, regions),
        _ => 1u64,
    }
}

fn certify_slice(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    start: usize,
    end: usize,
) -> (res: Option<ProgCert>)
    requires
        start <= end <= prog.len(),
        spec_slice_wf(prog@, start as int, end as int),
        forall|r: int| 0 <= r < MAX_REGIONS ==> regions@[r].len <= MAX_REGION_LEN,
    ensures
        match res {
            Some(c) => {
                &&& c.reads_mask == spec_slice_reads(prog@, start as int, end as int)
                &&& c.writes_mask == spec_slice_writes(prog@, start as int, end as int)
                &&& c.work_bound as nat == spec_slice_work(prog@, regions@, start as int, end as int)
                &&& c.span_bound as nat == spec_slice_span(prog@, regions@, start as int, end as int)
                &&& c.span_bound <= c.work_bound
            }
            None => true,
        },
    decreases end - start,
{
    if start == end {
        return Some(ProgCert {
            reads_mask: 0u16,
            writes_mask: 0u16,
            work_bound: 0u64,
            span_bound: 0u64,
        });
    }
    let op = prog[start];
    match op {
        OpV1::If { then_len, else_len, .. } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as usize;
            let e_end = t_end + else_len as usize;
            let ct = certify_slice(prog, regions, t_start, t_end)?;
            let ce = certify_slice(prog, regions, t_end, e_end)?;
            let cr = certify_slice(prog, regions, e_end, end)?;
            let bw = if ct.work_bound >= ce.work_bound { ct.work_bound } else { ce.work_bound };
            let bs = if ct.span_bound >= ce.span_bound { ct.span_bound } else { ce.span_bound };
            let w1 = 1u64.checked_add(bw)?;
            let work = w1.checked_add(cr.work_bound)?;
            let s1 = 1u64.checked_add(bs)?;
            let span = s1.checked_add(cr.span_bound)?;
            let r_mask = ct.reads_mask | ce.reads_mask | cr.reads_mask;
            let w_mask = ct.writes_mask | ce.writes_mask | cr.writes_mask;
            proof {
                lemma_slice_reads_split(prog@, t_start as int, t_end as int, end as int);
                lemma_slice_reads_split(prog@, t_end as int, e_end as int, end as int);
                lemma_slice_writes_split(prog@, t_start as int, t_end as int, end as int);
                lemma_slice_writes_split(prog@, t_end as int, e_end as int, end as int);
                assert((0u16 | r_mask) == r_mask) by (bit_vector);
                assert((0u16 | w_mask) == w_mask) by (bit_vector);
                let a = ct.reads_mask; let b = ce.reads_mask; let c = cr.reads_mask;
                assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
                let aw = ct.writes_mask; let bw2 = ce.writes_mask; let cw = cr.writes_mask;
                assert(((aw | bw2) | cw) == (aw | (bw2 | cw))) by (bit_vector);
                lemma_slice_span_le_work(prog@, regions@, start as int, end as int);
            }
            Some(ProgCert {
                reads_mask: r_mask,
                writes_mask: w_mask,
                work_bound: work,
                span_bound: span,
            })
        }
        OpV1::Repeat { fuel, body_len, .. } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as usize;
            let cb = certify_slice(prog, regions, b_start, b_end)?;
            let cr = certify_slice(prog, regions, b_end, end)?;
            let iter_w = 1u64.checked_add(cb.work_bound)?;
            let loop_w = (fuel as u64).checked_mul(iter_w)?;
            let w1 = 1u64.checked_add(loop_w)?;
            let work = w1.checked_add(cr.work_bound)?;
            let iter_s = 1u64.checked_add(cb.span_bound)?;
            let loop_s = (fuel as u64).checked_mul(iter_s)?;
            let s1 = 1u64.checked_add(loop_s)?;
            let span = s1.checked_add(cr.span_bound)?;
            let r_mask = cb.reads_mask | cr.reads_mask;
            let w_mask = cb.writes_mask | cr.writes_mask;
            proof {
                lemma_slice_reads_split(prog@, b_start as int, b_end as int, end as int);
                lemma_slice_writes_split(prog@, b_start as int, b_end as int, end as int);
                assert((0u16 | r_mask) == r_mask) by (bit_vector);
                assert((0u16 | w_mask) == w_mask) by (bit_vector);
                lemma_slice_span_le_work(prog@, regions@, start as int, end as int);
            }
            Some(ProgCert {
                reads_mask: r_mask,
                writes_mask: w_mask,
                work_bound: work,
                span_bound: span,
            })
        }
        _ => {
            let cr = certify_slice(prog, regions, start + 1, end)?;
            let ow = op_single_work_exec(op, regions);
            let os = op_single_span_exec(op, regions);
            let work = ow.checked_add(cr.work_bound)?;
            let span = os.checked_add(cr.span_bound)?;
            let r_mask = op_reads_mask(op) | cr.reads_mask;
            let w_mask = op_writes_mask(op) | cr.writes_mask;
            proof {
                lemma_slice_span_le_work(prog@, regions@, start as int, end as int);
            }
            Some(ProgCert {
                reads_mask: r_mask,
                writes_mask: w_mask,
                work_bound: work,
                span_bound: span,
            })
        }
    }
}

/// Gate-8 total validator + CerCo `(Work W, Span D)` certifier.
pub fn certify_prog_v1(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem_len: usize,
) -> (res: Option<ProgCert>)
    ensures
        match res {
            Some(c) => {
                &&& prog.len() <= MAX_PROG_OPS
                &&& spec_regions_wf(regions@, mem_len as int)
                &&& spec_slice_wf(prog@, 0, prog.len() as int)
                &&& spec_slice_wf_regions(prog@, regions@, 0, prog.len() as int)
                &&& c.reads_mask == spec_slice_reads(prog@, 0, prog.len() as int)
                &&& c.writes_mask == spec_slice_writes(prog@, 0, prog.len() as int)
                &&& c.work_bound as nat == spec_slice_work(prog@, regions@, 0, prog.len() as int)
                &&& c.span_bound as nat == spec_slice_span(prog@, regions@, 0, prog.len() as int)
                &&& c.span_bound <= c.work_bound
            }
            None => true,
        },
{
    if prog.len() > MAX_PROG_OPS {
        return None;
    }
    if !check_regions_wf(regions, mem_len) {
        return None;
    }
    if !check_slice_wf(prog, 0, prog.len()) {
        return None;
    }
    if !check_slice_wf_regions(prog, regions, 0, prog.len()) {
        return None;
    }
    certify_slice(prog, regions, 0, prog.len())
}

// ============================================================================
// Section 5: Proved Stable In-Place O(n log n) Heapsort for `SortBy`
// ============================================================================

pub open spec fn spec_at(mem: Seq<i64>, off: int, i: int) -> i64 {
    mem[off + i]
}

pub open spec fn spec_sorted_range(mem: Seq<i64>, off: int, lo: int, hi: int) -> bool {
    forall|a: int, b: int| lo <= a < b < hi ==>
        #[trigger] spec_at(mem, off, a) <= #[trigger] spec_at(mem, off, b)
}

/// Strict ascending pair order on `(key, tag)` — original index breaks key ties.
pub open spec fn spec_kt_lt(mem: Seq<i64>, k_off: int, t_off: int, a: int, b: int) -> bool {
    spec_at(mem, k_off, a) < spec_at(mem, k_off, b)
    || (spec_at(mem, k_off, a) == spec_at(mem, k_off, b)
        && spec_at(mem, t_off, a) < spec_at(mem, t_off, b))
}

/// Non-strict ascending pair order on `(key, tag)`.
pub open spec fn spec_kt_le(mem: Seq<i64>, k_off: int, t_off: int, a: int, b: int) -> bool {
    spec_at(mem, k_off, a) < spec_at(mem, k_off, b)
    || (spec_at(mem, k_off, a) == spec_at(mem, k_off, b)
        && spec_at(mem, t_off, a) <= spec_at(mem, t_off, b))
}

pub open spec fn spec_heap_node_ok_kt(mem: Seq<i64>, k_off: int, t_off: int, heap_len: int, i: int) -> bool {
    let l = 2 * i + 1;
    let r = 2 * i + 2;
    &&& (l < heap_len ==> spec_kt_le(mem, k_off, t_off, l, i))
    &&& (r < heap_len ==> spec_kt_le(mem, k_off, t_off, r, i))
}

pub open spec fn spec_is_max_heap_kt(mem: Seq<i64>, k_off: int, t_off: int, start: int, heap_len: int) -> bool {
    forall|i: int| start <= i < heap_len ==> #[trigger] spec_heap_node_ok_kt(mem, k_off, t_off, heap_len, i)
}

pub open spec fn spec_sorted_range_kt(mem: Seq<i64>, k_off: int, t_off: int, lo: int, hi: int) -> bool {
    forall|a: int, b: int| lo <= a < b < hi ==>
        #[trigger] spec_kt_le(mem, k_off, t_off, a, b)
}

pub open spec fn spec_strict_sorted_kt(mem: Seq<i64>, k_off: int, t_off: int, n: int) -> bool {
    forall|a: int, b: int| 0 <= a < b < n ==>
        #[trigger] spec_kt_lt(mem, k_off, t_off, a, b)
}

pub open spec fn spec_prefix_le_suffix_kt(mem: Seq<i64>, k_off: int, t_off: int, split: int, len: int) -> bool {
    forall|a: int, b: int| 0 <= a < split && split <= b < len ==>
        #[trigger] spec_kt_le(mem, k_off, t_off, a, b)
}

pub open spec fn spec_is_perm(p: Seq<int>, n: int) -> bool {
    &&& p.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] p[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < n ==> p[i] != p[j]
}

pub open spec fn spec_permuted_by(
    old_m: Seq<i64>,
    new_m: Seq<i64>,
    off: int,
    n: int,
    p: Seq<int>,
) -> bool {
    forall|i: int| 0 <= i < n ==> #[trigger] spec_at(new_m, off, i) == spec_at(old_m, off, p[i])
}

pub open spec fn spec_perm_id(n: int) -> Seq<int> {
    Seq::new(n as nat, |i: int| i)
}

pub open spec fn spec_perm_swap(p: Seq<int>, a: int, b: int) -> Seq<int> {
    p.update(a, p[b]).update(b, p[a])
}

pub open spec fn spec_perm_compose(p1: Seq<int>, p2: Seq<int>) -> Seq<int> {
    Seq::new(p2.len(), |i: int| p1[p2[i]])
}

proof fn lemma_perm_id(m: Seq<i64>, off: int, n: int)
    requires
        0 <= off,
        0 <= n,
        off + n <= m.len(),
    ensures
        spec_is_perm(spec_perm_id(n), n),
        spec_permuted_by(m, m, off, n, spec_perm_id(n)),
{
}

proof fn lemma_swap_keeps_perm(
    orig: Seq<i64>,
    pre: Seq<i64>,
    post: Seq<i64>,
    off: int,
    n: int,
    p: Seq<int>,
    a: int,
    b: int,
)
    requires
        spec_is_perm(p, n),
        spec_permuted_by(orig, pre, off, n, p),
        0 <= a < n,
        0 <= b < n,
        spec_at(post, off, a) == spec_at(pre, off, b),
        spec_at(post, off, b) == spec_at(pre, off, a),
        forall|i: int| 0 <= i < n && i != a && i != b ==>
            #[trigger] spec_at(post, off, i) == spec_at(pre, off, i),
    ensures
        spec_is_perm(spec_perm_swap(p, a, b), n),
        spec_permuted_by(orig, post, off, n, spec_perm_swap(p, a, b)),
{
    let ps = spec_perm_swap(p, a, b);
    assert(ps.len() == n);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] ps[i] < n by {
        if i == a {
            assert(ps[i] == p[b]);
        } else if i == b {
            assert(ps[i] == p[a]);
        } else {
            assert(ps[i] == p[i]);
        }
    };
    assert forall|i: int, j: int| 0 <= i < j < n implies ps[i] != ps[j] by {
        let oi: int = if i == a { b } else if i == b { a } else { i };
        let oj: int = if j == a { b } else if j == b { a } else { j };
        assert(ps[i] == p[oi]);
        assert(ps[j] == p[oj]);
        assert(oi != oj);
        if oi < oj {
            assert(p[oi] != p[oj]);
        } else {
            assert(p[oj] != p[oi]);
        }
    };
    assert forall|i: int| 0 <= i < n implies #[trigger] spec_at(post, off, i) == spec_at(orig, off, ps[i]) by {
        if i == a {
            assert(ps[i] == p[b]);
            assert(spec_at(post, off, a) == spec_at(pre, off, b));
            assert(spec_at(pre, off, b) == spec_at(orig, off, p[b]));
        } else if i == b {
            assert(ps[i] == p[a]);
            assert(spec_at(post, off, b) == spec_at(pre, off, a));
            assert(spec_at(pre, off, a) == spec_at(orig, off, p[a]));
        } else {
            assert(ps[i] == p[i]);
            assert(spec_at(post, off, i) == spec_at(pre, off, i));
            assert(spec_at(pre, off, i) == spec_at(orig, off, p[i]));
        }
    };
}

proof fn lemma_perm_compose(
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    off: int,
    n: int,
    p1: Seq<int>,
    p2: Seq<int>,
)
    requires
        spec_is_perm(p1, n),
        spec_is_perm(p2, n),
        spec_permuted_by(m0, m1, off, n, p1),
        spec_permuted_by(m1, m2, off, n, p2),
    ensures
        spec_is_perm(spec_perm_compose(p1, p2), n),
        spec_permuted_by(m0, m2, off, n, spec_perm_compose(p1, p2)),
{
    let pc = spec_perm_compose(p1, p2);
    assert(pc.len() == n);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] pc[i] < n by {
        let mid = p2[i];
        assert(0 <= mid < n);
        assert(pc[i] == p1[mid]);
    };
    assert forall|i: int, j: int| 0 <= i < j < n implies pc[i] != pc[j] by {
        let mi = p2[i];
        let mj = p2[j];
        assert(mi != mj);
        assert(pc[i] == p1[mi] && pc[j] == p1[mj]);
        if mi < mj {
            assert(p1[mi] != p1[mj]);
        } else {
            assert(p1[mj] != p1[mi]);
        }
    };
    assert forall|i: int| 0 <= i < n implies #[trigger] spec_at(m2, off, i) == spec_at(m0, off, pc[i]) by {
        let mid = p2[i];
        assert(spec_at(m2, off, i) == spec_at(m1, off, mid));
        assert(spec_at(m1, off, mid) == spec_at(m0, off, p1[mid]));
        assert(pc[i] == p1[mid]);
    };
}

/// Finite pigeonhole surjectivity: every injective map `[0..n) -> [0..n)` is surjective.
pub proof fn lemma_perm_surjective(p: Seq<int>, n: int, target: int)
    requires
        spec_is_perm(p, n),
        0 <= target < n,
    ensures
        exists|i: int| 0 <= i < n && #[trigger] p[i] == target,
    decreases n,
{
    if n == 0 {
        return;
    }
    if p[n - 1] == target {
        assert(0 <= n - 1 < n && p[n - 1] == target);
        return;
    }
    if p[n - 1] == n - 1 {
        let q = p.subrange(0, n - 1);
        assert(spec_is_perm(q, n - 1)) by {
            assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] q[i] < n - 1 by {
                assert(q[i] == p[i]);
                assert(p[i] != p[n - 1]);
            };
            assert forall|i: int, j: int| 0 <= i < j < n - 1 implies q[i] != q[j] by {
                assert(q[i] == p[i] && q[j] == p[j]);
            };
        };
        lemma_perm_surjective(q, n - 1, target);
        let idx = choose|i: int| 0 <= i < n - 1 && q[i] == target;
        assert(0 <= idx < n && p[idx] == target);
        return;
    }
    // Now p[n - 1] < n - 1 and p[n - 1] != target.
    if exists|k: int| 0 <= k < n - 1 && p[k] == n - 1 {
        let k = choose|k: int| 0 <= k < n - 1 && p[k] == n - 1;
        if target == n - 1 {
            assert(0 <= k < n && p[k] == target);
            return;
        }
        let q = p.update(k, p[n - 1]).subrange(0, n - 1);
        assert(spec_is_perm(q, n - 1)) by {
            assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] q[i] < n - 1 by {
                if i == k {
                    assert(q[i] == p[n - 1]);
                } else {
                    assert(q[i] == p[i]);
                    if i < k {
                        assert(p[i] != p[k]);
                    } else {
                        assert(p[k] != p[i]);
                    }
                }
            };
            assert forall|i: int, j: int| 0 <= i < j < n - 1 implies q[i] != q[j] by {
                let oi: int = if i == k { n - 1 } else { i };
                let oj: int = if j == k { n - 1 } else { j };
                assert(q[i] == p[oi] && q[j] == p[oj]);
                assert(oi != oj);
                if oi < oj {
                    assert(p[oi] != p[oj]);
                } else {
                    assert(p[oj] != p[oi]);
                }
            };
        };
        lemma_perm_surjective(q, n - 1, target);
        let idx = choose|i: int| 0 <= i < n - 1 && q[i] == target;
        assert(idx != k);
        assert(0 <= idx < n && p[idx] == target);
    } else {
        // No element in [0..n-1) equals n - 1, so p[0..n-1) maps [0..n-1) -> [0..n-1).
        let q = p.subrange(0, n - 1);
        assert(spec_is_perm(q, n - 1)) by {
            assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] q[i] < n - 1 by {
                assert(q[i] == p[i]);
                assert(p[i] != n - 1);
            };
            assert forall|i: int, j: int| 0 <= i < j < n - 1 implies q[i] != q[j] by {
                assert(q[i] == p[i] && q[j] == p[j]);
            };
        };
        lemma_perm_surjective(q, n - 1, p[n - 1]);
        let idx = choose|i: int| 0 <= i < n - 1 && q[i] == p[n - 1];
        assert(p[idx] == p[n - 1]);
        assert(false);
    }
}

proof fn lemma_stable_sort_unique_prefix(
    orig: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    k_off: int,
    t_off: int,
    n: int,
    p1: Seq<int>,
    p2: Seq<int>,
    k: int,
)
    requires
        0 <= k <= n,
        spec_is_perm(p1, n),
        spec_is_perm(p2, n),
        spec_permuted_by(orig, m1, k_off, n, p1),
        spec_permuted_by(orig, m2, k_off, n, p2),
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, t_off, i) == p1[i],
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m2, t_off, i) == p2[i],
        spec_strict_sorted_kt(m1, k_off, t_off, n),
        spec_strict_sorted_kt(m2, k_off, t_off, n),
    ensures
        forall|i: int| 0 <= i < k ==> p1[i] == p2[i],
    decreases k,
{
    if k == 0 {
        return;
    }
    lemma_stable_sort_unique_prefix(orig, m1, m2, k_off, t_off, n, p1, p2, k - 1);
    let idx = k - 1;
    if p1[idx] != p2[idx] {
        // Locate p1[idx] inside p2
        lemma_perm_surjective(p2, n, p1[idx]);
        let j2 = choose|j: int| 0 <= j < n && p2[j] == p1[idx];
        assert(j2 > idx) by {
            if j2 < idx {
                assert(p1[j2] == p2[j2]);
                assert(p1[j2] != p1[idx]);
            }
        };
        assert(spec_kt_lt(m2, k_off, t_off, idx, j2));
        assert(spec_at(m2, k_off, idx) == spec_at(orig, k_off, p2[idx]));
        assert(spec_at(m2, k_off, j2) == spec_at(orig, k_off, p1[idx]));
        assert(spec_at(m2, t_off, idx) == p2[idx]);
        assert(spec_at(m2, t_off, j2) == p1[idx]);

        // Locate p2[idx] inside p1
        lemma_perm_surjective(p1, n, p2[idx]);
        let j1 = choose|j: int| 0 <= j < n && p1[j] == p2[idx];
        assert(j1 > idx) by {
            if j1 < idx {
                assert(p1[j1] == p2[j1]);
                assert(p2[j1] != p2[idx]);
            }
        };
        assert(spec_kt_lt(m1, k_off, t_off, idx, j1));
        assert(spec_at(m1, k_off, idx) == spec_at(orig, k_off, p1[idx]));
        assert(spec_at(m1, k_off, j1) == spec_at(orig, k_off, p2[idx]));
        assert(spec_at(m1, t_off, idx) == p1[idx]);
        assert(spec_at(m1, t_off, j1) == p2[idx]);
        assert(false);
    }
}

/// SEM-2 Determinism & Uniqueness Theorem for stable `SortBy`:
/// Any two outputs meeting permutation + tag-index + strict `(key, orig_idx)` order
/// must produce the EXACT same permutation, keys, tags, and payloads.
pub proof fn lemma_stable_sort_unique(
    orig: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    k_off: int,
    p_off: int,
    t_off: int,
    n: int,
    has_payload: bool,
    p1: Seq<int>,
    p2: Seq<int>,
)
    requires
        0 <= n,
        spec_is_perm(p1, n),
        spec_is_perm(p2, n),
        spec_permuted_by(orig, m1, k_off, n, p1),
        spec_permuted_by(orig, m2, k_off, n, p2),
        has_payload ==> spec_permuted_by(orig, m1, p_off, n, p1),
        has_payload ==> spec_permuted_by(orig, m2, p_off, n, p2),
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, t_off, i) == p1[i],
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m2, t_off, i) == p2[i],
        spec_strict_sorted_kt(m1, k_off, t_off, n),
        spec_strict_sorted_kt(m2, k_off, t_off, n),
    ensures
        p1 =~= p2,
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, k_off, i) == spec_at(m2, k_off, i),
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, t_off, i) == spec_at(m2, t_off, i),
        has_payload ==> forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, p_off, i) == spec_at(m2, p_off, i),
{
    lemma_stable_sort_unique_prefix(orig, m1, m2, k_off, t_off, n, p1, p2, n);
    assert(p1 =~= p2);
    assert forall|i: int| 0 <= i < n implies #[trigger] spec_at(m1, k_off, i) == spec_at(m2, k_off, i) by {
        assert(spec_at(m1, k_off, i) == spec_at(orig, k_off, p1[i]));
        assert(spec_at(m2, k_off, i) == spec_at(orig, k_off, p2[i]));
    };
    assert forall|i: int| 0 <= i < n implies #[trigger] spec_at(m1, t_off, i) == spec_at(m2, t_off, i) by {
        assert(spec_at(m1, t_off, i) == p1[i]);
        assert(spec_at(m2, t_off, i) == p2[i]);
    };
    if has_payload {
        assert forall|i: int| 0 <= i < n implies #[trigger] spec_at(m1, p_off, i) == spec_at(m2, p_off, i) by {
            assert(spec_at(m1, p_off, i) == spec_at(orig, p_off, p1[i]));
            assert(spec_at(m2, p_off, i) == spec_at(orig, p_off, p2[i]));
        };
    }
}

proof fn lemma_max_heap_root_ge_all_kt(mem: Seq<i64>, k_off: int, t_off: int, heap_len: int, j: int)
    requires
        0 <= k_off,
        0 <= t_off,
        k_off + heap_len <= mem.len(),
        t_off + heap_len <= mem.len(),
        0 <= j < heap_len,
        spec_is_max_heap_kt(mem, k_off, t_off, 0, heap_len),
    ensures
        spec_kt_le(mem, k_off, t_off, j, 0),
    decreases j,
{
    if j > 0 {
        let p = (j - 1) / 2;
        lemma_max_heap_root_ge_all_kt(mem, k_off, t_off, heap_len, p);
        assert(spec_heap_node_ok_kt(mem, k_off, t_off, heap_len, p));
        assert(2 * p + 1 == j || 2 * p + 2 == j);
    }
}

/// Compare pair `(key[a], tag[a]) > (key[b], tag[b])`.
fn kt_gt_exec(mem: &[i64], k_off: usize, t_off: usize, a: usize, b: usize) -> (gt: bool)
    requires
        k_off + a < mem.len(),
        k_off + b < mem.len(),
        t_off + a < mem.len(),
        t_off + b < mem.len(),
    ensures
        gt == spec_kt_lt(mem@, k_off as int, t_off as int, b as int, a as int),
{
    let ka = mem[k_off + a];
    let kb = mem[k_off + b];
    ka > kb || (ka == kb && mem[t_off + a] > mem[t_off + b])
}

/// Swap index `a` and `b` across `key`, `tag`, and (if `has_payload`) `payload`.
/// All active regions have identical length `k_len` and are pairwise disjoint.
fn swap_kpt(
    mem: &mut [i64],
    k_off: usize,
    k_len: usize,
    p_off: usize,
    t_off: usize,
    has_payload: bool,
    a: usize,
    b: usize,
)
    requires
        k_off + k_len <= old(mem).len(),
        t_off + k_len <= old(mem).len(),
        !has_payload || p_off + k_len <= old(mem).len(),
        k_len == 0 || (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
        !has_payload || k_len == 0 || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
        !has_payload || k_len == 0 || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
        a < k_len,
        b < k_len,
    ensures
        final(mem).len() == old(mem).len(),
        spec_at(final(mem)@, k_off as int, a as int) == spec_at(old(mem)@, k_off as int, b as int),
        spec_at(final(mem)@, k_off as int, b as int) == spec_at(old(mem)@, k_off as int, a as int),
        forall|i: int| 0 <= i < k_len as int && i != a as int && i != b as int ==>
            #[trigger] spec_at(final(mem)@, k_off as int, i) == spec_at(old(mem)@, k_off as int, i),
        spec_at(final(mem)@, t_off as int, a as int) == spec_at(old(mem)@, t_off as int, b as int),
        spec_at(final(mem)@, t_off as int, b as int) == spec_at(old(mem)@, t_off as int, a as int),
        forall|i: int| 0 <= i < k_len as int && i != a as int && i != b as int ==>
            #[trigger] spec_at(final(mem)@, t_off as int, i) == spec_at(old(mem)@, t_off as int, i),
        has_payload ==> spec_at(final(mem)@, p_off as int, a as int) == spec_at(old(mem)@, p_off as int, b as int),
        has_payload ==> spec_at(final(mem)@, p_off as int, b as int) == spec_at(old(mem)@, p_off as int, a as int),
        has_payload ==> forall|i: int| 0 <= i < k_len as int && i != a as int && i != b as int ==>
            #[trigger] spec_at(final(mem)@, p_off as int, i) == spec_at(old(mem)@, p_off as int, i),
        forall|idx: int| 0 <= idx < old(mem).len()
            && !(k_off as int <= idx && idx < k_off as int + k_len as int)
            && !(t_off as int <= idx && idx < t_off as int + k_len as int)
            && !((has_payload) && (p_off as int <= idx && idx < p_off as int + k_len as int))
            ==> final(mem)[idx] == old(mem)[idx],
{
    let ka = mem[k_off + a];
    let kb = mem[k_off + b];
    mem[k_off + a] = kb;
    mem[k_off + b] = ka;

    let ta = mem[t_off + a];
    let tb = mem[t_off + b];
    mem[t_off + a] = tb;
    mem[t_off + b] = ta;

    if has_payload {
        let pa = mem[p_off + a];
        let pb = mem[p_off + b];
        mem[p_off + a] = pb;
        mem[p_off + b] = pa;
    }
}

proof fn lemma_sift_swap_restores_heap_kt(
    pre: Seq<i64>,
    post: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    root: int,
    heap_len: int,
    cur: int,
    largest: int,
)
    requires
        0 <= k_off,
        0 <= t_off,
        0 <= root <= cur < heap_len <= k_len,
        k_off + k_len <= pre.len(),
        t_off + k_len <= pre.len(),
        post.len() == pre.len(),
        largest == 2 * cur + 1 || largest == 2 * cur + 2,
        largest < heap_len,
        forall|i: int| root <= i < heap_len && i != cur ==>
            #[trigger] spec_heap_node_ok_kt(pre, k_off, t_off, heap_len, i),
        cur > root ==> {
            let p = (cur - 1) / 2;
            let l = 2 * cur + 1;
            let r = 2 * cur + 2;
            &&& p >= root
            &&& (l < heap_len ==> spec_kt_le(pre, k_off, t_off, l, p))
            &&& (r < heap_len ==> spec_kt_le(pre, k_off, t_off, r, p))
        },
        spec_kt_le(pre, k_off, t_off, cur, largest),
        2 * cur + 1 < heap_len ==> spec_kt_le(pre, k_off, t_off, 2 * cur + 1, largest),
        2 * cur + 2 < heap_len ==> spec_kt_le(pre, k_off, t_off, 2 * cur + 2, largest),
        spec_at(post, k_off, cur) == spec_at(pre, k_off, largest),
        spec_at(post, k_off, largest) == spec_at(pre, k_off, cur),
        forall|i: int| 0 <= i < k_len && i != cur && i != largest ==>
            #[trigger] spec_at(post, k_off, i) == spec_at(pre, k_off, i),
        spec_at(post, t_off, cur) == spec_at(pre, t_off, largest),
        spec_at(post, t_off, largest) == spec_at(pre, t_off, cur),
        forall|i: int| 0 <= i < k_len && i != cur && i != largest ==>
            #[trigger] spec_at(post, t_off, i) == spec_at(pre, t_off, i),
    ensures
        forall|i: int| root <= i < heap_len && i != largest ==>
            #[trigger] spec_heap_node_ok_kt(post, k_off, t_off, heap_len, i),
        ({
            let gl = 2 * largest + 1;
            let gr = 2 * largest + 2;
            &&& (largest - 1) / 2 == cur
            &&& (gl < heap_len ==> spec_kt_le(post, k_off, t_off, gl, cur))
            &&& (gr < heap_len ==> spec_kt_le(post, k_off, t_off, gr, cur))
        }),
{
    assert forall|i: int| root <= i < heap_len && i != largest implies
        #[trigger] spec_heap_node_ok_kt(post, k_off, t_off, heap_len, i)
    by {
        let l = 2 * i + 1;
        let r = 2 * i + 2;
        if i == cur {
            if l == largest {
                if r < heap_len {
                    assert(spec_at(post, k_off, r) == spec_at(pre, k_off, r));
                    assert(spec_at(post, t_off, r) == spec_at(pre, t_off, r));
                }
            } else {
                assert(r == largest);
                assert(spec_at(post, k_off, l) == spec_at(pre, k_off, l));
                assert(spec_at(post, t_off, l) == spec_at(pre, t_off, l));
            }
        } else if cur > root && i == (cur - 1) / 2 {
            assert(spec_heap_node_ok_kt(pre, k_off, t_off, heap_len, i));
            assert(spec_at(post, k_off, i) == spec_at(pre, k_off, i));
            assert(spec_at(post, t_off, i) == spec_at(pre, t_off, i));
            assert(l != largest && r != largest);
            if l < heap_len && l != cur {
                assert(spec_at(post, k_off, l) == spec_at(pre, k_off, l));
                assert(spec_at(post, t_off, l) == spec_at(pre, t_off, l));
            }
            if r < heap_len && r != cur {
                assert(spec_at(post, k_off, r) == spec_at(pre, k_off, r));
                assert(spec_at(post, t_off, r) == spec_at(pre, t_off, r));
            }
        } else {
            assert(spec_heap_node_ok_kt(pre, k_off, t_off, heap_len, i));
            assert(l != cur && r != cur && l != largest && r != largest);
            assert(spec_at(post, k_off, i) == spec_at(pre, k_off, i));
            assert(spec_at(post, t_off, i) == spec_at(pre, t_off, i));
            if l < heap_len {
                assert(spec_at(post, k_off, l) == spec_at(pre, k_off, l));
                assert(spec_at(post, t_off, l) == spec_at(pre, t_off, l));
            }
            if r < heap_len {
                assert(spec_at(post, k_off, r) == spec_at(pre, k_off, r));
                assert(spec_at(post, t_off, r) == spec_at(pre, t_off, r));
            }
        }
    };
    assert((largest - 1) / 2 == cur);
    assert(spec_heap_node_ok_kt(pre, k_off, t_off, heap_len, largest));
    let gl = 2 * largest + 1;
    let gr = 2 * largest + 2;
    if gl < heap_len {
        assert(spec_at(post, k_off, gl) == spec_at(pre, k_off, gl));
        assert(spec_at(post, t_off, gl) == spec_at(pre, t_off, gl));
    }
    if gr < heap_len {
        assert(spec_at(post, k_off, gr) == spec_at(pre, k_off, gr));
        assert(spec_at(post, t_off, gr) == spec_at(pre, t_off, gr));
    }
}

/// Sift down element at `root` within `(key, tag)` max-heap `[0..heap_len)`.
/// Proves exact max-heap restoration, simultaneous permutation `q` on `key`, `tag`, and
/// optional `payload`, untouched suffix `[heap_len..k_len)`, memory isolation outside
/// `key`/`tag`/`payload`, and step count `<= ceil_log2(k_len) + 1`.
fn sift_down_kpt(
    mem: &mut [i64],
    k_off: usize,
    k_len: usize,
    p_off: usize,
    t_off: usize,
    has_payload: bool,
    root: usize,
    heap_len: usize,
    max_sift: u64,
) -> (out: (u64, Ghost<Seq<int>>))
    requires
        k_len <= MAX_REGION_LEN,
        k_off + k_len <= old(mem).len(),
        t_off + k_len <= old(mem).len(),
        !has_payload || p_off + k_len <= old(mem).len(),
        k_len == 0 || (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
        !has_payload || k_len == 0 || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
        !has_payload || k_len == 0 || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
        root < heap_len,
        heap_len <= k_len,
        spec_is_max_heap_kt(old(mem)@, k_off as int, t_off as int, root as int + 1, heap_len as int),
        max_sift as nat == spec_ceil_log2(k_len as nat) + 1nat,
    ensures
        final(mem).len() == old(mem).len(),
        spec_is_max_heap_kt(final(mem)@, k_off as int, t_off as int, root as int, heap_len as int),
        spec_is_perm(out.1@, k_len as int),
        forall|j: int| 0 <= j < heap_len as int ==> 0 <= #[trigger] out.1@[j] < heap_len as int,
        forall|j: int| heap_len as int <= j < k_len as int ==> #[trigger] out.1@[j] == j,
        spec_permuted_by(old(mem)@, final(mem)@, k_off as int, k_len as int, out.1@),
        spec_permuted_by(old(mem)@, final(mem)@, t_off as int, k_len as int, out.1@),
        has_payload ==> spec_permuted_by(old(mem)@, final(mem)@, p_off as int, k_len as int, out.1@),
        forall|idx: int| 0 <= idx < old(mem).len()
            && !(k_off as int <= idx && idx < k_off as int + k_len as int)
            && !(t_off as int <= idx && idx < t_off as int + k_len as int)
            && !((has_payload) && (p_off as int <= idx && idx < p_off as int + k_len as int))
            ==> final(mem)[idx] == old(mem)[idx],
        out.0 <= max_sift,
{
    let ghost orig_mem = mem@;
    let mut cur: usize = root;
    let mut steps: u64 = 0u64;
    let mut span_rem: u64 = k_len as u64;
    let ghost mut q: Seq<int> = spec_perm_id(k_len as int);
    proof {
        lemma_perm_id(orig_mem, k_off as int, k_len as int);
        lemma_perm_id(orig_mem, t_off as int, k_len as int);
        if has_payload {
            lemma_perm_id(orig_mem, p_off as int, k_len as int);
        }
        assert(steps + spec_ceil_log2(span_rem as nat) + 1nat == max_sift as nat);
        assert((heap_len as int) <= (cur as int + 1) * (span_rem as int)) by (nonlinear_arith)
            requires heap_len <= k_len, span_rem == k_len as u64, cur >= 0;
    }
    loop
        invariant
            orig_mem == old(mem)@,
            mem.len() == old(mem).len(),
            root <= cur < heap_len,
            heap_len <= k_len <= MAX_REGION_LEN,
            k_off + k_len <= mem.len(),
            t_off + k_len <= mem.len(),
            !has_payload || p_off + k_len <= mem.len(),
            k_len == 0 || (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
            !has_payload || k_len == 0 || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
            !has_payload || k_len == 0 || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
            forall|i: int| root as int <= i < heap_len as int && i != cur as int ==>
                #[trigger] spec_heap_node_ok_kt(mem@, k_off as int, t_off as int, heap_len as int, i),
            cur > root ==> {
                let p = (cur as int - 1) / 2;
                let l = 2 * (cur as int) + 1;
                let r = 2 * (cur as int) + 2;
                &&& p >= root as int
                &&& (l < heap_len as int ==> spec_kt_le(mem@, k_off as int, t_off as int, l, p))
                &&& (r < heap_len as int ==> spec_kt_le(mem@, k_off as int, t_off as int, r, p))
            },
            spec_is_perm(q, k_len as int),
            forall|j: int| 0 <= j < heap_len as int ==> 0 <= #[trigger] q[j] < heap_len as int,
            forall|j: int| heap_len as int <= j < k_len as int ==> #[trigger] q[j] == j,
            spec_permuted_by(orig_mem, mem@, k_off as int, k_len as int, q),
            spec_permuted_by(orig_mem, mem@, t_off as int, k_len as int, q),
            has_payload ==> spec_permuted_by(orig_mem, mem@, p_off as int, k_len as int, q),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(k_off as int <= idx && idx < k_off as int + k_len as int)
                && !(t_off as int <= idx && idx < t_off as int + k_len as int)
                && !((has_payload) && (p_off as int <= idx && idx < p_off as int + k_len as int))
                ==> mem[idx] == orig_mem[idx],
            span_rem >= 1,
            (heap_len as int) <= (cur as int + 1) * (span_rem as int),
            steps + spec_ceil_log2(span_rem as nat) + 1nat <= max_sift as nat,
        decreases heap_len - cur,
    {
        let left = 2 * cur + 1;
        if left >= heap_len {
            proof {
                assert(spec_heap_node_ok_kt(mem@, k_off as int, t_off as int, heap_len as int, cur as int));
            }
            return (steps + 1u64, Ghost(q));
        }
        let mut largest = cur;
        if kt_gt_exec(mem, k_off, t_off, left, largest) {
            largest = left;
        }
        let right = left + 1;
        if right < heap_len && kt_gt_exec(mem, k_off, t_off, right, largest) {
            largest = right;
        }
        if largest == cur {
            proof {
                assert(spec_heap_node_ok_kt(mem@, k_off as int, t_off as int, heap_len as int, cur as int));
            }
            return (steps + 1u64, Ghost(q));
        }
        let ghost pre = mem@;
        let ghost old_q = q;
        swap_kpt(mem, k_off, k_len, p_off, t_off, has_payload, cur, largest);
        let next_span: u64 = (span_rem / 2u64) + (span_rem % 2u64);
        proof {
            // 1. Update permutation witness q across key, tag, and optional payload
            q = spec_perm_swap(old_q, cur as int, largest as int);
            lemma_swap_keeps_perm(orig_mem, pre, mem@, k_off as int, k_len as int, old_q, cur as int, largest as int);
            lemma_swap_keeps_perm(orig_mem, pre, mem@, t_off as int, k_len as int, old_q, cur as int, largest as int);
            if has_payload {
                lemma_swap_keeps_perm(orig_mem, pre, mem@, p_off as int, k_len as int, old_q, cur as int, largest as int);
            }
            assert forall|j: int| 0 <= j < heap_len as int implies 0 <= #[trigger] q[j] < heap_len as int by {
                if j == cur as int {
                    assert(q[j] == old_q[largest as int]);
                } else if j == largest as int {
                    assert(q[j] == old_q[cur as int]);
                } else {
                    assert(q[j] == old_q[j]);
                }
            };
            assert forall|j: int| heap_len as int <= j < k_len as int implies #[trigger] q[j] == j by {
                assert(j != cur as int && j != largest as int);
                assert(q[j] == old_q[j]);
            };

            // 2. Restore heap invariant & parent invariant via extracted helper lemma
            lemma_sift_swap_restores_heap_kt(
                pre, mem@, k_off as int, t_off as int, k_len as int,
                root as int, heap_len as int, cur as int, largest as int,
            );

            // 3. Span halving bound
            assert(span_rem > 1u64) by (nonlinear_arith)
                requires
                    (heap_len as int) <= (cur as int + 1) * (span_rem as int),
                    2 * (cur as int) + 1 < heap_len as int,
                    cur >= 0, span_rem >= 1;
            assert(next_span as int == (span_rem as int + 1) / 2);
            assert(2 * (next_span as int) >= span_rem as int);
            assert((largest as int + 1) >= 2 * (cur as int + 1));
            assert((heap_len as int) <= (largest as int + 1) * (next_span as int)) by (nonlinear_arith)
                requires
                    (heap_len as int) <= (cur as int + 1) * (span_rem as int),
                    (largest as int + 1) >= 2 * (cur as int + 1),
                    2 * (next_span as int) >= span_rem as int,
                    cur >= 0, next_span >= 1;
            assert(spec_ceil_log2(span_rem as nat) == 1nat + spec_ceil_log2(next_span as nat));
        }
        cur = largest;
        steps = steps + 1u64;
        span_rem = next_span;
    }
}

/// Proved stable in-place O(n log n) heapsort on `key` using `tag` for original-index
/// tie-breaking (and co-permuting `payload` if `has_payload`).
/// Proves:
///   - `perm` is a permutation of `0..k_len`
///   - `key` (and `payload` when `has_payload`) are permuted by the exact same `perm`
///   - `tag[i] == perm[i]` (exact original index of every output element)
///   - Strict ascending `(key, orig_idx)` stability (`spec_strict_sorted_kt`) and key sortedness
///   - Exact memory isolation outside `key`/`tag`/`payload`
///   - Exact step count `<= 1 + 3 * k_len * (ceil_log2(k_len) + 1)`.
fn sort_region_stable(
    mem: &mut [i64],
    k_off: usize,
    k_len: usize,
    p_off: usize,
    t_off: usize,
    has_payload: bool,
) -> (out: (u64, Ghost<Seq<int>>))
    requires
        k_len <= MAX_REGION_LEN,
        k_off + k_len <= old(mem).len(),
        t_off + k_len <= old(mem).len(),
        !has_payload || p_off + k_len <= old(mem).len(),
        k_len == 0 || (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
        !has_payload || k_len == 0 || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
        !has_payload || k_len == 0 || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
    ensures
        final(mem).len() == old(mem).len(),
        spec_is_perm(out.1@, k_len as int),
        spec_permuted_by(old(mem)@, final(mem)@, k_off as int, k_len as int, out.1@),
        has_payload ==> spec_permuted_by(old(mem)@, final(mem)@, p_off as int, k_len as int, out.1@),
        forall|i: int| 0 <= i < k_len as int ==> #[trigger] spec_at(final(mem)@, t_off as int, i) == out.1@[i],
        spec_sorted_range(final(mem)@, k_off as int, 0, k_len as int),
        spec_strict_sorted_kt(final(mem)@, k_off as int, t_off as int, k_len as int),
        forall|idx: int| 0 <= idx < old(mem).len()
            && !(k_off as int <= idx && idx < k_off as int + k_len as int)
            && !(t_off as int <= idx && idx < t_off as int + k_len as int)
            && !((has_payload) && (p_off as int <= idx && idx < p_off as int + k_len as int))
            ==> final(mem)[idx] == old(mem)[idx],
        out.0 as nat <= 1nat + 3nat * (k_len as nat) * (spec_ceil_log2(k_len as nat) + 1nat),
{
    let ghost orig_mem = mem@;
    if k_len == 0 {
        return (1u64, Ghost(spec_perm_id(0)));
    }
    if k_len == 1 {
        mem[t_off] = 0i64;
        proof {
            assert(spec_ceil_log2(1nat) == 0nat);
        }
        return (2u64, Ghost(spec_perm_id(1)));
    }

    let max_sift: u64 = ceil_log2_u64(k_len as u64) + 1u64;
    let mut total_steps: u64 = 1u64;

    // Phase 0: Initialize tag[0..k_len] = 0..k_len (fits i64 since k_len <= MAX_REGION_LEN)
    let mut ti: usize = 0;
    while ti < k_len
        invariant
            orig_mem == old(mem)@,
            mem.len() == old(mem).len(),
            0 <= ti <= k_len <= MAX_REGION_LEN,
            k_off + k_len <= mem.len(),
            t_off + k_len <= mem.len(),
            !has_payload || p_off + k_len <= mem.len(),
            (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
            !has_payload || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
            !has_payload || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
            forall|j: int| 0 <= j < ti as int ==> #[trigger] spec_at(mem@, t_off as int, j) == j,
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(t_off as int <= idx && idx < t_off as int + k_len as int)
                ==> mem[idx] == orig_mem[idx],
            total_steps as nat == 1nat + ti as nat,
        decreases k_len - ti,
    {
        let ghost pre_t = mem@;
        mem[t_off + ti] = ti as i64;
        proof {
            assert forall|j: int| 0 <= j < (ti + 1) as int implies #[trigger] spec_at(mem@, t_off as int, j) == j by {
                if j == ti as int {
                    assert(spec_at(mem@, t_off as int, j) == (ti as i64) as int);
                } else {
                    assert(spec_at(mem@, t_off as int, j) == spec_at(pre_t, t_off as int, j));
                }
            };
        }
        total_steps = total_steps + 1u64;
        ti = ti + 1;
    }

    let ghost m_tagged = mem@;
    let ghost mut perm: Seq<int> = spec_perm_id(k_len as int);
    proof {
        assert(spec_permuted_by(orig_mem, m_tagged, k_off as int, k_len as int, perm)) by {
            assert forall|j: int| 0 <= j < k_len as int implies #[trigger] spec_at(m_tagged, k_off as int, j) == spec_at(orig_mem, k_off as int, perm[j]) by {
                let idx = k_off as int + j;
                assert(!(t_off as int <= idx && idx < t_off as int + k_len as int));
            };
        };
        if has_payload {
            assert(spec_permuted_by(orig_mem, m_tagged, p_off as int, k_len as int, perm)) by {
                assert forall|j: int| 0 <= j < k_len as int implies #[trigger] spec_at(m_tagged, p_off as int, j) == spec_at(orig_mem, p_off as int, perm[j]) by {
                    let idx = p_off as int + j;
                    assert(!(t_off as int <= idx && idx < t_off as int + k_len as int));
                };
            };
        }
        lemma_perm_id(m_tagged, t_off as int, k_len as int);
        assert(spec_ceil_log2(k_len as nat) >= 1nat);
    }

    // Phase 1: Build (key, tag) max-heap bottom-up
    let mut i: usize = k_len;
    while i > 0
        invariant
            orig_mem == old(mem)@,
            m_tagged.len() == orig_mem.len(),
            mem.len() == old(mem).len(),
            2 <= k_len <= MAX_REGION_LEN,
            0 <= i <= k_len,
            k_off + k_len <= mem.len(),
            t_off + k_len <= mem.len(),
            !has_payload || p_off + k_len <= mem.len(),
            (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
            !has_payload || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
            !has_payload || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
            forall|j: int| 0 <= j < k_len as int ==> #[trigger] spec_at(m_tagged, t_off as int, j) == j,
            spec_is_max_heap_kt(mem@, k_off as int, t_off as int, i as int, k_len as int),
            spec_is_perm(perm, k_len as int),
            spec_permuted_by(orig_mem, mem@, k_off as int, k_len as int, perm),
            spec_permuted_by(m_tagged, mem@, t_off as int, k_len as int, perm),
            has_payload ==> spec_permuted_by(orig_mem, mem@, p_off as int, k_len as int, perm),
            2u64 <= max_sift <= 65u64,
            max_sift as nat == spec_ceil_log2(k_len as nat) + 1nat,
            total_steps as nat <= 1nat + (k_len as nat) + ((k_len - i) as nat) * (max_sift as nat),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(k_off as int <= idx && idx < k_off as int + k_len as int)
                && !(t_off as int <= idx && idx < t_off as int + k_len as int)
                && !((has_payload) && (p_off as int <= idx && idx < p_off as int + k_len as int))
                ==> mem[idx] == orig_mem[idx],
        decreases i,
    {
        i = i - 1;
        let ghost pre_sift = mem@;
        let ghost old_perm = perm;
        let (s, q) = sift_down_kpt(mem, k_off, k_len, p_off, t_off, has_payload, i, k_len, max_sift);
        proof {
            perm = spec_perm_compose(old_perm, q@);
            lemma_perm_compose(orig_mem, pre_sift, mem@, k_off as int, k_len as int, old_perm, q@);
            lemma_perm_compose(m_tagged, pre_sift, mem@, t_off as int, k_len as int, old_perm, q@);
            if has_payload {
                lemma_perm_compose(orig_mem, pre_sift, mem@, p_off as int, k_len as int, old_perm, q@);
            }
            assert(((k_len - i) as nat) * (max_sift as nat)
                == ((k_len - (i + 1)) as nat) * (max_sift as nat) + (max_sift as nat)) by (nonlinear_arith)
                requires i < k_len;
            assert(1nat + (k_len as nat) + ((k_len - i) as nat) * (max_sift as nat) <= u64::MAX as nat) by (nonlinear_arith)
                requires i < k_len, k_len <= MAX_REGION_LEN, max_sift <= 65u64;
        }
        total_steps = total_steps + s;
    }

    // Phase 2: Extract max repeatedly into sorted suffix [end .. k_len]
    let mut end: usize = k_len;
    while end > 1
        invariant
            orig_mem == old(mem)@,
            m_tagged.len() == orig_mem.len(),
            mem.len() == old(mem).len(),
            2 <= k_len <= MAX_REGION_LEN,
            1 <= end <= k_len,
            k_off + k_len <= mem.len(),
            t_off + k_len <= mem.len(),
            !has_payload || p_off + k_len <= mem.len(),
            (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
            !has_payload || (k_off + k_len <= p_off) || (p_off + k_len <= k_off),
            !has_payload || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
            forall|j: int| 0 <= j < k_len as int ==> #[trigger] spec_at(m_tagged, t_off as int, j) == j,
            spec_is_max_heap_kt(mem@, k_off as int, t_off as int, 0, end as int),
            spec_sorted_range_kt(mem@, k_off as int, t_off as int, end as int, k_len as int),
            spec_prefix_le_suffix_kt(mem@, k_off as int, t_off as int, end as int, k_len as int),
            spec_is_perm(perm, k_len as int),
            spec_permuted_by(orig_mem, mem@, k_off as int, k_len as int, perm),
            spec_permuted_by(m_tagged, mem@, t_off as int, k_len as int, perm),
            has_payload ==> spec_permuted_by(orig_mem, mem@, p_off as int, k_len as int, perm),
            2u64 <= max_sift <= 65u64,
            max_sift as nat == spec_ceil_log2(k_len as nat) + 1nat,
            total_steps as nat <= 1nat + (k_len as nat) + (k_len as nat) * (max_sift as nat)
                + ((k_len - end) as nat) * (max_sift as nat + 1nat),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(k_off as int <= idx && idx < k_off as int + k_len as int)
                && !(t_off as int <= idx && idx < t_off as int + k_len as int)
                && !((has_payload) && (p_off as int <= idx && idx < p_off as int + k_len as int))
                ==> mem[idx] == orig_mem[idx],
        decreases end,
    {
        let ghost pre_swap = mem@;
        let ghost perm_pre = perm;
        let new_end = end - 1;
        proof {
            assert forall|j: int| 0 <= j < end as int implies
                #[trigger] spec_kt_le(pre_swap, k_off as int, t_off as int, j, 0)
            by {
                lemma_max_heap_root_ge_all_kt(pre_swap, k_off as int, t_off as int, end as int, j);
            };
        }
        swap_kpt(mem, k_off, k_len, p_off, t_off, has_payload, 0, new_end);
        let ghost post_swap = mem@;
        let ghost perm_mid = spec_perm_swap(perm_pre, 0, new_end as int);
        proof {
            lemma_swap_keeps_perm(orig_mem, pre_swap, post_swap, k_off as int, k_len as int, perm_pre, 0, new_end as int);
            lemma_swap_keeps_perm(m_tagged, pre_swap, post_swap, t_off as int, k_len as int, perm_pre, 0, new_end as int);
            if has_payload {
                lemma_swap_keeps_perm(orig_mem, pre_swap, post_swap, p_off as int, k_len as int, perm_pre, 0, new_end as int);
            }
            assert forall|j: int| 1 <= j < new_end as int implies
                #[trigger] spec_heap_node_ok_kt(post_swap, k_off as int, t_off as int, new_end as int, j)
            by {
                assert(spec_heap_node_ok_kt(pre_swap, k_off as int, t_off as int, end as int, j));
                let l = 2 * j + 1;
                let r = 2 * j + 2;
                assert(spec_at(post_swap, k_off as int, j) == spec_at(pre_swap, k_off as int, j));
                assert(spec_at(post_swap, t_off as int, j) == spec_at(pre_swap, t_off as int, j));
                if l < new_end as int {
                    assert(spec_at(post_swap, k_off as int, l) == spec_at(pre_swap, k_off as int, l));
                    assert(spec_at(post_swap, t_off as int, l) == spec_at(pre_swap, t_off as int, l));
                }
                if r < new_end as int {
                    assert(spec_at(post_swap, k_off as int, r) == spec_at(pre_swap, k_off as int, r));
                    assert(spec_at(post_swap, t_off as int, r) == spec_at(pre_swap, t_off as int, r));
                }
            };
        }
        let (s, q) = sift_down_kpt(mem, k_off, k_len, p_off, t_off, has_payload, 0, new_end, max_sift);
        proof {
            perm = spec_perm_compose(perm_mid, q@);
            lemma_perm_compose(orig_mem, post_swap, mem@, k_off as int, k_len as int, perm_mid, q@);
            lemma_perm_compose(m_tagged, post_swap, mem@, t_off as int, k_len as int, perm_mid, q@);
            if has_payload {
                lemma_perm_compose(orig_mem, post_swap, mem@, p_off as int, k_len as int, perm_mid, q@);
            }

            // Pivot at new_end equals old root 0
            assert(q@[new_end as int] == new_end as int);
            assert(spec_at(mem@, k_off as int, new_end as int) == spec_at(post_swap, k_off as int, new_end as int));
            assert(spec_at(mem@, t_off as int, new_end as int) == spec_at(post_swap, t_off as int, new_end as int));
            assert(spec_at(post_swap, k_off as int, new_end as int) == spec_at(pre_swap, k_off as int, 0));
            assert(spec_at(post_swap, t_off as int, new_end as int) == spec_at(pre_swap, t_off as int, 0));

            // Every element in [0..new_end) in post_swap is <= pivot at new_end
            assert forall|j: int| 0 <= j < new_end as int implies
                #[trigger] spec_kt_le(post_swap, k_off as int, t_off as int, j, new_end as int)
            by {
                if j == 0 {
                    assert(spec_at(post_swap, k_off as int, 0) == spec_at(pre_swap, k_off as int, new_end as int));
                    assert(spec_at(post_swap, t_off as int, 0) == spec_at(pre_swap, t_off as int, new_end as int));
                    assert(spec_kt_le(pre_swap, k_off as int, t_off as int, new_end as int, 0));
                } else {
                    assert(spec_at(post_swap, k_off as int, j) == spec_at(pre_swap, k_off as int, j));
                    assert(spec_at(post_swap, t_off as int, j) == spec_at(pre_swap, t_off as int, j));
                    assert(spec_kt_le(pre_swap, k_off as int, t_off as int, j, 0));
                }
            };

            // Every element in [0..new_end) after sift came from q@[j] in [0..new_end) of post_swap, so <= pivot!
            assert forall|j: int| 0 <= j < new_end as int implies
                #[trigger] spec_kt_le(mem@, k_off as int, t_off as int, j, new_end as int)
            by {
                let src = q@[j];
                assert(0 <= src < new_end as int);
                assert(spec_at(mem@, k_off as int, j) == spec_at(post_swap, k_off as int, src));
                assert(spec_at(mem@, t_off as int, j) == spec_at(post_swap, t_off as int, src));
                assert(spec_kt_le(post_swap, k_off as int, t_off as int, src, new_end as int));
            };

            // Sortedness of [new_end .. k_len]
            assert forall|a: int, b: int| new_end as int <= a < b < k_len as int
                implies #[trigger] spec_kt_le(mem@, k_off as int, t_off as int, a, b)
            by {
                assert(q@[a] == a && q@[b] == b);
                assert(spec_at(mem@, k_off as int, a) == spec_at(post_swap, k_off as int, a));
                assert(spec_at(mem@, t_off as int, a) == spec_at(post_swap, t_off as int, a));
                assert(spec_at(mem@, k_off as int, b) == spec_at(post_swap, k_off as int, b));
                assert(spec_at(mem@, t_off as int, b) == spec_at(post_swap, t_off as int, b));
                if a == new_end as int {
                    assert(spec_at(post_swap, k_off as int, b) == spec_at(pre_swap, k_off as int, b));
                    assert(spec_at(post_swap, t_off as int, b) == spec_at(pre_swap, t_off as int, b));
                    assert(spec_kt_le(pre_swap, k_off as int, t_off as int, 0, b));
                } else {
                    assert(spec_at(post_swap, k_off as int, a) == spec_at(pre_swap, k_off as int, a));
                    assert(spec_at(post_swap, t_off as int, a) == spec_at(pre_swap, t_off as int, a));
                    assert(spec_at(post_swap, k_off as int, b) == spec_at(pre_swap, k_off as int, b));
                    assert(spec_at(post_swap, t_off as int, b) == spec_at(pre_swap, t_off as int, b));
                    assert(spec_kt_le(pre_swap, k_off as int, t_off as int, a, b));
                }
            };

            // Prefix [0..new_end) <= suffix [new_end..k_len)
            assert forall|a: int, b: int| 0 <= a < new_end as int && new_end as int <= b < k_len as int
                implies #[trigger] spec_kt_le(mem@, k_off as int, t_off as int, a, b)
            by {
                assert(spec_kt_le(mem@, k_off as int, t_off as int, a, new_end as int));
                if b > new_end as int {
                    assert(spec_kt_le(mem@, k_off as int, t_off as int, new_end as int, b));
                }
            };

            assert(((k_len - new_end) as nat) * (max_sift as nat + 1nat)
                == ((k_len - end) as nat) * (max_sift as nat + 1nat) + (max_sift as nat + 1nat)) by (nonlinear_arith)
                requires new_end + 1 == end, end <= k_len;
            assert(1nat + (k_len as nat) + (k_len as nat) * (max_sift as nat)
                + ((k_len - new_end) as nat) * (max_sift as nat + 1nat) <= u64::MAX as nat) by (nonlinear_arith)
                requires new_end < k_len, k_len <= MAX_REGION_LEN, max_sift <= 65u64;
        }
        total_steps = total_steps + s + 1u64;
        end = new_end;
    }

    proof {
        // Tag region holds exact original indices `perm`
        assert forall|j: int| 0 <= j < k_len as int implies #[trigger] spec_at(mem@, t_off as int, j) == perm[j] by {
            let p = perm[j];
            assert(0 <= p < k_len as int);
            assert(spec_at(mem@, t_off as int, j) == spec_at(m_tagged, t_off as int, p));
            assert(spec_at(m_tagged, t_off as int, p) == p);
        };
        // Full range [0..k_len) is sorted in (key, tag) order, hence strictly sorted (distinct tags)
        assert(spec_sorted_range_kt(mem@, k_off as int, t_off as int, 0, k_len as int)) by {
            assert forall|a: int, b: int| 0 <= a < b < k_len as int
                implies #[trigger] spec_kt_le(mem@, k_off as int, t_off as int, a, b)
            by {
                if a == 0 {
                    assert(0 <= 0 < end as int && end as int <= b < k_len as int);
                }
            };
        };
        assert(spec_strict_sorted_kt(mem@, k_off as int, t_off as int, k_len as int)) by {
            assert forall|a: int, b: int| 0 <= a < b < k_len as int
                implies #[trigger] spec_kt_lt(mem@, k_off as int, t_off as int, a, b)
            by {
                assert(spec_kt_le(mem@, k_off as int, t_off as int, a, b));
                assert(spec_at(mem@, t_off as int, a) == perm[a]);
                assert(spec_at(mem@, t_off as int, b) == perm[b]);
                assert(perm[a] != perm[b]);
            };
        };
        assert(spec_sorted_range(mem@, k_off as int, 0, k_len as int)) by {
            assert forall|a: int, b: int| 0 <= a < b < k_len as int
                implies #[trigger] spec_at(mem@, k_off as int, a) <= #[trigger] spec_at(mem@, k_off as int, b)
            by {
                assert(spec_kt_lt(mem@, k_off as int, t_off as int, a, b));
            };
        };
        // Step count bound: 1 + n + n*m + n*(m+1) = 1 + n*(2m + 2) <= 1 + 3*n*m (since m >= 2)
        assert(((k_len - end) as nat) * (max_sift as nat + 1nat) <= (k_len as nat) * (max_sift as nat + 1nat)) by (nonlinear_arith)
            requires 1 <= end <= k_len;
        assert(total_steps as nat <= 1nat + 3nat * (k_len as nat) * (max_sift as nat)) by (nonlinear_arith)
            requires
                k_len >= 2,
                max_sift >= 2,
                total_steps as nat <= 1nat + (k_len as nat) + (k_len as nat) * (max_sift as nat)
                    + (k_len as nat) * (max_sift as nat + 1nat);
    }
    (total_steps, Ghost(perm))
}

// ============================================================================
// Section 6: Proved Deterministic Reference Interpreter (`exec_prog_v1`)
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ExecResult {
    pub ok: bool,
    pub steps: u64,
    pub cert: ProgCert,
}

/// Verified helper for `OpV1::Reduce`: proves exact equality with `spec_fold`.
fn exec_reduce_region(
    mem: &[i64],
    s_off: usize,
    s_len: usize,
    rop: RedOp,
) -> (out: (i64, u64))
    requires
        s_len <= MAX_REGION_LEN,
        s_off + s_len <= mem.len(),
    ensures
        out.0 == spec_fold(rop, mem@.subrange(s_off as int, s_off as int + s_len as int)),
        out.1 == 1u64 + s_len as u64,
{
    let ghost src_seq = mem@.subrange(s_off as int, s_off as int + s_len as int);
    let mut acc = red_identity(rop);
    let mut i: usize = 0;
    proof {
        assert(src_seq.subrange(0, 0).len() == 0);
    }
    while i < s_len
        invariant
            0 <= i <= s_len <= MAX_REGION_LEN,
            s_off + s_len <= mem.len(),
            src_seq == mem@.subrange(s_off as int, s_off as int + s_len as int),
            acc == spec_fold(rop, src_seq.subrange(0, i as int)),
        decreases s_len - i,
    {
        let x = mem[s_off + i];
        acc = eval_red(rop, acc, x);
        proof {
            let next_sub = src_seq.subrange(0, i as int + 1);
            assert(next_sub =~= src_seq.subrange(0, i as int).push(x));
            lemma_fold_push(rop, src_seq.subrange(0, i as int), x);
        }
        i = i + 1;
    }
    proof {
        assert(src_seq.subrange(0, s_len as int) =~= src_seq);
    }
    (acc, 1u64 + s_len as u64)
}

/// Verified helper for `OpV1::Scan` (supports both disjoint `dst != src` and in-place `dst == src`):
/// proves exact element-wise equality with `spec_scan_elem_result` across all 4 `(inclusive, reverse)` modes.
fn exec_scan_region(
    mem: &mut [i64],
    d_off: usize,
    d_len: usize,
    s_off: usize,
    s_len: usize,
    rop: RedOp,
    inclusive: bool,
    reverse: bool,
) -> (steps: u64)
    requires
        d_len <= MAX_REGION_LEN,
        s_len <= MAX_REGION_LEN,
        d_off + d_len <= old(mem).len(),
        s_off + s_len <= old(mem).len(),
        (d_off == s_off && d_len == s_len)
            || d_len == 0
            || s_len == 0
            || (d_off + d_len <= s_off)
            || (s_off + s_len <= d_off),
    ensures
        final(mem).len() == old(mem).len(),
        forall|k: int| 0 <= k < d_len as int ==>
            #[trigger] spec_at(final(mem)@, d_off as int, k)
                == spec_scan_elem_result(
                    old(mem)@.subrange(s_off as int, s_off as int + s_len as int),
                    d_len as int,
                    rop,
                    inclusive,
                    reverse,
                    k,
                ),
        forall|idx: int| 0 <= idx < old(mem).len()
            && !(d_off as int <= idx && idx < d_off as int + d_len as int)
            ==> final(mem)[idx] == old(mem)[idx],
        steps == 1u64 + d_len as u64,
{
    let ghost orig_mem = mem@;
    let ghost src_seq = orig_mem.subrange(s_off as int, s_off as int + s_len as int);
    let ghost padded = spec_scan_input(src_seq, d_len as int, rop);
    let mut acc = red_identity(rop);
    let mut step: usize = 0;
    proof {
        if !reverse {
            assert(padded.subrange(0, 0).len() == 0);
        } else {
            assert(padded.subrange(d_len as int, d_len as int).len() == 0);
        }
    }
    while step < d_len
        invariant
            orig_mem == old(mem)@,
            src_seq == orig_mem.subrange(s_off as int, s_off as int + s_len as int),
            padded == spec_scan_input(src_seq, d_len as int, rop),
            mem.len() == orig_mem.len(),
            0 <= step <= d_len <= MAX_REGION_LEN,
            s_len <= MAX_REGION_LEN,
            d_off + d_len <= mem.len(),
            s_off + s_len <= mem.len(),
            (d_off == s_off && d_len == s_len)
                || d_len == 0
                || s_len == 0
                || (d_off + d_len <= s_off)
                || (s_off + s_len <= d_off),
            !reverse ==> acc == spec_fold(rop, padded.subrange(0, step as int)),
            reverse ==> acc == spec_fold(rop, padded.subrange((d_len - step) as int, d_len as int)),
            !reverse ==> forall|k: int| 0 <= k < step as int ==>
                #[trigger] spec_at(mem@, d_off as int, k)
                    == spec_scan_elem_result(src_seq, d_len as int, rop, inclusive, false, k),
            reverse ==> forall|k: int| (d_len - step) as int <= k < d_len as int ==>
                #[trigger] spec_at(mem@, d_off as int, k)
                    == spec_scan_elem_result(src_seq, d_len as int, rop, inclusive, true, k),
            !reverse ==> forall|k: int| step as int <= k < d_len as int ==>
                #[trigger] spec_at(mem@, d_off as int, k) == spec_at(orig_mem, d_off as int, k),
            reverse ==> forall|k: int| 0 <= k < (d_len - step) as int ==>
                #[trigger] spec_at(mem@, d_off as int, k) == spec_at(orig_mem, d_off as int, k),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(d_off as int <= idx && idx < d_off as int + d_len as int)
                ==> mem[idx] == orig_mem[idx],
        decreases d_len - step,
    {
        let i = if reverse { d_len - 1 - step } else { step };
        let x = if i < s_len { mem[s_off + i] } else { red_identity(rop) };
        let ghost pre_step_mem = mem@;
        let ghost old_acc = acc;
        proof {
            if i < s_len {
                if d_off == s_off && d_len == s_len {
                    assert(spec_at(mem@, d_off as int, i as int) == spec_at(orig_mem, d_off as int, i as int));
                } else {
                    let sidx = s_off as int + i as int;
                    assert(!(d_off as int <= sidx && sidx < d_off as int + d_len as int));
                }
                assert(x == src_seq[i as int]);
            }
            assert(x == padded[i as int]);
        }
        let next_acc = eval_red(rop, acc, x);
        if inclusive {
            acc = next_acc;
            mem[d_off + i] = acc;
        } else {
            mem[d_off + i] = acc;
            acc = next_acc;
        }
        proof {
            if !reverse {
                let next_sub = padded.subrange(0, step as int + 1);
                assert(next_sub =~= padded.subrange(0, step as int).push(x));
                lemma_fold_push(rop, padded.subrange(0, step as int), x);
                assert(next_acc == spec_fold(rop, next_sub));
                assert forall|k: int| 0 <= k < step as int + 1 implies
                    #[trigger] spec_at(mem@, d_off as int, k)
                        == spec_scan_elem_result(src_seq, d_len as int, rop, inclusive, false, k)
                by {
                    if k == step as int {
                        assert(spec_at(mem@, d_off as int, k) == if inclusive { next_acc } else { old_acc });
                    } else {
                        assert(spec_at(mem@, d_off as int, k) == spec_at(pre_step_mem, d_off as int, k));
                    }
                };
                assert forall|k: int| step as int + 1 <= k < d_len as int implies
                    #[trigger] spec_at(mem@, d_off as int, k) == spec_at(orig_mem, d_off as int, k)
                by {
                    assert(spec_at(mem@, d_off as int, k) == spec_at(pre_step_mem, d_off as int, k));
                };
            } else {
                let tail_sub = padded.subrange((d_len - step) as int, d_len as int);
                let next_sub = padded.subrange(i as int, d_len as int);
                assert(next_sub =~= seq![x] + tail_sub);
                lemma_fold_cons(rop, x, tail_sub);
                lemma_red_comm(rop, old_acc, x);
                assert(next_acc == spec_fold(rop, next_sub));
                assert forall|k: int| i as int <= k < d_len as int implies
                    #[trigger] spec_at(mem@, d_off as int, k)
                        == spec_scan_elem_result(src_seq, d_len as int, rop, inclusive, true, k)
                by {
                    if k == i as int {
                        assert(spec_at(mem@, d_off as int, k) == if inclusive { next_acc } else { old_acc });
                    } else {
                        assert(spec_at(mem@, d_off as int, k) == spec_at(pre_step_mem, d_off as int, k));
                    }
                };
                assert forall|k: int| 0 <= k < i as int implies
                    #[trigger] spec_at(mem@, d_off as int, k) == spec_at(orig_mem, d_off as int, k)
                by {
                    assert(spec_at(mem@, d_off as int, k) == spec_at(pre_step_mem, d_off as int, k));
                };
            }
        }
        step = step + 1;
    }
    1u64 + d_len as u64
}

fn exec_single_op(
    op: OpV1,
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
) -> (steps: u64)
    requires
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions@),
        !matches!(op, OpV1::If { .. } | OpV1::Repeat { .. }),
    ensures
        final(mem).len() == old(mem).len(),
        spec_unmasked_preserved(regions@, old(mem)@, final(mem)@, spec_op_writes_mask(op)),
        steps as nat <= spec_op_single_work(op, regions@),
{
    let ghost orig_mem = mem@;
    match op {
        OpV1::SetConst { dst, val } => {
            regs[dst as usize] = val;
            1u64
        }
        OpV1::SetUn { dst, op: uop, src } => {
            let v = regs[src as usize];
            regs[dst as usize] = eval_un(uop, v);
            1u64
        }
        OpV1::SetBin { dst, op: bop, a, b } => {
            let va = regs[a as usize];
            let vb = regs[b as usize];
            regs[dst as usize] = eval_bin(bop, va, vb);
            1u64
        }
        OpV1::SetBinImm { dst, op: bop, a, imm } => {
            let va = regs[a as usize];
            regs[dst as usize] = eval_bin(bop, va, imm);
            1u64
        }
        OpV1::SetSelect { dst, cond, t, f } => {
            let vc = regs[cond as usize];
            let vt = regs[t as usize];
            let vf = regs[f as usize];
            regs[dst as usize] = if vc != 0i64 { vt } else { vf };
            1u64
        }
        OpV1::SetRegionLen { dst, region } => {
            regs[dst as usize] = regions[region as usize].len as i64;
            1u64
        }
        OpV1::Load { dst, region, idx_reg } => {
            let rd = regions[region as usize];
            let idx_i = regs[idx_reg as usize];
            let v = if idx_i >= 0i64 && (idx_i as usize) < rd.len {
                mem[rd.offset + (idx_i as usize)]
            } else {
                0i64
            };
            regs[dst as usize] = v;
            1u64
        }
        OpV1::Store { region, idx_reg, val_reg } => {
            let rd = regions[region as usize];
            let idx_i = regs[idx_reg as usize];
            let val = regs[val_reg as usize];
            if idx_i >= 0i64 && (idx_i as usize) < rd.len {
                mem[rd.offset + (idx_i as usize)] = val;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, region);
            }
            1u64
        }
        OpV1::Swap { region, idx_a_reg, idx_b_reg } => {
            let rd = regions[region as usize];
            let ia = regs[idx_a_reg as usize];
            let ib = regs[idx_b_reg as usize];
            if ia >= 0i64 && ib >= 0i64 && (ia as usize) < rd.len && (ib as usize) < rd.len {
                let va = mem[rd.offset + (ia as usize)];
                let vb = mem[rd.offset + (ib as usize)];
                mem[rd.offset + (ia as usize)] = vb;
                mem[rd.offset + (ib as usize)] = va;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, region);
            }
            1u64
        }
        OpV1::Fill { dst, val_reg } => {
            let rd = regions[dst as usize];
            let val = regs[val_reg as usize];
            let mut i: usize = 0;
            while i < rd.len
                invariant
                    mem.len() == orig_mem.len(),
                    0 <= i <= rd.len,
                    rd == regions@[dst as int],
                    rd.offset + rd.len <= mem.len(),
                    forall|idx: int| 0 <= idx < orig_mem.len()
                        && !(rd.offset as int <= idx && idx < rd.offset as int + rd.len as int)
                        ==> mem[idx] == orig_mem[idx],
                decreases rd.len - i,
            {
                mem[rd.offset + i] = val;
                i = i + 1;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            1u64 + rd.len as u64
        }
        OpV1::MapUn { dst, src, op: uop } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            let mut i: usize = 0;
            while i < dr.len
                invariant
                    mem.len() == orig_mem.len(),
                    0 <= i <= dr.len,
                    dr == regions@[dst as int],
                    sr == regions@[src as int],
                    dr.offset + dr.len <= mem.len(),
                    sr.offset + sr.len <= mem.len(),
                    forall|idx: int| 0 <= idx < orig_mem.len()
                        && !(dr.offset as int <= idx && idx < dr.offset as int + dr.len as int)
                        ==> mem[idx] == orig_mem[idx],
                decreases dr.len - i,
            {
                let v = if i < sr.len { mem[sr.offset + i] } else { 0i64 };
                mem[dr.offset + i] = eval_un(uop, v);
                i = i + 1;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            1u64 + dr.len as u64
        }
        OpV1::MapBin { dst, a, b, op: bop } => {
            let dr = regions[dst as usize];
            let ar = regions[a as usize];
            let br = regions[b as usize];
            let mut i: usize = 0;
            while i < dr.len
                invariant
                    mem.len() == orig_mem.len(),
                    0 <= i <= dr.len,
                    dr == regions@[dst as int],
                    ar == regions@[a as int],
                    br == regions@[b as int],
                    dr.offset + dr.len <= mem.len(),
                    ar.offset + ar.len <= mem.len(),
                    br.offset + br.len <= mem.len(),
                    forall|idx: int| 0 <= idx < orig_mem.len()
                        && !(dr.offset as int <= idx && idx < dr.offset as int + dr.len as int)
                        ==> mem[idx] == orig_mem[idx],
                decreases dr.len - i,
            {
                let va = if i < ar.len { mem[ar.offset + i] } else { 0i64 };
                let vb = if i < br.len { mem[br.offset + i] } else { 0i64 };
                mem[dr.offset + i] = eval_bin(bop, va, vb);
                i = i + 1;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            1u64 + dr.len as u64
        }
        OpV1::Reduce { dst_reg, src, op: rop } => {
            let sr = regions[src as usize];
            let (acc, steps) = exec_reduce_region(mem, sr.offset, sr.len, rop);
            regs[dst_reg as usize] = acc;
            proof {
                assert(regs@[dst_reg as int] == spec_fold(rop, spec_region_seq(regions@, orig_mem, src as int)));
            }
            steps
        }
        OpV1::Scan { dst, src, op: rop, inclusive, reverse } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            proof {
                if dst != src {
                    assert(spec_regions_disjoint_pair(dr, sr));
                }
            }
            let steps = exec_scan_region(mem, dr.offset, dr.len, sr.offset, sr.len, rop, inclusive, reverse);
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            steps
        }
        OpV1::Gather { dst, table, idx } => {
            let dr = regions[dst as usize];
            let tr = regions[table as usize];
            let ir = regions[idx as usize];
            let mut i: usize = 0;
            while i < dr.len
                invariant
                    mem.len() == orig_mem.len(),
                    0 <= i <= dr.len,
                    dr == regions@[dst as int],
                    tr == regions@[table as int],
                    ir == regions@[idx as int],
                    dr.offset + dr.len <= mem.len(),
                    tr.offset + tr.len <= mem.len(),
                    ir.offset + ir.len <= mem.len(),
                    forall|idx2: int| 0 <= idx2 < orig_mem.len()
                        && !(dr.offset as int <= idx2 && idx2 < dr.offset as int + dr.len as int)
                        ==> mem[idx2] == orig_mem[idx2],
                decreases dr.len - i,
            {
                let v = if i < ir.len {
                    let k = mem[ir.offset + i];
                    if k >= 0i64 && (k as usize) < tr.len {
                        mem[tr.offset + (k as usize)]
                    } else {
                        0i64
                    }
                } else {
                    0i64
                };
                mem[dr.offset + i] = v;
                i = i + 1;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            1u64 + dr.len as u64
        }
        OpV1::Scatter { dst, idx, val } => {
            let dr = regions[dst as usize];
            let ir = regions[idx as usize];
            let vr = regions[val as usize];
            let mut i: usize = 0;
            while i < ir.len
                invariant
                    mem.len() == orig_mem.len(),
                    0 <= i <= ir.len,
                    dr == regions@[dst as int],
                    ir == regions@[idx as int],
                    vr == regions@[val as int],
                    dr.offset + dr.len <= mem.len(),
                    ir.offset + ir.len <= mem.len(),
                    vr.offset + vr.len <= mem.len(),
                    forall|idx2: int| 0 <= idx2 < orig_mem.len()
                        && !(dr.offset as int <= idx2 && idx2 < dr.offset as int + dr.len as int)
                        ==> mem[idx2] == orig_mem[idx2],
                decreases ir.len - i,
            {
                let k = mem[ir.offset + i];
                let v = if i < vr.len { mem[vr.offset + i] } else { 0i64 };
                if k >= 0i64 && (k as usize) < dr.len {
                    mem[dr.offset + (k as usize)] = v;
                }
                i = i + 1;
            }
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            1u64 + ir.len as u64
        }
        OpV1::Compact { dst, dst_len_reg, src, mask } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            let mr = regions[mask as usize];
            let mut out_n: usize = 0;
            let mut i: usize = 0;
            while i < sr.len
                invariant
                    mem.len() == orig_mem.len(),
                    0 <= i <= sr.len,
                    0 <= out_n <= dr.len,
                    dr == regions@[dst as int],
                    sr == regions@[src as int],
                    mr == regions@[mask as int],
                    dr.offset + dr.len <= mem.len(),
                    sr.offset + sr.len <= mem.len(),
                    mr.offset + mr.len <= mem.len(),
                    forall|idx2: int| 0 <= idx2 < orig_mem.len()
                        && !(dr.offset as int <= idx2 && idx2 < dr.offset as int + dr.len as int)
                        ==> mem[idx2] == orig_mem[idx2],
                decreases sr.len - i,
            {
                let keep = if i < mr.len { mem[mr.offset + i] != 0i64 } else { false };
                if keep && out_n < dr.len {
                    mem[dr.offset + out_n] = mem[sr.offset + i];
                    out_n = out_n + 1;
                }
                i = i + 1;
            }
            regs[dst_len_reg as usize] = out_n as i64;
            proof {
                lemma_write_only_in_region_preserves_unmasked(regions@, orig_mem, mem@, dst);
            }
            1u64 + sr.len as u64
        }
        OpV1::SortBy { key, payload, has_payload, tag } => {
            let kr = regions[key as usize];
            let pr = regions[payload as usize];
            let tr = regions[tag as usize];
            proof {
                assert(tag != key);
                assert(spec_regions_disjoint_pair(kr, tr));
                assert(tr.len == kr.len);
                if has_payload {
                    assert(key != payload && tag != payload);
                    assert(spec_regions_disjoint_pair(kr, pr));
                    assert(spec_regions_disjoint_pair(tr, pr));
                    assert(pr.len == kr.len);
                }
            }
            let (s, _perm) = sort_region_stable(mem, kr.offset, kr.len, pr.offset, tr.offset, has_payload);
            proof {
                if has_payload {
                    lemma_write_only_in_three_regions_preserves_unmasked(regions@, orig_mem, mem@, key, payload, tag);
                } else {
                    lemma_write_only_in_two_regions_preserves_unmasked(regions@, orig_mem, mem@, key, tag);
                }
            }
            s
        }
        OpV1::If { .. } | OpV1::Repeat { .. } => {
            proof { assert(false); }
            0u64
        }
    }
}

fn exec_slice(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    start: usize,
    end: usize,
    work_limit: u64,
) -> (steps: u64)
    requires
        start <= end <= prog.len(),
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_slice_wf(prog@, start as int, end as int),
        spec_slice_wf_regions(prog@, regions@, start as int, end as int),
        spec_slice_work(prog@, regions@, start as int, end as int) <= work_limit as nat,
    ensures
        final(mem).len() == old(mem).len(),
        spec_unmasked_preserved(
            regions@,
            old(mem)@,
            final(mem)@,
            spec_slice_writes(prog@, start as int, end as int),
        ),
        steps as nat <= spec_slice_work(prog@, regions@, start as int, end as int),
    decreases end - start,
{
    if start == end {
        return 0u64;
    }
    let ghost m0 = mem@;
    let op = prog[start];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as usize;
            let e_end = t_end + else_len as usize;
            let cond = regs[cond_reg as usize];
            let s_br = if cond != 0i64 {
                exec_slice(prog, regions, mem, regs, t_start, t_end, work_limit)
            } else {
                exec_slice(prog, regions, mem, regs, t_end, e_end, work_limit)
            };
            let ghost m1 = mem@;
            let s_rest = exec_slice(prog, regions, mem, regs, e_end, end, work_limit);
            proof {
                let w_all = spec_slice_writes(prog@, start as int, end as int);
                let w_t = spec_slice_writes(prog@, t_start as int, t_end as int);
                let w_e = spec_slice_writes(prog@, t_end as int, e_end as int);
                let w_r = spec_slice_writes(prog@, e_end as int, end as int);
                lemma_slice_writes_split(prog@, t_start as int, t_end as int, end as int);
                lemma_slice_writes_split(prog@, t_end as int, e_end as int, end as int);
                assert(w_all == (0u16 | (w_t | (w_e | w_r))));
                assert((w_t & (!w_all)) == 0u16) by (bit_vector) requires w_all == (0u16 | (w_t | (w_e | w_r)));
                assert((w_e & (!w_all)) == 0u16) by (bit_vector) requires w_all == (0u16 | (w_t | (w_e | w_r)));
                assert((w_r & (!w_all)) == 0u16) by (bit_vector) requires w_all == (0u16 | (w_t | (w_e | w_r)));
                if cond != 0i64 {
                    lemma_unmasked_trans(regions@, m0, m1, mem@, w_t, w_r, w_all);
                } else {
                    lemma_unmasked_trans(regions@, m0, m1, mem@, w_e, w_r, w_all);
                }
            }
            1u64 + s_br + s_rest
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as usize;
            let mut iter: u32 = 0u32;
            let mut loop_steps: u64 = 1u64;
            let ghost wb = spec_slice_work(prog@, regions@, b_start as int, b_end as int);
            let ghost w_body = spec_slice_writes(prog@, b_start as int, b_end as int);
            while iter < fuel && regs[cond_reg as usize] != 0i64
                invariant
                    mem.len() == m0.len(),
                    0 <= iter <= fuel,
                    b_start == start + 1,
                    b_end == b_start + body_len as usize,
                    b_end <= end <= prog.len(),
                    spec_regions_wf(regions@, mem.len() as int),
                    spec_slice_wf(prog@, b_start as int, b_end as int),
                    spec_slice_wf(prog@, b_end as int, end as int),
                    spec_slice_wf_regions(prog@, regions@, b_start as int, b_end as int),
                    spec_slice_wf_regions(prog@, regions@, b_end as int, end as int),
                    wb == spec_slice_work(prog@, regions@, b_start as int, b_end as int),
                    w_body == spec_slice_writes(prog@, b_start as int, b_end as int),
                    spec_unmasked_preserved(regions@, m0, mem@, w_body),
                    loop_steps as nat <= 1nat + (iter as nat) * (1nat + wb),
                    1nat + (fuel as nat) * (1nat + wb) + spec_slice_work(prog@, regions@, b_end as int, end as int)
                        <= work_limit as nat,
                    (cond_reg as int) < MAX_REGS,
                decreases fuel - iter,
            {
                let ghost m_pre = mem@;
                proof {
                    assert(wb <= work_limit as nat) by (nonlinear_arith)
                        requires
                            iter < fuel,
                            1nat + (fuel as nat) * (1nat + wb) <= work_limit as nat;
                }
                let s_b = exec_slice(prog, regions, mem, regs, b_start, b_end, work_limit);
                proof {
                    assert((w_body & (!w_body)) == 0u16) by (bit_vector);
                    lemma_unmasked_trans(regions@, m0, m_pre, mem@, w_body, w_body, w_body);
                    assert(((iter + 1) as nat) * (1nat + wb) == (iter as nat) * (1nat + wb) + (1nat + wb))
                        by (nonlinear_arith);
                    assert((iter + 1) as nat * (1nat + wb) <= (fuel as nat) * (1nat + wb)) by (nonlinear_arith)
                        requires iter < fuel;
                }
                loop_steps = loop_steps + 1u64 + s_b;
                iter = iter + 1u32;
            }
            let ghost m1 = mem@;
            let s_rest = exec_slice(prog, regions, mem, regs, b_end, end, work_limit);
            proof {
                let w_all = spec_slice_writes(prog@, start as int, end as int);
                let w_r = spec_slice_writes(prog@, b_end as int, end as int);
                lemma_slice_writes_split(prog@, b_start as int, b_end as int, end as int);
                assert(w_all == (0u16 | (w_body | w_r)));
                assert((w_body & (!w_all)) == 0u16) by (bit_vector) requires w_all == (0u16 | (w_body | w_r));
                assert((w_r & (!w_all)) == 0u16) by (bit_vector) requires w_all == (0u16 | (w_body | w_r));
                lemma_unmasked_trans(regions@, m0, m1, mem@, w_body, w_r, w_all);
                assert((iter as nat) * (1nat + wb) <= (fuel as nat) * (1nat + wb)) by (nonlinear_arith)
                    requires iter <= fuel;
            }
            loop_steps + s_rest
        }
        _ => {
            let s1 = exec_single_op(op, regions, mem, regs);
            let ghost m1 = mem@;
            let s2 = exec_slice(prog, regions, mem, regs, start + 1, end, work_limit);
            proof {
                let w1 = spec_op_writes_mask(op);
                let w2 = spec_slice_writes(prog@, start as int + 1, end as int);
                let w_all = w1 | w2;
                lemma_mask_or_contains_left(w1, w2);
                lemma_unmasked_trans(regions@, m0, m1, mem@, w1, w2, w_all);
            }
            s1 + s2
        }
    }
}

/// Gate-8 100% total entry point: validates & certifies `prog`, executes deterministically on
/// `(regions, mem, regs)`, and proves:
///   1. Zero panics / zero UB / total termination
///   2. Exact Region Footprint Non-Interference on all regions outside `cert.writes_mask`
///   3. Exact CerCo Work/Span bound (`steps <= cert.work_bound` and `cert.span_bound <= cert.work_bound`)
pub fn exec_prog_v1(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
) -> (res: ExecResult)
    ensures
        final(mem).len() == old(mem).len(),
        res.ok ==> {
            &&& res.cert.span_bound <= res.cert.work_bound
            &&& res.steps <= res.cert.work_bound
            &&& res.cert.writes_mask == spec_slice_writes(prog@, 0, prog.len() as int)
            &&& res.cert.reads_mask == spec_slice_reads(prog@, 0, prog.len() as int)
            &&& spec_unmasked_preserved(regions@, old(mem)@, final(mem)@, res.cert.writes_mask)
        },
        !res.ok ==> final(mem)@ == old(mem)@,
{
    let cert_opt = certify_prog_v1(prog, regions, mem.len());
    match cert_opt {
        None => ExecResult {
            ok: false,
            steps: 0u64,
            cert: ProgCert {
                reads_mask: 0u16,
                writes_mask: 0u16,
                work_bound: 0u64,
                span_bound: 0u64,
            },
        },
        Some(cert) => {
            let steps = exec_slice(prog, regions, mem, regs, 0, prog.len(), cert.work_bound);
            ExecResult {
                ok: true,
                steps,
                cert,
            }
        }
    }
}

} // verus!
