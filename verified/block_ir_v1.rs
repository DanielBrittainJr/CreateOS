//! CreateOS — Block Language IR v1 (`verified/block_ir_v1.rs`).
//!
//! Expressive, zero-UB, multi-region verified IR designed for general-purpose
//! Ring-3 programs on CreateOS (games, physics, UI, algorithms, AI-built apps).
//!
//! Guarantees proved in Verus (100% `#![no_std]`):
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO `admit`, ZERO floats, ZERO `std`
//!   - 100% Gate 8 total `pub` exec API (ZERO `requires` on any `pub fn`)
//!   - Total zero-UB scalar semantics (wrapping i64/u64, total div/rem, shifts, popcnt, bitrev32)
//!   - 7 proved commutative monoids (`RedOp`) with fold-split theorem for parallel tree reduce/scan
//!   - Pre-proved universal algebraic identities + RelCost monotonic simplifier linked to `spec_step_op`
//!   - Multi-region arbitrary-length memory model (no 8-col / 64-row / 32-op ceiling)
//!   - Closed total operator set: Fill, Map, MapSelect, Reduce, Scan, Gather, Scatter, Compact, SortBy,
//!     total Load/Store/Swap, structured If, and fuel-bounded Repeat with explicit `fuel_exhausted`
//!   - Independent constructive mathematical semantics (`spec_step_op`, `spec_run_slice`, `spec_run_prog`)
//!     and whole-program refinement theorem for `exec_prog_v1` with explicit rejection (`RejectV1`)
//!   - Static CerCo + Parallel `(Work W, Span D)` cost certificate (`span <= work`, `steps <= work`)
//!   - Exact Whole-Arena Frame + Region Read/Write Non-Interference (`lemma_run_prog_reads_only`)
//!   - Proved stable in-place O(n log n) heapsort for `SortBy` (key/payload/tag length-checked,
//!     permutation, co-permuted payload, original-index tie-break stability, and uniqueness)

#![no_std]

mod base {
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

/// Exact signed 2's-complement wrap of any mathematical integer modulo `2^64` into `i64`.
pub open spec fn spec_wrap_i64(x: int) -> i64 {
    let m: int = 0x1_0000_0000_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;
    let r: int = x % m;
    (if r < half { r } else { r - m }) as i64
}

/// Exact pre-wrap Q16.16 wide product with mathematical floor division toward `-inf`:
/// `floor((a * b) / 65536)`.
pub open spec fn spec_q16_mul_wide_exact(a: i64, b: i64) -> int {
    ((a as int) * (b as int)) / 65536int
}

/// Exact IR v1 `Q16MulWide` semantics (`DECISIONS.md` #14):
/// exact signed 128-bit product, floor division by `65536` (toward `-inf`), wrapped to `i64`.
pub open spec fn spec_q16_mul_wide(a: i64, b: i64) -> i64 {
    spec_wrap_i64(spec_q16_mul_wide_exact(a, b))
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

/// Pure arithmetic bridge: taking bits `[16..80)` of `p as u128` equals `spec_wrap_i64(floor(p / 65536))`
/// for EVERY `p: i128` (positive, zero, or negative), because `2^128 / 2^16 = 2^112` is a multiple of `2^64`.
proof fn lemma_i128_u128_shr16_eq_wrap_floor(p: i128)
    ensures
        (((p as u128) >> 16u128) as u64) as i64 == spec_wrap_i64((p as int) / 65536int),
{
    let u: u128 = #[verifier::truncate] (p as u128);
    let s: u128 = u >> 16u128;
    let lo: u64 = #[verifier::truncate] (s as u64);
    let out: i64 = #[verifier::truncate] (lo as i64);

    let m64: int = 0x1_0000_0000_0000_0000int;
    let half64: int = 0x8000_0000_0000_0000int;
    let m112: int = 0x1_0000_0000_0000_0000_0000_0000_0000int;
    let m128: int = 0x1_0000_0000_0000_0000_0000_0000_0000_0000int;

    if p < 0i128 {
        assert(u == (((p - i128::MIN) as u128) + 0x8000_0000_0000_0000_0000_0000_0000_0000u128))
            by (bit_vector)
            requires p < 0i128, u == (p as u128);
        assert((p - i128::MIN) as int == (p as int) + 0x8000_0000_0000_0000_0000_0000_0000_0000int);
        assert(u as int == p as int + m128);
    } else {
        assert(u as int == p as int);
    }
    assert((u >> 16u128) == (u / 65536u128)) by (bit_vector);
    assert(s as int == (u as int) / 65536int);

    assert((lo as u128) == (s % 0x1_0000_0000_0000_0000u128)) by (bit_vector)
        requires lo == (s as u64);
    assert((lo as int) == (s as int) % m64);

    if lo >= 0x8000_0000_0000_0000u64 {
        assert(out == (i64::MIN + ((lo - 0x8000_0000_0000_0000u64) as i64))) by (bit_vector)
            requires lo >= 0x8000_0000_0000_0000u64, out == (lo as i64);
        assert((out as int) == (lo as int) - m64);
    } else {
        assert((out as int) == (lo as int));
    }

    let q: int = (p as int) / 65536int;
    let r: int = (p as int) % 65536int;
    assert((p as int) == q * 65536int + r && 0 <= r < 65536int);
    if p >= 0i128 {
        assert(s as int == q);
    } else {
        assert(m128 == m112 * 65536int);
        assert(u as int == (q + m112) * 65536int + r);
        assert((u as int) / 65536int == q + m112) by (nonlinear_arith)
            requires u as int == (q + m112) * 65536int + r, 0 <= r < 65536int;
        assert(m112 == 0x1_0000_0000_0000int * m64);
        assert((q + m112) % m64 == q % m64) by (nonlinear_arith)
            requires m112 == 0x1_0000_0000_0000int * m64, m64 == 0x1_0000_0000_0000_0000int;
    }
    assert((lo as int) == q % m64);
    assert(out == spec_wrap_i64(q));
}

/// Total branch-free Q16.16 wide multiply (exact 128-bit product, floor division by `65536`,
/// wrapped to `i64`; Gate 8 total, zero `requires`).
pub fn total_q16_mul_wide(a: i64, b: i64) -> (out: i64)
    ensures
        out == spec_q16_mul_wide(a, b),
{
    proof {
        assert(i128::MIN as int <= (a as int) * (b as int) <= i128::MAX as int) by (nonlinear_arith)
            requires
                i64::MIN <= a <= i64::MAX,
                i64::MIN <= b <= i64::MAX;
    }
    let prod: i128 = (a as i128) * (b as i128);
    let u: u128 = prod as u128;
    let shifted: u128 = u >> 16u128;
    let out: i64 = (shifted as u64) as i64;
    proof {
        lemma_i128_u128_shr16_eq_wrap_floor(prod);
    }
    out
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
    Q16MulWide,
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
        BinOpV1::Q16MulWide => spec_q16_mul_wide(a, b),
    }
}

pub open spec fn spec_select_i64(c: i64, t: i64, f: i64) -> i64 {
    if c != 0i64 { t } else { f }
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
        BinOpV1::Q16MulWide => total_q16_mul_wide(a, b),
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

// --- Q16.16 Wide Multiply Algebraic Laws & Explicit Non-Assoc / Negation Counterexamples ---

/// Exact floor-rounding characterization of `spec_q16_mul_wide_exact`:
/// `65536 * q <= a * b < 65536 * (q + 1)` for all `a, b: i64`.
pub proof fn lemma_q16_mul_wide_floor_bounds(a: i64, b: i64)
    ensures ({
        let q = spec_q16_mul_wide_exact(a, b);
        &&& 65536int * q <= (a as int) * (b as int)
        &&& (a as int) * (b as int) < 65536int * (q + 1)
    }),
{
    let p: int = (a as int) * (b as int);
    let q: int = p / 65536int;
    let r: int = p % 65536int;
    assert(p == q * 65536int + r && 0 <= r < 65536int);
}

/// Whenever the exact floored quotient fits in signed `i64`, `spec_q16_mul_wide` is wrap-free.
pub proof fn lemma_q16_mul_wide_nowrap(a: i64, b: i64)
    requires
        i64::MIN as int <= spec_q16_mul_wide_exact(a, b) <= i64::MAX as int,
    ensures
        spec_q16_mul_wide(a, b) as int == spec_q16_mul_wide_exact(a, b),
{
    let q = spec_q16_mul_wide_exact(a, b);
    let m: int = 0x1_0000_0000_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;
    if q >= 0 {
        assert(q % m == q);
        assert(q < half);
    } else {
        assert(q % m == q + m);
        assert(q + m >= half);
    }
}

/// Commutativity of `Q16MulWide`.
pub proof fn lemma_q16_mul_wide_comm(a: i64, b: i64)
    ensures
        spec_q16_mul_wide(a, b) == spec_q16_mul_wide(b, a),
{
    assert((a as int) * (b as int) == (b as int) * (a as int)) by (nonlinear_arith);
}

/// Multiplicative right identity `65536` (`1.0` in Q16.16).
pub proof fn lemma_q16_mul_wide_id_right(a: i64)
    ensures
        spec_q16_mul_wide(a, 65536i64) == a,
{
    assert(((a as int) * 65536int) / 65536int == a as int);
    lemma_q16_mul_wide_nowrap(a, 65536i64);
}

/// Multiplicative left identity `65536` (`1.0` in Q16.16).
pub proof fn lemma_q16_mul_wide_id_left(a: i64)
    ensures
        spec_q16_mul_wide(65536i64, a) == a,
{
    lemma_q16_mul_wide_comm(65536i64, a);
    lemma_q16_mul_wide_id_right(a);
}

/// Right zero absorption of `Q16MulWide`.
pub proof fn lemma_q16_mul_wide_zero_right(a: i64)
    ensures
        spec_q16_mul_wide(a, 0i64) == 0i64,
{
    assert(((a as int) * 0int) == 0int);
    assert(0int / 65536int == 0int);
}

/// Left zero absorption of `Q16MulWide`.
pub proof fn lemma_q16_mul_wide_zero_left(a: i64)
    ensures
        spec_q16_mul_wide(0i64, a) == 0i64,
{
    lemma_q16_mul_wide_comm(0i64, a);
    lemma_q16_mul_wide_zero_right(a);
}

/// Formal non-associativity witness (`Q16MulWide` is permanently excluded from `RedOp`):
/// `(256 * 128) * 131072 == 0 != 1 == 256 * (128 * 131072)`.
pub proof fn lemma_q16_mul_wide_not_assoc()
    ensures
        spec_q16_mul_wide(spec_q16_mul_wide(256i64, 128i64), 131072i64) == 0i64,
        spec_q16_mul_wide(256i64, spec_q16_mul_wide(128i64, 131072i64)) == 1i64,
        spec_q16_mul_wide(spec_q16_mul_wide(256i64, 128i64), 131072i64)
            != spec_q16_mul_wide(256i64, spec_q16_mul_wide(128i64, 131072i64)),
{
    assert(spec_q16_mul_wide_exact(256i64, 128i64) == 0int);
    assert(spec_q16_mul_wide(256i64, 128i64) == 0i64);
    assert(spec_q16_mul_wide_exact(0i64, 131072i64) == 0int);
    assert(spec_q16_mul_wide(0i64, 131072i64) == 0i64);
    assert(spec_q16_mul_wide_exact(128i64, 131072i64) == 256int);
    assert(spec_q16_mul_wide(128i64, 131072i64) == 256i64);
    assert(spec_q16_mul_wide_exact(256i64, 256i64) == 1int);
    assert(spec_q16_mul_wide(256i64, 256i64) == 1i64);
}

/// Formal negation non-distribution witness under floor-toward-`-inf` rounding:
/// `q16_mul_wide(-1, 32768) == -1 != 0 == -q16_mul_wide(1, 32768)`.
pub proof fn lemma_q16_mul_wide_neg_counterexample()
    ensures
        spec_q16_mul_wide(-1i64, 32768i64) == -1i64,
        (0i64).wrapping_sub(spec_q16_mul_wide(1i64, 32768i64)) == 0i64,
        spec_q16_mul_wide(-1i64, 32768i64) != (0i64).wrapping_sub(spec_q16_mul_wide(1i64, 32768i64)),
{
    assert(spec_q16_mul_wide_exact(-1i64, 32768i64) == -1int);
    lemma_q16_mul_wide_nowrap(-1i64, 32768i64);
    assert(spec_q16_mul_wide_exact(1i64, 32768i64) == 0int);
    lemma_q16_mul_wide_nowrap(1i64, 32768i64);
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

// --- RankingCost Model (Separate from AdmissionBound `spec_op_single_work`) & Monotonic Scalar Peephole ---

pub open spec fn spec_bin_cost(op: BinOpV1) -> nat {
    match op {
        BinOpV1::DivS
        | BinOpV1::RemS
        | BinOpV1::DivU
        | BinOpV1::RemU
        | BinOpV1::Q16MulWide => 3nat,
        BinOpV1::Add
        | BinOpV1::Sub
        | BinOpV1::Mul
        | BinOpV1::And
        | BinOpV1::Or
        | BinOpV1::Xor
        | BinOpV1::Shl
        | BinOpV1::ShrU
        | BinOpV1::ShrS
        | BinOpV1::Eq
        | BinOpV1::Ne
        | BinOpV1::LtS
        | BinOpV1::LeS
        | BinOpV1::LtU
        | BinOpV1::MinS
        | BinOpV1::MaxS => 2nat,
    }
}

pub open spec fn spec_un_cost(op: UnOpV1) -> nat {
    match op {
        UnOpV1::Copy => 1nat,
        UnOpV1::Popcnt | UnOpV1::BitRev32 => 3nat,
        UnOpV1::Neg | UnOpV1::BitNot | UnOpV1::LogNot | UnOpV1::Abs => 2nat,
    }
}

/// Peephole `RankingCost` heuristic (used only to rank equivalent scalar ops in `simplify_scalar_op`;
/// intentionally distinct from `AdmissionBound` `spec_op_single_work` and `model_parallel_span`).
/// Exhaustive over all 21 `OpV1` variants (zero catch-all wildcard).
pub open spec fn spec_op_ranking_cost(op: OpV1) -> nat {
    match op {
        OpV1::SetConst { .. } => 1nat,
        OpV1::SetUn { op: uop, .. } => spec_un_cost(uop),
        OpV1::SetBin { op: bop, .. } => spec_bin_cost(bop),
        OpV1::SetBinImm { op: bop, .. } => spec_bin_cost(bop),
        OpV1::SetSelect { .. } => 2nat,
        OpV1::SetRegionLen { .. } => 1nat,
        OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1nat,
    }
}

/// Peephole-simplify a single scalar `OpV1` using pre-proved identities,
/// proving semantic equivalence across ALL 21 `OpV1` variants (whole-state `spec_step_op`),
/// valid-index preservation (`spec_op_wf_indices`), read/write footprint preservation
/// (both regions and registers), exact admission-step preservation (`spec_op_single_work`),
/// and monotonic `RankingCost` non-increase (`spec_op_ranking_cost(out) <= spec_op_ranking_cost(op)`).
pub fn simplify_scalar_op(op: OpV1) -> (out: OpV1)
    ensures
        spec_op_ranking_cost(out) <= spec_op_ranking_cost(op),
        spec_op_reads_mask(out) == spec_op_reads_mask(op),
        spec_op_writes_mask(out) == spec_op_writes_mask(op),
        spec_op_reg_writes_mask(out) == spec_op_reg_writes_mask(op),
        (spec_op_reg_reads_mask(out) & (!spec_op_reg_reads_mask(op))) == 0u32,
        forall|regions: Seq<RegionDesc>|
            #[trigger] spec_op_single_work(out, regions) == spec_op_single_work(op, regions),
        spec_op_wf_indices(op) ==> spec_op_wf_indices(out),
        !matches!(
            op,
            OpV1::SetConst { .. }
                | OpV1::SetUn { .. }
                | OpV1::SetBin { .. }
                | OpV1::SetBinImm { .. }
                | OpV1::SetSelect { .. }
        ) ==> out == op,
        forall|regs: Seq<i64>| regs.len() == MAX_REGS ==>
            spec_eval_scalar_op(out, regs) == spec_eval_scalar_op(op, regs),
        forall|regions: Seq<RegionDesc>, st: V1State|
            st.regs.len() == MAX_REGS ==>
                #[trigger] spec_step_op(out, regions, st) == spec_step_op(op, regions, st),
{
    let out = match op {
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
                BinOpV1::Q16MulWide if imm == 65536i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_q16_mul_wide_id_right(regs[a as int]);
                            } else {
                                lemma_q16_mul_wide_id_right(0i64);
                            }
                        };
                    }
                    OpV1::SetUn { dst, op: UnOpV1::Copy, src: a }
                }
                BinOpV1::Q16MulWide if imm == 0i64 => {
                    proof {
                        assert forall|regs: Seq<i64>| regs.len() == MAX_REGS implies
                            spec_eval_scalar_op(OpV1::SetConst { dst, val: 0i64 }, regs)
                                == spec_eval_scalar_op(op, regs)
                        by {
                            if (a as int) < MAX_REGS {
                                lemma_q16_mul_wide_zero_right(regs[a as int]);
                            } else {
                                lemma_q16_mul_wide_zero_right(0i64);
                            }
                        };
                    }
                    OpV1::SetConst { dst, val: 0i64 }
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
    };
    proof {
        let r_out = spec_op_reg_reads_mask(out);
        let r_op = spec_op_reg_reads_mask(op);
        if out == op {
            assert((r_op & (!r_op)) == 0u32) by (bit_vector);
        } else {
            match op {
                OpV1::SetBinImm { a, .. } => {
                    let ba = spec_reg_bit(a);
                    assert((0u32 & (!ba)) == 0u32 && (ba & (!ba)) == 0u32) by (bit_vector);
                }
                OpV1::SetBin { a, b, .. } => {
                    let ba = spec_reg_bit(a);
                    let bb = spec_reg_bit(b);
                    assert((0u32 & (!(ba | bb))) == 0u32 && (ba & (!(ba | bb))) == 0u32) by (bit_vector);
                }
                OpV1::SetSelect { cond, t, f, .. } => {
                    let bc = spec_reg_bit(cond);
                    let bt = spec_reg_bit(t);
                    let bf = spec_reg_bit(f);
                    assert((bt & (!((bc | bt) | bf))) == 0u32) by (bit_vector);
                }
                _ => {}
            }
        }
        assert forall|regions: Seq<RegionDesc>, st: V1State|
            st.regs.len() == MAX_REGS implies
                #[trigger] spec_step_op(out, regions, st) == spec_step_op(op, regions, st)
        by {
            lemma_simplify_scalar_op_step_equiv(op, out, regions, st);
        };
    }
    out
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
    MapSelect { dst: u8, cond: u8, t: u8, f: u8 },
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
        | OpV1::Fill { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u16,
        OpV1::Load { region, .. } => spec_region_bit(region),
        OpV1::Store { region, .. } => spec_region_bit(region),
        OpV1::Swap { region, .. } => spec_region_bit(region),
        OpV1::MapUn { src, .. } => spec_region_bit(src),
        OpV1::MapBin { a, b, .. } => spec_region_bit(a) | spec_region_bit(b),
        OpV1::MapSelect { cond, t, f, .. } => spec_region_bit(cond) | spec_region_bit(t) | spec_region_bit(f),
        OpV1::Reduce { src, .. } => spec_region_bit(src),
        OpV1::Scan { src, .. } => spec_region_bit(src),
        OpV1::Gather { table, idx, .. } => spec_region_bit(table) | spec_region_bit(idx),
        OpV1::Scatter { dst, idx, val } => spec_region_bit(dst) | spec_region_bit(idx) | spec_region_bit(val),
        OpV1::Compact { dst, src, mask, .. } => spec_region_bit(dst) | spec_region_bit(src) | spec_region_bit(mask),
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
        OpV1::MapSelect { dst, .. } => spec_region_bit(dst),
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
        | OpV1::Fill { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u16,
        OpV1::Load { region, .. } => region_bit(region),
        OpV1::Store { region, .. } => region_bit(region),
        OpV1::Swap { region, .. } => region_bit(region),
        OpV1::MapUn { src, .. } => region_bit(src),
        OpV1::MapBin { a, b, .. } => region_bit(a) | region_bit(b),
        OpV1::MapSelect { cond, t, f, .. } => region_bit(cond) | region_bit(t) | region_bit(f),
        OpV1::Reduce { src, .. } => region_bit(src),
        OpV1::Scan { src, .. } => region_bit(src),
        OpV1::Gather { table, idx, .. } => region_bit(table) | region_bit(idx),
        OpV1::Scatter { dst, idx, val } => region_bit(dst) | region_bit(idx) | region_bit(val),
        OpV1::Compact { dst, src, mask, .. } => region_bit(dst) | region_bit(src) | region_bit(mask),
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
        OpV1::MapSelect { dst, .. } => region_bit(dst),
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

pub open spec fn spec_reg_bit(r: u8) -> u32 {
    if (r as int) < MAX_REGS {
        (1u32 << (r as u32))
    } else {
        0u32
    }
}

pub fn reg_bit(r: u8) -> (out: u32)
    ensures
        out == spec_reg_bit(r),
{
    if (r as usize) < MAX_REGS {
        let su: u32 = r as u32;
        let out = 1u32.wrapping_shl(su);
        proof {
            assert(1u32.wrapping_shl(su) == (1u32 << su)) by (bit_vector)
                requires su < 32u32;
        }
        out
    } else {
        0u32
    }
}

/// Exhaustive scalar-register read footprint for every `OpV1` variant (32-bit mask).
pub open spec fn spec_op_reg_reads_mask(op: OpV1) -> u32 {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. } => 0u32,
        OpV1::SetUn { src, .. } => spec_reg_bit(src),
        OpV1::SetBin { a, b, .. } => spec_reg_bit(a) | spec_reg_bit(b),
        OpV1::SetBinImm { a, .. } => spec_reg_bit(a),
        OpV1::SetSelect { cond, t, f, .. } => spec_reg_bit(cond) | spec_reg_bit(t) | spec_reg_bit(f),
        OpV1::Load { idx_reg, .. } => spec_reg_bit(idx_reg),
        OpV1::Store { idx_reg, val_reg, .. } => spec_reg_bit(idx_reg) | spec_reg_bit(val_reg),
        OpV1::Swap { idx_a_reg, idx_b_reg, .. } => spec_reg_bit(idx_a_reg) | spec_reg_bit(idx_b_reg),
        OpV1::Fill { val_reg, .. } => spec_reg_bit(val_reg),
        OpV1::If { cond_reg, .. } => spec_reg_bit(cond_reg),
        OpV1::Repeat { cond_reg, .. } => spec_reg_bit(cond_reg),
    }
}

/// Exhaustive scalar-register write footprint for every `OpV1` variant (32-bit mask).
pub open spec fn spec_op_reg_writes_mask(op: OpV1) -> u32 {
    match op {
        OpV1::SetConst { dst, .. }
        | OpV1::SetUn { dst, .. }
        | OpV1::SetBin { dst, .. }
        | OpV1::SetBinImm { dst, .. }
        | OpV1::SetSelect { dst, .. }
        | OpV1::SetRegionLen { dst, .. }
        | OpV1::Load { dst, .. } => spec_reg_bit(dst),
        OpV1::Reduce { dst_reg, .. } => spec_reg_bit(dst_reg),
        OpV1::Compact { dst_len_reg, .. } => spec_reg_bit(dst_len_reg),
        OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::SortBy { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u32,
    }
}

pub fn op_reg_reads_mask(op: OpV1) -> (out: u32)
    ensures out == spec_op_reg_reads_mask(op),
{
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. } => 0u32,
        OpV1::SetUn { src, .. } => reg_bit(src),
        OpV1::SetBin { a, b, .. } => reg_bit(a) | reg_bit(b),
        OpV1::SetBinImm { a, .. } => reg_bit(a),
        OpV1::SetSelect { cond, t, f, .. } => reg_bit(cond) | reg_bit(t) | reg_bit(f),
        OpV1::Load { idx_reg, .. } => reg_bit(idx_reg),
        OpV1::Store { idx_reg, val_reg, .. } => reg_bit(idx_reg) | reg_bit(val_reg),
        OpV1::Swap { idx_a_reg, idx_b_reg, .. } => reg_bit(idx_a_reg) | reg_bit(idx_b_reg),
        OpV1::Fill { val_reg, .. } => reg_bit(val_reg),
        OpV1::If { cond_reg, .. } => reg_bit(cond_reg),
        OpV1::Repeat { cond_reg, .. } => reg_bit(cond_reg),
    }
}

pub fn op_reg_writes_mask(op: OpV1) -> (out: u32)
    ensures out == spec_op_reg_writes_mask(op),
{
    match op {
        OpV1::SetConst { dst, .. }
        | OpV1::SetUn { dst, .. }
        | OpV1::SetBin { dst, .. }
        | OpV1::SetBinImm { dst, .. }
        | OpV1::SetSelect { dst, .. }
        | OpV1::SetRegionLen { dst, .. }
        | OpV1::Load { dst, .. } => reg_bit(dst),
        OpV1::Reduce { dst_reg, .. } => reg_bit(dst_reg),
        OpV1::Compact { dst_len_reg, .. } => reg_bit(dst_len_reg),
        OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::SortBy { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0u32,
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

proof fn lemma_region_bit_self(r: u8)
    requires
        (r as int) < MAX_REGIONS,
    ensures
        (spec_region_bit(r) & spec_region_bit(r)) != 0u16,
{
    assert(((1u16 << (r as u16)) & (1u16 << (r as u16))) != 0u16) by (bit_vector)
        requires r < 16u8;
}

proof fn lemma_region_bit_in_or2(a: u8, b: u8)
    requires
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
    ensures
        ((spec_region_bit(a) | spec_region_bit(b)) & spec_region_bit(a)) != 0u16,
        ((spec_region_bit(a) | spec_region_bit(b)) & spec_region_bit(b)) != 0u16,
{
    assert((((1u16 << (a as u16)) | (1u16 << (b as u16))) & (1u16 << (a as u16))) != 0u16
        && (((1u16 << (a as u16)) | (1u16 << (b as u16))) & (1u16 << (b as u16))) != 0u16) by (bit_vector)
        requires a < 16u8, b < 16u8;
}

proof fn lemma_region_bit_in_or3(a: u8, b: u8, c: u8)
    requires
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        (c as int) < MAX_REGIONS,
    ensures
        (((spec_region_bit(a) | spec_region_bit(b)) | spec_region_bit(c)) & spec_region_bit(a)) != 0u16,
        (((spec_region_bit(a) | spec_region_bit(b)) | spec_region_bit(c)) & spec_region_bit(b)) != 0u16,
        (((spec_region_bit(a) | spec_region_bit(b)) | spec_region_bit(c)) & spec_region_bit(c)) != 0u16,
{
    assert(((((1u16 << (a as u16)) | (1u16 << (b as u16))) | (1u16 << (c as u16))) & (1u16 << (a as u16))) != 0u16
        && ((((1u16 << (a as u16)) | (1u16 << (b as u16))) | (1u16 << (c as u16))) & (1u16 << (b as u16))) != 0u16
        && ((((1u16 << (a as u16)) | (1u16 << (b as u16))) | (1u16 << (c as u16))) & (1u16 << (c as u16))) != 0u16)
        by (bit_vector)
        requires a < 16u8, b < 16u8, c < 16u8;
}

proof fn lemma_region_bit_not_in_or2(a: u8, b: u8, r: u8)
    requires
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        (r as int) < MAX_REGIONS,
        r != a,
        r != b,
    ensures
        ((spec_region_bit(a) | spec_region_bit(b)) & spec_region_bit(r)) == 0u16,
{
    assert((((1u16 << (a as u16)) | (1u16 << (b as u16))) & (1u16 << (r as u16))) == 0u16) by (bit_vector)
        requires a < 16u8, b < 16u8, r < 16u8, r != a, r != b;
}

proof fn lemma_region_bit_not_in_or3(a: u8, b: u8, c: u8, r: u8)
    requires
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        (c as int) < MAX_REGIONS,
        (r as int) < MAX_REGIONS,
        r != a,
        r != b,
        r != c,
    ensures
        (((spec_region_bit(a) | spec_region_bit(b)) | spec_region_bit(c)) & spec_region_bit(r)) == 0u16,
{
    assert(((((1u16 << (a as u16)) | (1u16 << (b as u16))) | (1u16 << (c as u16))) & (1u16 << (r as u16))) == 0u16)
        by (bit_vector)
        requires a < 16u8, b < 16u8, c < 16u8, r < 16u8, r != a, r != b, r != c;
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

proof fn lemma_reg_bit_disjoint(r1: u8, r2: u8)
    requires
        (r1 as int) < MAX_REGS,
        (r2 as int) < MAX_REGS,
        r1 != r2,
    ensures
        (spec_reg_bit(r1) & spec_reg_bit(r2)) == 0u32,
{
    assert(((1u32 << (r1 as u32)) & (1u32 << (r2 as u32))) == 0u32) by (bit_vector)
        requires r1 < 32u8, r2 < 32u8, r1 != r2;
}

proof fn lemma_reg_bit_self(r: u8)
    requires
        (r as int) < MAX_REGS,
    ensures
        (spec_reg_bit(r) & spec_reg_bit(r)) != 0u32,
{
    assert(((1u32 << (r as u32)) & (1u32 << (r as u32))) != 0u32) by (bit_vector)
        requires r < 32u8;
}

proof fn lemma_reg_bit_in_or2(a: u8, b: u8)
    requires
        (a as int) < MAX_REGS,
        (b as int) < MAX_REGS,
    ensures
        ((spec_reg_bit(a) | spec_reg_bit(b)) & spec_reg_bit(a)) != 0u32,
        ((spec_reg_bit(a) | spec_reg_bit(b)) & spec_reg_bit(b)) != 0u32,
{
    assert((((1u32 << (a as u32)) | (1u32 << (b as u32))) & (1u32 << (a as u32))) != 0u32
        && (((1u32 << (a as u32)) | (1u32 << (b as u32))) & (1u32 << (b as u32))) != 0u32) by (bit_vector)
        requires a < 32u8, b < 32u8;
}

proof fn lemma_reg_bit_in_or3(a: u8, b: u8, c: u8)
    requires
        (a as int) < MAX_REGS,
        (b as int) < MAX_REGS,
        (c as int) < MAX_REGS,
    ensures
        (((spec_reg_bit(a) | spec_reg_bit(b)) | spec_reg_bit(c)) & spec_reg_bit(a)) != 0u32,
        (((spec_reg_bit(a) | spec_reg_bit(b)) | spec_reg_bit(c)) & spec_reg_bit(b)) != 0u32,
        (((spec_reg_bit(a) | spec_reg_bit(b)) | spec_reg_bit(c)) & spec_reg_bit(c)) != 0u32,
{
    assert(((((1u32 << (a as u32)) | (1u32 << (b as u32))) | (1u32 << (c as u32))) & (1u32 << (a as u32))) != 0u32
        && ((((1u32 << (a as u32)) | (1u32 << (b as u32))) | (1u32 << (c as u32))) & (1u32 << (b as u32))) != 0u32
        && ((((1u32 << (a as u32)) | (1u32 << (b as u32))) | (1u32 << (c as u32))) & (1u32 << (c as u32))) != 0u32)
        by (bit_vector)
        requires a < 32u8, b < 32u8, c < 32u8;
}

proof fn lemma_reg_mask_sub_zero(m_small: u32, m_big: u32, bit: u32)
    requires
        (m_small & (!m_big)) == 0u32,
        (m_big & bit) == 0u32,
    ensures
        (m_small & bit) == 0u32,
{
    assert((m_small & bit) == 0u32) by (bit_vector)
        requires (m_small & (!m_big)) == 0u32, (m_big & bit) == 0u32;
}

proof fn lemma_reg_mask_or_contains_left(a: u32, b: u32)
    ensures
        (a & (!(a | b))) == 0u32,
        (b & (!(a | b))) == 0u32,
{
    assert((a & (!(a | b))) == 0u32 && (b & (!(a | b))) == 0u32) by (bit_vector);
}

/// Register frame predicate: every register outside `writes_mask` is bit-for-bit preserved.
pub open spec fn spec_regs_frame(
    old_regs: Seq<i64>,
    new_regs: Seq<i64>,
    writes_mask: u32,
) -> bool {
    &&& new_regs.len() == old_regs.len()
    &&& forall|r: int| 0 <= r < MAX_REGS
        && (writes_mask & spec_reg_bit(r as u8)) == 0u32
        && r < old_regs.len()
        ==> new_regs[r] == old_regs[r]
}

proof fn lemma_regs_frame_trans(
    r0: Seq<i64>,
    r1: Seq<i64>,
    r2: Seq<i64>,
    mask1: u32,
    mask2: u32,
    mask_all: u32,
)
    requires
        spec_regs_frame(r0, r1, mask1),
        spec_regs_frame(r1, r2, mask2),
        (mask1 & (!mask_all)) == 0u32,
        (mask2 & (!mask_all)) == 0u32,
    ensures
        spec_regs_frame(r0, r2, mask_all),
{
    assert forall|r: int|
        0 <= r < MAX_REGS
        && (mask_all & spec_reg_bit(r as u8)) == 0u32
        && r < r0.len()
        implies r2[r] == r0[r]
    by {
        let bit = spec_reg_bit(r as u8);
        lemma_reg_mask_sub_zero(mask1, mask_all, bit);
        lemma_reg_mask_sub_zero(mask2, mask_all, bit);
        assert(r1[r] == r0[r]);
        assert(r2[r] == r1[r]);
    };
}

proof fn lemma_regs_frame_single_update(regs: Seq<i64>, dst: u8, val: i64)
    requires
        regs.len() == MAX_REGS,
        (dst as int) < MAX_REGS,
    ensures
        spec_regs_frame(regs, regs.update(dst as int, val), spec_reg_bit(dst)),
{
    let nr = regs.update(dst as int, val);
    assert forall|r: int|
        0 <= r < MAX_REGS
        && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) == 0u32
        && r < regs.len()
        implies nr[r] == regs[r]
    by {
        if r == dst as int {
            lemma_reg_bit_self(dst);
        }
    };
}

/// Register agreement predicate on every register whose bit is set in `mask`.
pub open spec fn spec_regs_agree_on_mask(
    r1: Seq<i64>,
    r2: Seq<i64>,
    mask: u32,
) -> bool {
    &&& r1.len() == MAX_REGS
    &&& r2.len() == MAX_REGS
    &&& forall|r: int| 0 <= r < MAX_REGS
        && (mask & spec_reg_bit(r as u8)) != 0u32
        ==> r1[r] == r2[r]
}

proof fn lemma_regs_agree_weaken(
    r1: Seq<i64>,
    r2: Seq<i64>,
    m_small: u32,
    m_big: u32,
)
    requires
        spec_regs_agree_on_mask(r1, r2, m_big),
        (m_small & (!m_big)) == 0u32,
    ensures
        spec_regs_agree_on_mask(r1, r2, m_small),
{
    assert forall|r: int|
        0 <= r < MAX_REGS
        && (m_small & spec_reg_bit(r as u8)) != 0u32
        implies r1[r] == r2[r]
    by {
        let bit = spec_reg_bit(r as u8);
        assert((m_big & bit) != 0u32) by (bit_vector)
            requires (m_small & (!m_big)) == 0u32, (m_small & bit) != 0u32;
    };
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

/// True iff arena cell `idx` belongs to some declared region whose bit is set in `mask`.
pub open spec fn spec_idx_in_masked_region(regions: Seq<RegionDesc>, mask: u16, idx: int) -> bool {
    exists|r: int|
        0 <= r < MAX_REGIONS
        && (mask & spec_region_bit(r as u8)) != 0u16
        && regions[r].offset as int <= idx
        && idx < regions[r].offset as int + regions[r].len as int
}

/// Whole-arena frame predicate: EVERY arena cell outside all regions in `mask`
/// (including both unmasked declared regions AND unmapped arena cells outside every region)
/// is bit-for-bit untouched.
pub open spec fn spec_arena_frame(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    mask: u16,
) -> bool {
    &&& new_mem.len() == old_mem.len()
    &&& forall|idx: int| 0 <= idx < old_mem.len()
        && !spec_idx_in_masked_region(regions, mask, idx)
        ==> new_mem[idx] == old_mem[idx]
}

pub proof fn lemma_arena_frame_implies_unmasked_preserved(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    mask: u16,
)
    requires
        spec_regions_wf(regions, old_mem.len() as int),
        spec_arena_frame(regions, old_mem, new_mem, mask),
    ensures
        spec_unmasked_preserved(regions, old_mem, new_mem, mask),
{
    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (mask & spec_region_bit(r as u8)) == 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, new_mem, r, k)
            == spec_region_elem(regions, old_mem, r, k)
    by {
        let idx = regions[r].offset as int + k;
        assert(!spec_idx_in_masked_region(regions, mask, idx)) by {
            if spec_idx_in_masked_region(regions, mask, idx) {
                let r2 = choose|r2: int|
                    0 <= r2 < MAX_REGIONS
                    && (mask & spec_region_bit(r2 as u8)) != 0u16
                    && regions[r2].offset as int <= idx
                    && idx < regions[r2].offset as int + regions[r2].len as int;
                assert(r2 != r);
                assert(spec_regions_disjoint_pair(regions[r], regions[r2]));
                assert(false);
            }
        };
    };
}

proof fn lemma_arena_frame_trans(
    regions: Seq<RegionDesc>,
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    mask1: u16,
    mask2: u16,
    mask_all: u16,
)
    requires
        spec_arena_frame(regions, m0, m1, mask1),
        spec_arena_frame(regions, m1, m2, mask2),
        (mask1 & (!mask_all)) == 0u16,
        (mask2 & (!mask_all)) == 0u16,
    ensures
        spec_arena_frame(regions, m0, m2, mask_all),
{
    assert forall|idx: int| 0 <= idx < m0.len() && !spec_idx_in_masked_region(regions, mask_all, idx)
        implies m2[idx] == m0[idx]
    by {
        assert(!spec_idx_in_masked_region(regions, mask1, idx)) by {
            if spec_idx_in_masked_region(regions, mask1, idx) {
                let r = choose|r: int|
                    0 <= r < MAX_REGIONS
                    && (mask1 & spec_region_bit(r as u8)) != 0u16
                    && regions[r].offset as int <= idx
                    && idx < regions[r].offset as int + regions[r].len as int;
                let bit = spec_region_bit(r as u8);
                assert((mask_all & bit) != 0u16) by (bit_vector)
                    requires (mask1 & (!mask_all)) == 0u16, (mask1 & bit) != 0u16;
                assert(spec_idx_in_masked_region(regions, mask_all, idx));
            }
        };
        assert(!spec_idx_in_masked_region(regions, mask2, idx)) by {
            if spec_idx_in_masked_region(regions, mask2, idx) {
                let r = choose|r: int|
                    0 <= r < MAX_REGIONS
                    && (mask2 & spec_region_bit(r as u8)) != 0u16
                    && regions[r].offset as int <= idx
                    && idx < regions[r].offset as int + regions[r].len as int;
                let bit = spec_region_bit(r as u8);
                assert((mask_all & bit) != 0u16) by (bit_vector)
                    requires (mask2 & (!mask_all)) == 0u16, (mask2 & bit) != 0u16;
                assert(spec_idx_in_masked_region(regions, mask_all, idx));
            }
        };
        assert(m1[idx] == m0[idx]);
        assert(m2[idx] == m1[idx]);
    };
}

proof fn lemma_write_only_in_region_arena_frame(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    wr: u8,
)
    requires
        regions.len() == MAX_REGIONS,
        new_mem.len() == old_mem.len(),
        (wr as int) < MAX_REGIONS,
        forall|idx: int| 0 <= idx < old_mem.len()
            && !(regions[wr as int].offset as int <= idx && idx < regions[wr as int].offset as int + regions[wr as int].len as int)
            ==> new_mem[idx] == old_mem[idx],
    ensures
        spec_arena_frame(regions, old_mem, new_mem, spec_region_bit(wr)),
{
    let mask = spec_region_bit(wr);
    lemma_region_bit_self(wr);
    assert forall|idx: int| 0 <= idx < old_mem.len() && !spec_idx_in_masked_region(regions, mask, idx)
        implies new_mem[idx] == old_mem[idx]
    by {
        if regions[wr as int].offset as int <= idx && idx < regions[wr as int].offset as int + regions[wr as int].len as int {
            let r = wr as int;
            assert(0 <= r < MAX_REGIONS && (mask & spec_region_bit(r as u8)) != 0u16);
            assert(spec_idx_in_masked_region(regions, mask, idx));
        }
    };
}

proof fn lemma_write_only_in_two_regions_arena_frame(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    w1: u8,
    w2: u8,
)
    requires
        regions.len() == MAX_REGIONS,
        new_mem.len() == old_mem.len(),
        (w1 as int) < MAX_REGIONS,
        (w2 as int) < MAX_REGIONS,
        forall|idx: int| 0 <= idx < old_mem.len()
            && !(regions[w1 as int].offset as int <= idx && idx < regions[w1 as int].offset as int + regions[w1 as int].len as int)
            && !(regions[w2 as int].offset as int <= idx && idx < regions[w2 as int].offset as int + regions[w2 as int].len as int)
            ==> new_mem[idx] == old_mem[idx],
    ensures
        spec_arena_frame(regions, old_mem, new_mem, spec_region_bit(w1) | spec_region_bit(w2)),
{
    let mask = spec_region_bit(w1) | spec_region_bit(w2);
    lemma_region_bit_in_or2(w1, w2);
    assert forall|idx: int| 0 <= idx < old_mem.len() && !spec_idx_in_masked_region(regions, mask, idx)
        implies new_mem[idx] == old_mem[idx]
    by {
        if regions[w1 as int].offset as int <= idx && idx < regions[w1 as int].offset as int + regions[w1 as int].len as int {
            let r = w1 as int;
            assert(0 <= r < MAX_REGIONS && (mask & spec_region_bit(r as u8)) != 0u16);
            assert(spec_idx_in_masked_region(regions, mask, idx));
        }
        if regions[w2 as int].offset as int <= idx && idx < regions[w2 as int].offset as int + regions[w2 as int].len as int {
            let r = w2 as int;
            assert(0 <= r < MAX_REGIONS && (mask & spec_region_bit(r as u8)) != 0u16);
            assert(spec_idx_in_masked_region(regions, mask, idx));
        }
    };
}

proof fn lemma_write_only_in_three_regions_arena_frame(
    regions: Seq<RegionDesc>,
    old_mem: Seq<i64>,
    new_mem: Seq<i64>,
    w1: u8,
    w2: u8,
    w3: u8,
)
    requires
        regions.len() == MAX_REGIONS,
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
        spec_arena_frame(regions, old_mem, new_mem, spec_region_bit(w1) | spec_region_bit(w2) | spec_region_bit(w3)),
{
    let mask = spec_region_bit(w1) | spec_region_bit(w2) | spec_region_bit(w3);
    lemma_region_bit_in_or3(w1, w2, w3);
    assert forall|idx: int| 0 <= idx < old_mem.len() && !spec_idx_in_masked_region(regions, mask, idx)
        implies new_mem[idx] == old_mem[idx]
    by {
        if regions[w1 as int].offset as int <= idx && idx < regions[w1 as int].offset as int + regions[w1 as int].len as int {
            let r = w1 as int;
            assert(0 <= r < MAX_REGIONS && (mask & spec_region_bit(r as u8)) != 0u16);
            assert(spec_idx_in_masked_region(regions, mask, idx));
        }
        if regions[w2 as int].offset as int <= idx && idx < regions[w2 as int].offset as int + regions[w2 as int].len as int {
            let r = w2 as int;
            assert(0 <= r < MAX_REGIONS && (mask & spec_region_bit(r as u8)) != 0u16);
            assert(spec_idx_in_masked_region(regions, mask, idx));
        }
        if regions[w3 as int].offset as int <= idx && idx < regions[w3 as int].offset as int + regions[w3 as int].len as int {
            let r = w3 as int;
            assert(0 <= r < MAX_REGIONS && (mask & spec_region_bit(r as u8)) != 0u16);
            assert(spec_idx_in_masked_region(regions, mask, idx));
        }
    };
}

// ============================================================================
// Section 4: CerCo + Parallel `(Work W, Span D)` Certificate & Validator
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RejectV1 {
    TooManyOps,
    BadRegions,
    BadOp,
    BadRegionShape,
    BoundOverflow,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ProgCert {
    pub reads_mask: u16,
    pub writes_mask: u16,
    pub reg_reads_mask: u32,
    pub reg_writes_mask: u32,
    /// Static `AdmissionBound` in modeled IR v1 sequential step units (`spec_slice_work`).
    /// Proved: `res.steps == spec_run_prog_steps(...) <= work_bound`.
    pub work_bound: u64,
    /// Abstract PRAM/tree parallel depth estimate (`spec_slice_span <= work_bound`).
    /// Distinct from sequential steps, `RankingCost`, and kernel `TickReservation`; never
    /// divide `work_bound / model_parallel_span` as a hardware speedup claim.
    pub model_parallel_span: u64,
}

/// Exhaustive single-op `AdmissionBound` charge in modeled IR v1 sequential step units.
/// Zero wildcard catch-all: adding any new `OpV1` variant forces an explicit charge decision.
pub open spec fn spec_op_single_work(op: OpV1, regions: Seq<RegionDesc>) -> nat {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1nat,
        OpV1::Fill { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::MapUn { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::MapBin { dst, .. } =>
            if (dst as int) < MAX_REGIONS { 1nat + regions[dst as int].len as nat } else { 1nat },
        OpV1::MapSelect { dst, .. } =>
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
                // Algorithm-independent modeled bound; heapsort proves actual sift steps <= this.
                1nat + 3nat * n * (spec_ceil_log2(n) + 1nat)
            } else {
                1nat
            },
    }
}

/// Exhaustive single-op abstract parallel depth estimate (`model_parallel_span <= spec_op_single_work`).
pub open spec fn spec_op_single_span(op: OpV1, regions: Seq<RegionDesc>) -> nat {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1nat,
        // Embarrassingly parallel: O(1) model span
        OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Gather { .. } => 1nat,
        // Tree-parallel: O(log n) model span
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
        OpV1::MapSelect { dst, cond, t, f } =>
            (dst as int) < MAX_REGIONS && (cond as int) < MAX_REGIONS
            && (t as int) < MAX_REGIONS && (f as int) < MAX_REGIONS,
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
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => true,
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

pub open spec fn spec_slice_reg_reads(prog: Seq<OpV1>, start: int, end: int) -> u32
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
        0u32
    } else {
        spec_op_reg_reads_mask(prog[start]) | spec_slice_reg_reads(prog, start + 1, end)
    }
}

pub open spec fn spec_slice_reg_writes(prog: Seq<OpV1>, start: int, end: int) -> u32
    decreases end - start,
{
    if start < 0 || start >= end || end > prog.len() {
        0u32
    } else {
        spec_op_reg_writes_mask(prog[start]) | spec_slice_reg_writes(prog, start + 1, end)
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

proof fn lemma_slice_reg_writes_split(prog: Seq<OpV1>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= prog.len(),
    ensures
        spec_slice_reg_writes(prog, a, c) == (spec_slice_reg_writes(prog, a, b) | spec_slice_reg_writes(prog, b, c)),
    decreases b - a,
{
    if a == b {
        let w = spec_slice_reg_writes(prog, b, c);
        assert((0u32 | w) == w) by (bit_vector);
    } else {
        lemma_slice_reg_writes_split(prog, a + 1, b, c);
        let x = spec_op_reg_writes_mask(prog[a]);
        let y = spec_slice_reg_writes(prog, a + 1, b);
        let z = spec_slice_reg_writes(prog, b, c);
        assert((x | (y | z)) == ((x | y) | z)) by (bit_vector);
    }
}

proof fn lemma_slice_reg_reads_split(prog: Seq<OpV1>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= prog.len(),
    ensures
        spec_slice_reg_reads(prog, a, c) == (spec_slice_reg_reads(prog, a, b) | spec_slice_reg_reads(prog, b, c)),
    decreases b - a,
{
    if a == b {
        let r = spec_slice_reg_reads(prog, b, c);
        assert((0u32 | r) == r) by (bit_vector);
    } else {
        lemma_slice_reg_reads_split(prog, a + 1, b, c);
        let x = spec_op_reg_reads_mask(prog[a]);
        let y = spec_slice_reg_reads(prog, a + 1, b);
        let z = spec_slice_reg_reads(prog, b, c);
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
        OpV1::MapSelect { dst, cond, t, f } =>
            (dst as usize) < MAX_REGIONS && (cond as usize) < MAX_REGIONS
            && (t as usize) < MAX_REGIONS && (f as usize) < MAX_REGIONS,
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
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => true,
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
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1u64,
        OpV1::Fill { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::MapUn { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::MapBin { dst, .. } =>
            if (dst as usize) < MAX_REGIONS { 1u64 + regions[dst as usize].len as u64 } else { 1u64 },
        OpV1::MapSelect { dst, .. } =>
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
    }
}

fn op_single_span_exec(op: OpV1, regions: &[RegionDesc; MAX_REGIONS]) -> (s: u64)
    requires
        forall|r: int| 0 <= r < MAX_REGIONS ==> regions@[r].len <= MAX_REGION_LEN,
    ensures
        s as nat == spec_op_single_span(op, regions@),
{
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1u64,
        OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Gather { .. } => 1u64,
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
    }
}

/// Exact decidable `u64` certificate-fit predicate matching `certify_slice`'s checked arithmetic.
pub open spec fn spec_slice_work_fits_u64(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    start: int,
    end: int,
) -> bool
    decreases end - start,
{
    if start < 0 || end < start || end > prog.len() {
        false
    } else if start == end {
        true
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
                    let wr = spec_slice_work(prog, regions, e_end, end);
                    &&& spec_slice_work_fits_u64(prog, regions, t_start, t_end)
                    &&& spec_slice_work_fits_u64(prog, regions, t_end, e_end)
                    &&& spec_slice_work_fits_u64(prog, regions, e_end, end)
                    &&& 1nat + br + wr <= u64::MAX as nat
                } else {
                    false
                }
            }
            OpV1::Repeat { fuel, body_len, .. } => {
                let b_start = start + 1;
                let b_end = b_start + body_len as int;
                if b_end <= end {
                    let wb = spec_slice_work(prog, regions, b_start, b_end);
                    let wr = spec_slice_work(prog, regions, b_end, end);
                    &&& spec_slice_work_fits_u64(prog, regions, b_start, b_end)
                    &&& spec_slice_work_fits_u64(prog, regions, b_end, end)
                    &&& 1nat + wb <= u64::MAX as nat
                    &&& 1nat + (fuel as nat) * (1nat + wb) + wr <= u64::MAX as nat
                } else {
                    false
                }
            }
            _ => {
                let ow = spec_op_single_work(op, regions);
                let wr = spec_slice_work(prog, regions, start + 1, end);
                &&& spec_slice_work_fits_u64(prog, regions, start + 1, end)
                &&& ow + wr <= u64::MAX as nat
            }
        }
    }
}

/// Exact deterministic admission / rejection specification for `certify_prog_v1_checked` and `exec_prog_v1`.
pub open spec fn spec_cert_reject(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    mem_len: int,
) -> Option<RejectV1> {
    if prog.len() > MAX_PROG_OPS {
        Some(RejectV1::TooManyOps)
    } else if !spec_regions_wf(regions, mem_len) {
        Some(RejectV1::BadRegions)
    } else if !spec_slice_wf(prog, 0, prog.len() as int) {
        Some(RejectV1::BadOp)
    } else if !spec_slice_wf_regions(prog, regions, 0, prog.len() as int) {
        Some(RejectV1::BadRegionShape)
    } else if !spec_slice_work_fits_u64(prog, regions, 0, prog.len() as int) {
        Some(RejectV1::BoundOverflow)
    } else {
        None
    }
}

fn join_if_cert(ct: ProgCert, ce: ProgCert, cr: ProgCert, cond_reg: u8) -> (res: Option<ProgCert>)
    requires
        (cond_reg as int) < MAX_REGS,
        ct.model_parallel_span <= ct.work_bound,
        ce.model_parallel_span <= ce.work_bound,
        cr.model_parallel_span <= cr.work_bound,
    ensures ({
        let br = if ct.work_bound >= ce.work_bound { ct.work_bound as nat } else { ce.work_bound as nat };
        let bs = if ct.model_parallel_span >= ce.model_parallel_span { ct.model_parallel_span as nat } else { ce.model_parallel_span as nat };
        &&& res.is_some() <==> (1nat + br + cr.work_bound as nat <= u64::MAX as nat)
        &&& match res {
            Some(c) => {
                &&& c.reads_mask == (0u16 | (ct.reads_mask | (ce.reads_mask | cr.reads_mask)))
                &&& c.writes_mask == (0u16 | (ct.writes_mask | (ce.writes_mask | cr.writes_mask)))
                &&& c.reg_reads_mask == (spec_reg_bit(cond_reg) | (ct.reg_reads_mask | (ce.reg_reads_mask | cr.reg_reads_mask)))
                &&& c.reg_writes_mask == (0u32 | (ct.reg_writes_mask | (ce.reg_writes_mask | cr.reg_writes_mask)))
                &&& c.work_bound as nat == 1nat + br + cr.work_bound as nat
                &&& c.model_parallel_span as nat == 1nat + bs + cr.model_parallel_span as nat
                &&& c.model_parallel_span <= c.work_bound
            }
            None => !(1nat + br + cr.work_bound as nat <= u64::MAX as nat),
        }
    }),
{
    let bw = if ct.work_bound >= ce.work_bound { ct.work_bound } else { ce.work_bound };
    let bs = if ct.model_parallel_span >= ce.model_parallel_span { ct.model_parallel_span } else { ce.model_parallel_span };
    let w1 = 1u64.checked_add(bw)?;
    let work = w1.checked_add(cr.work_bound)?;
    let s1 = 1u64.checked_add(bs)?;
    let span = s1.checked_add(cr.model_parallel_span)?;
    let cr_bit = reg_bit(cond_reg);
    Some(ProgCert {
        reads_mask: 0u16 | (ct.reads_mask | (ce.reads_mask | cr.reads_mask)),
        writes_mask: 0u16 | (ct.writes_mask | (ce.writes_mask | cr.writes_mask)),
        reg_reads_mask: cr_bit | (ct.reg_reads_mask | (ce.reg_reads_mask | cr.reg_reads_mask)),
        reg_writes_mask: 0u32 | (ct.reg_writes_mask | (ce.reg_writes_mask | cr.reg_writes_mask)),
        work_bound: work,
        model_parallel_span: span,
    })
}

fn join_repeat_cert(cb: ProgCert, cr: ProgCert, cond_reg: u8, fuel: u32) -> (res: Option<ProgCert>)
    requires
        (cond_reg as int) < MAX_REGS,
        cb.model_parallel_span <= cb.work_bound,
        cr.model_parallel_span <= cr.work_bound,
    ensures ({
        let wb = cb.work_bound as nat;
        let sb = cb.model_parallel_span as nat;
        let wr = cr.work_bound as nat;
        let sr = cr.model_parallel_span as nat;
        let ok_fit = 1nat + wb <= u64::MAX as nat
            && 1nat + (fuel as nat) * (1nat + wb) + wr <= u64::MAX as nat;
        &&& res.is_some() <==> ok_fit
        &&& match res {
            Some(c) => {
                &&& c.reads_mask == (0u16 | (cb.reads_mask | cr.reads_mask))
                &&& c.writes_mask == (0u16 | (cb.writes_mask | cr.writes_mask))
                &&& c.reg_reads_mask == (spec_reg_bit(cond_reg) | (cb.reg_reads_mask | cr.reg_reads_mask))
                &&& c.reg_writes_mask == (0u32 | (cb.reg_writes_mask | cr.reg_writes_mask))
                &&& c.work_bound as nat == 1nat + (fuel as nat) * (1nat + wb) + wr
                &&& c.model_parallel_span as nat == 1nat + (fuel as nat) * (1nat + sb) + sr
                &&& c.model_parallel_span <= c.work_bound
            }
            None => !ok_fit,
        }
    }),
{
    let iter_w = 1u64.checked_add(cb.work_bound)?;
    let loop_w = (fuel as u64).checked_mul(iter_w)?;
    let w1 = 1u64.checked_add(loop_w)?;
    let work = w1.checked_add(cr.work_bound)?;
    proof {
        assert((fuel as nat) * (1nat + cb.model_parallel_span as nat) <= (fuel as nat) * (1nat + cb.work_bound as nat))
            by (nonlinear_arith) requires cb.model_parallel_span <= cb.work_bound;
    }
    let iter_s = 1u64.checked_add(cb.model_parallel_span)?;
    let loop_s = (fuel as u64).checked_mul(iter_s)?;
    let s1 = 1u64.checked_add(loop_s)?;
    let span = s1.checked_add(cr.model_parallel_span)?;
    let cr_bit = reg_bit(cond_reg);
    Some(ProgCert {
        reads_mask: 0u16 | (cb.reads_mask | cr.reads_mask),
        writes_mask: 0u16 | (cb.writes_mask | cr.writes_mask),
        reg_reads_mask: cr_bit | (cb.reg_reads_mask | cr.reg_reads_mask),
        reg_writes_mask: 0u32 | (cb.reg_writes_mask | cr.reg_writes_mask),
        work_bound: work,
        model_parallel_span: span,
    })
}

proof fn lemma_if_cert_masks(prog: Seq<OpV1>, start: int, t_start: int, t_end: int, e_end: int, end: int, cond_reg: u8)
    requires
        0 <= start < t_start <= t_end <= e_end <= end <= prog.len(),
        t_start == start + 1,
        prog[start] == (OpV1::If { cond_reg, then_len: (t_end - t_start) as u16, else_len: (e_end - t_end) as u16 }),
        spec_slice_wf(prog, start, end),
    ensures
        spec_slice_reads(prog, start, end) == (0u16 | (spec_slice_reads(prog, t_start, t_end) | (spec_slice_reads(prog, t_end, e_end) | spec_slice_reads(prog, e_end, end)))),
        spec_slice_writes(prog, start, end) == (0u16 | (spec_slice_writes(prog, t_start, t_end) | (spec_slice_writes(prog, t_end, e_end) | spec_slice_writes(prog, e_end, end)))),
        spec_slice_reg_reads(prog, start, end) == (spec_reg_bit(cond_reg) | (spec_slice_reg_reads(prog, t_start, t_end) | (spec_slice_reg_reads(prog, t_end, e_end) | spec_slice_reg_reads(prog, e_end, end)))),
        spec_slice_reg_writes(prog, start, end) == (0u32 | (spec_slice_reg_writes(prog, t_start, t_end) | (spec_slice_reg_writes(prog, t_end, e_end) | spec_slice_reg_writes(prog, e_end, end)))),
{
    lemma_slice_reads_split(prog, t_start, t_end, end);
    lemma_slice_reads_split(prog, t_end, e_end, end);
    lemma_slice_writes_split(prog, t_start, t_end, end);
    lemma_slice_writes_split(prog, t_end, e_end, end);
    lemma_slice_reg_reads_split(prog, t_start, t_end, end);
    lemma_slice_reg_reads_split(prog, t_end, e_end, end);
    lemma_slice_reg_writes_split(prog, t_start, t_end, end);
    lemma_slice_reg_writes_split(prog, t_end, e_end, end);
}

proof fn lemma_repeat_cert_masks(prog: Seq<OpV1>, start: int, b_start: int, b_end: int, end: int, cond_reg: u8, fuel: u32)
    requires
        0 <= start < b_start <= b_end <= end <= prog.len(),
        b_start == start + 1,
        prog[start] == (OpV1::Repeat { fuel, cond_reg, body_len: (b_end - b_start) as u16 }),
        spec_slice_wf(prog, start, end),
    ensures
        spec_slice_reads(prog, start, end) == (0u16 | (spec_slice_reads(prog, b_start, b_end) | spec_slice_reads(prog, b_end, end))),
        spec_slice_writes(prog, start, end) == (0u16 | (spec_slice_writes(prog, b_start, b_end) | spec_slice_writes(prog, b_end, end))),
        spec_slice_reg_reads(prog, start, end) == (spec_reg_bit(cond_reg) | (spec_slice_reg_reads(prog, b_start, b_end) | spec_slice_reg_reads(prog, b_end, end))),
        spec_slice_reg_writes(prog, start, end) == (0u32 | (spec_slice_reg_writes(prog, b_start, b_end) | spec_slice_reg_writes(prog, b_end, end))),
{
    lemma_slice_reads_split(prog, b_start, b_end, end);
    lemma_slice_writes_split(prog, b_start, b_end, end);
    lemma_slice_reg_reads_split(prog, b_start, b_end, end);
    lemma_slice_reg_writes_split(prog, b_start, b_end, end);
}

fn join_leaf_cert(op: OpV1, regions: &[RegionDesc; MAX_REGIONS], cr: ProgCert) -> (res: Option<ProgCert>)
    requires
        !(op is If) && !(op is Repeat),
        spec_op_wf_indices(op),
        forall|r: int| 0 <= r < MAX_REGIONS ==> regions@[r].len <= MAX_REGION_LEN,
        cr.model_parallel_span <= cr.work_bound,
    ensures ({
        let ow = spec_op_single_work(op, regions@);
        let os = spec_op_single_span(op, regions@);
        let ok_fit = ow + cr.work_bound as nat <= u64::MAX as nat;
        &&& res.is_some() <==> ok_fit
        &&& match res {
            Some(c) => {
                &&& c.reads_mask == (spec_op_reads_mask(op) | cr.reads_mask)
                &&& c.writes_mask == (spec_op_writes_mask(op) | cr.writes_mask)
                &&& c.reg_reads_mask == (spec_op_reg_reads_mask(op) | cr.reg_reads_mask)
                &&& c.reg_writes_mask == (spec_op_reg_writes_mask(op) | cr.reg_writes_mask)
                &&& c.work_bound as nat == ow + cr.work_bound as nat
                &&& c.model_parallel_span as nat == os + cr.model_parallel_span as nat
                &&& c.model_parallel_span <= c.work_bound
            }
            None => !ok_fit,
        }
    }),
{
    let ow = op_single_work_exec(op, regions);
    let os = op_single_span_exec(op, regions);
    let work = ow.checked_add(cr.work_bound)?;
    let span = os.checked_add(cr.model_parallel_span)?;
    Some(ProgCert {
        reads_mask: op_reads_mask(op) | cr.reads_mask,
        writes_mask: op_writes_mask(op) | cr.writes_mask,
        reg_reads_mask: op_reg_reads_mask(op) | cr.reg_reads_mask,
        reg_writes_mask: op_reg_writes_mask(op) | cr.reg_writes_mask,
        work_bound: work,
        model_parallel_span: span,
    })
}

proof fn lemma_cert_if_bounds_monotone(tw: nat, ts: nat, ew: nat, es: nat, rw: nat, rs: nat)
    requires
        ts <= tw,
        es <= ew,
        rs <= rw,
    ensures
        1nat + (if ts >= es { ts } else { es }) + rs <= 1nat + (if tw >= ew { tw } else { ew }) + rw,
{
}

proof fn lemma_cert_repeat_bounds_monotone(fuel: nat, wb: nat, sb: nat, wr: nat, sr: nat)
    requires
        sb <= wb,
        sr <= wr,
    ensures
        1nat + fuel * (1nat + sb) + sr <= 1nat + fuel * (1nat + wb) + wr,
{
    assert(fuel * (1nat + sb) <= fuel * (1nat + wb)) by (nonlinear_arith)
        requires sb <= wb;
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
        res.is_some() <==> spec_slice_work_fits_u64(prog@, regions@, start as int, end as int),
        match res {
            Some(c) => {
                &&& c.reads_mask == spec_slice_reads(prog@, start as int, end as int)
                &&& c.writes_mask == spec_slice_writes(prog@, start as int, end as int)
                &&& c.reg_reads_mask == spec_slice_reg_reads(prog@, start as int, end as int)
                &&& c.reg_writes_mask == spec_slice_reg_writes(prog@, start as int, end as int)
                &&& c.work_bound as nat == spec_slice_work(prog@, regions@, start as int, end as int)
                &&& c.model_parallel_span as nat == spec_slice_span(prog@, regions@, start as int, end as int)
                &&& c.model_parallel_span <= c.work_bound
            }
            None => !spec_slice_work_fits_u64(prog@, regions@, start as int, end as int),
        },
    decreases end - start,
{
    if start == end {
        return Some(ProgCert {
            reads_mask: 0u16,
            writes_mask: 0u16,
            reg_reads_mask: 0u32,
            reg_writes_mask: 0u32,
            work_bound: 0u64,
            model_parallel_span: 0u64,
        });
    }
    let op = prog[start];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as usize;
            let e_end = t_end + else_len as usize;
            let ct = certify_slice(prog, regions, t_start, t_end)?;
            let ce = certify_slice(prog, regions, t_end, e_end)?;
            let cr = certify_slice(prog, regions, e_end, end)?;
            proof {
                lemma_if_cert_masks(prog@, start as int, t_start as int, t_end as int, e_end as int, end as int, cond_reg);
            }
            join_if_cert(ct, ce, cr, cond_reg)
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as usize;
            let cb = certify_slice(prog, regions, b_start, b_end)?;
            let cr = certify_slice(prog, regions, b_end, end)?;
            proof {
                lemma_repeat_cert_masks(prog@, start as int, b_start as int, b_end as int, end as int, cond_reg, fuel);
            }
            join_repeat_cert(cb, cr, cond_reg, fuel)
        }
        _ => {
            let cr = certify_slice(prog, regions, start + 1, end)?;
            join_leaf_cert(op, regions, cr)
        }
    }
}

/// Gate-8 total validator + `(AdmissionBound, model_parallel_span, memory & register effects)` certifier
/// with explicit `RejectV1` reasons.
pub fn certify_prog_v1_checked(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem_len: usize,
) -> (res: Result<ProgCert, RejectV1>)
    ensures
        res.is_ok() <==> spec_cert_reject(prog@, regions@, mem_len as int).is_none(),
        match res {
            Ok(c) => {
                &&& prog.len() <= MAX_PROG_OPS
                &&& spec_regions_wf(regions@, mem_len as int)
                &&& spec_slice_wf(prog@, 0, prog.len() as int)
                &&& spec_slice_wf_regions(prog@, regions@, 0, prog.len() as int)
                &&& spec_slice_work_fits_u64(prog@, regions@, 0, prog.len() as int)
                &&& c.reads_mask == spec_slice_reads(prog@, 0, prog.len() as int)
                &&& c.writes_mask == spec_slice_writes(prog@, 0, prog.len() as int)
                &&& c.reg_reads_mask == spec_slice_reg_reads(prog@, 0, prog.len() as int)
                &&& c.reg_writes_mask == spec_slice_reg_writes(prog@, 0, prog.len() as int)
                &&& c.work_bound as nat == spec_slice_work(prog@, regions@, 0, prog.len() as int)
                &&& c.model_parallel_span as nat == spec_slice_span(prog@, regions@, 0, prog.len() as int)
                &&& c.model_parallel_span <= c.work_bound
            }
            Err(rej) => spec_cert_reject(prog@, regions@, mem_len as int) == Some(rej),
        },
{
    if prog.len() > MAX_PROG_OPS {
        return Err(RejectV1::TooManyOps);
    }
    if !check_regions_wf(regions, mem_len) {
        return Err(RejectV1::BadRegions);
    }
    if !check_slice_wf(prog, 0, prog.len()) {
        return Err(RejectV1::BadOp);
    }
    if !check_slice_wf_regions(prog, regions, 0, prog.len()) {
        return Err(RejectV1::BadRegionShape);
    }
    match certify_slice(prog, regions, 0, prog.len()) {
        Some(c) => Ok(c),
        None => Err(RejectV1::BoundOverflow),
    }
}

/// Gate-8 total validator + certifier (`Option` view with exact `<==>`).
pub fn certify_prog_v1(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem_len: usize,
) -> (res: Option<ProgCert>)
    ensures
        res.is_some() <==> spec_cert_reject(prog@, regions@, mem_len as int).is_none(),
        match res {
            Some(c) => {
                &&& prog.len() <= MAX_PROG_OPS
                &&& spec_regions_wf(regions@, mem_len as int)
                &&& spec_slice_wf(prog@, 0, prog.len() as int)
                &&& spec_slice_wf_regions(prog@, regions@, 0, prog.len() as int)
                &&& spec_slice_work_fits_u64(prog@, regions@, 0, prog.len() as int)
                &&& c.reads_mask == spec_slice_reads(prog@, 0, prog.len() as int)
                &&& c.writes_mask == spec_slice_writes(prog@, 0, prog.len() as int)
                &&& c.reg_reads_mask == spec_slice_reg_reads(prog@, 0, prog.len() as int)
                &&& c.reg_writes_mask == spec_slice_reg_writes(prog@, 0, prog.len() as int)
                &&& c.work_bound as nat == spec_slice_work(prog@, regions@, 0, prog.len() as int)
                &&& c.model_parallel_span as nat == spec_slice_span(prog@, regions@, 0, prog.len() as int)
                &&& c.model_parallel_span <= c.work_bound
            }
            None => spec_cert_reject(prog@, regions@, mem_len as int).is_some(),
        },
{
    match certify_prog_v1_checked(prog, regions, mem_len) {
        Ok(c) => Some(c),
        Err(_) => None,
    }
}

} // verus! (base)

mod sort_sem {
use super::*;

verus! {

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

#[verifier::opaque]
pub open spec fn spec_is_perm(p: Seq<int>, n: int) -> bool {
    &&& p.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] p[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < n ==> p[i] != p[j]
}

#[verifier::opaque]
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
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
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
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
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
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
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
    reveal(spec_is_perm);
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
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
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
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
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

/// Opaque single-column swap specification so `spec_at` frame quantifiers stay out of
/// `sift_down_kpt`'s SMT context across arbitrary solver seeds.
#[verifier::opaque]
pub open spec fn spec_swap_at(
    pre: Seq<i64>,
    post: Seq<i64>,
    off: int,
    len: int,
    a: int,
    b: int,
) -> bool {
    &&& spec_at(post, off, a) == spec_at(pre, off, b)
    &&& spec_at(post, off, b) == spec_at(pre, off, a)
    &&& forall|i: int| 0 <= i < len && i != a && i != b ==>
        #[trigger] spec_at(post, off, i) == spec_at(pre, off, i)
}

/// Opaque prefix-local permutation property (all indices `< heap_len` stay in `< heap_len`,
/// suffix `[heap_len..k_len)` stays identity) so `q[j]` triggers stay out of `sift_down_kpt`'s loop.
#[verifier::opaque]
pub open spec fn spec_perm_in_prefix(q: Seq<int>, heap_len: int, k_len: int) -> bool {
    &&& forall|j: int| 0 <= j < heap_len ==> 0 <= #[trigger] q[j] < heap_len
    &&& forall|j: int| heap_len <= j < k_len ==> #[trigger] q[j] == j
}

proof fn lemma_perm_in_prefix_id(heap_len: int, k_len: int)
    requires
        0 <= heap_len <= k_len,
    ensures
        spec_perm_in_prefix(spec_perm_id(k_len), heap_len, k_len),
{
    reveal(spec_perm_in_prefix);
}

proof fn lemma_perm_in_prefix_elim(q: Seq<int>, heap_len: int, k_len: int)
    requires
        spec_perm_in_prefix(q, heap_len, k_len),
    ensures
        forall|j: int| 0 <= j < heap_len ==> 0 <= #[trigger] q[j] < heap_len,
        forall|j: int| heap_len <= j < k_len ==> #[trigger] q[j] == j,
{
    reveal(spec_perm_in_prefix);
}

#[verifier::opaque]
spec fn spec_outside_range(pre: Seq<i64>, post: Seq<i64>, off: int, len: int) -> bool {
    &&& post.len() == pre.len()
    &&& forall|idx: int| 0 <= idx < pre.len() && !(off <= idx && idx < off + len)
        ==> #[trigger] post[idx] == pre[idx]
}

proof fn lemma_outside_range_at(pre: Seq<i64>, post: Seq<i64>, off: int, len: int, idx: int)
    requires
        spec_outside_range(pre, post, off, len),
        0 <= idx < pre.len(),
        !(off <= idx && idx < off + len),
    ensures
        post[idx] == pre[idx],
{
    reveal(spec_outside_range);
}

proof fn lemma_outside_range_refl(m: Seq<i64>, off: int, len: int)
    ensures
        spec_outside_range(m, m, off, len),
{
    reveal(spec_outside_range);
}

proof fn lemma_outside_range_trans(m0: Seq<i64>, m1: Seq<i64>, m2: Seq<i64>, off: int, len: int)
    requires
        spec_outside_range(m0, m1, off, len),
        spec_outside_range(m1, m2, off, len),
    ensures
        spec_outside_range(m0, m2, off, len),
{
    reveal(spec_outside_range);
}

proof fn lemma_swap_at_refl(m: Seq<i64>, off: int, len: int, a: int)
    requires
        0 <= a < len,
    ensures
        spec_swap_at(m, m, off, len, a, a),
{
    reveal(spec_swap_at);
}

fn swap_one(mem: &mut [i64], off: usize, len: usize, a: usize, b: usize)
    requires
        off + len <= old(mem).len(),
        a < len,
        b < len,
    ensures
        final(mem).len() == old(mem).len(),
        spec_swap_at(old(mem)@, final(mem)@, off as int, len as int, a as int, b as int),
        spec_outside_range(old(mem)@, final(mem)@, off as int, len as int),
{
    let va = mem[off + a];
    let vb = mem[off + b];
    mem[off + a] = vb;
    mem[off + b] = va;
    proof {
        reveal(spec_swap_at);
        reveal(spec_outside_range);
    }
}

proof fn lemma_lift_swap_after(
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    off: int,
    other_off: int,
    len: int,
    a: int,
    b: int,
)
    requires
        0 <= off && off + len <= m0.len(),
        0 <= a < len && 0 <= b < len,
        m1.len() == m0.len() && m2.len() == m0.len(),
        (off + len <= other_off) || (other_off + len <= off),
        spec_swap_at(m0, m1, off, len, a, b),
        spec_outside_range(m1, m2, other_off, len),
    ensures
        spec_swap_at(m0, m2, off, len, a, b),
{
    reveal(spec_swap_at);
    lemma_outside_range_at(m1, m2, other_off, len, off + a);
    lemma_outside_range_at(m1, m2, other_off, len, off + b);
    assert forall|i: int| 0 <= i < len && i != a && i != b
        implies #[trigger] spec_at(m2, off, i) == spec_at(m0, off, i) by {
        assert(spec_at(m1, off, i) == spec_at(m0, off, i));
        lemma_outside_range_at(m1, m2, other_off, len, off + i);
    };
}

proof fn lemma_lift_swap_before(
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    off: int,
    other_off: int,
    len: int,
    a: int,
    b: int,
)
    requires
        0 <= off && off + len <= m0.len(),
        0 <= a < len && 0 <= b < len,
        m1.len() == m0.len() && m2.len() == m0.len(),
        (off + len <= other_off) || (other_off + len <= off),
        spec_outside_range(m0, m1, other_off, len),
        spec_swap_at(m1, m2, off, len, a, b),
    ensures
        spec_swap_at(m0, m2, off, len, a, b),
{
    reveal(spec_swap_at);
    lemma_outside_range_at(m0, m1, other_off, len, off + a);
    lemma_outside_range_at(m0, m1, other_off, len, off + b);
    assert forall|i: int| 0 <= i < len && i != a && i != b
        implies #[trigger] spec_at(m2, off, i) == spec_at(m0, off, i) by {
        assert(spec_at(m2, off, i) == spec_at(m1, off, i));
        lemma_outside_range_at(m0, m1, other_off, len, off + i);
    };
}

proof fn lemma_kpt_frame_from_outside(
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    m3: Seq<i64>,
    k_off: int,
    k_len: int,
    p_off: int,
    t_off: int,
    has_payload: bool,
)
    requires
        m1.len() == m0.len() && m2.len() == m0.len() && m3.len() == m0.len(),
        spec_outside_range(m0, m1, k_off, k_len),
        spec_outside_range(m1, m2, t_off, k_len),
        has_payload ==> spec_outside_range(m2, m3, p_off, k_len),
        !has_payload ==> m3 == m2,
    ensures
        spec_sort_frame(m0, m3, k_off, k_len, p_off, t_off, has_payload),
{
    reveal(spec_sort_frame);
    assert forall|idx: int| 0 <= idx < m0.len()
        && !(k_off <= idx && idx < k_off + k_len)
        && !(t_off <= idx && idx < t_off + k_len)
        && !(has_payload && p_off <= idx && idx < p_off + k_len)
        implies #[trigger] m3[idx] == m0[idx] by {
        lemma_outside_range_at(m0, m1, k_off, k_len, idx);
        lemma_outside_range_at(m1, m2, t_off, k_len, idx);
        if has_payload {
            lemma_outside_range_at(m2, m3, p_off, k_len, idx);
        }
    };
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
        spec_swap_at(old(mem)@, final(mem)@, k_off as int, k_len as int, a as int, b as int),
        spec_swap_at(old(mem)@, final(mem)@, t_off as int, k_len as int, a as int, b as int),
        has_payload ==> spec_swap_at(old(mem)@, final(mem)@, p_off as int, k_len as int, a as int, b as int),
        spec_sort_frame(old(mem)@, final(mem)@, k_off as int, k_len as int, p_off as int, t_off as int, has_payload),
{
    let ghost m0 = mem@;
    swap_one(mem, k_off, k_len, a, b);
    let ghost m1 = mem@;
    swap_one(mem, t_off, k_len, a, b);
    let ghost m2 = mem@;
    if has_payload {
        swap_one(mem, p_off, k_len, a, b);
    }
    let ghost m3 = mem@;
    proof {
        lemma_lift_swap_after(m0, m1, m2, k_off as int, t_off as int, k_len as int, a as int, b as int);
        lemma_lift_swap_before(m0, m1, m2, t_off as int, k_off as int, k_len as int, a as int, b as int);
        if has_payload {
            lemma_lift_swap_after(m0, m2, m3, k_off as int, p_off as int, k_len as int, a as int, b as int);
            lemma_lift_swap_after(m0, m2, m3, t_off as int, p_off as int, k_len as int, a as int, b as int);
            lemma_lift_swap_before(m1, m2, m3, p_off as int, t_off as int, k_len as int, a as int, b as int);
            lemma_lift_swap_before(m0, m1, m3, p_off as int, k_off as int, k_len as int, a as int, b as int);
        }
        lemma_kpt_frame_from_outside(m0, m1, m2, m3, k_off as int, k_len as int, p_off as int, t_off as int, has_payload);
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
        spec_swap_at(pre, post, k_off, k_len, cur, largest),
        spec_swap_at(pre, post, t_off, k_len, cur, largest),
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
    reveal(spec_swap_at);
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

/// Pure functional `(key, tag)` strict greater-than comparison on sequences.
pub open spec fn spec_kt_gt_seq(keys: Seq<i64>, tags: Seq<i64>, a: int, b: int) -> bool {
    keys[a] > keys[b] || (keys[a] == keys[b] && tags[a] > tags[b])
}

/// Independent pure trace specification of `sift_down_kpt`'s executed sift events:
/// returns `(final_keys, final_tags, actual_sift_steps)` where every swap increments the
/// counter by 1 and the terminal exit check adds 1.
pub open spec fn spec_sift_down_trace(
    keys: Seq<i64>,
    tags: Seq<i64>,
    heap_len: int,
    cur: int,
) -> (Seq<i64>, Seq<i64>, nat)
    decreases heap_len - cur,
{
    let left = 2 * cur + 1;
    if cur < 0 || left >= heap_len || heap_len > keys.len() || keys.len() != tags.len() {
        (keys, tags, 1nat)
    } else {
        let l1 = if spec_kt_gt_seq(keys, tags, left, cur) { left } else { cur };
        let right = left + 1;
        let largest = if right < heap_len && spec_kt_gt_seq(keys, tags, right, l1) { right } else { l1 };
        if largest == cur {
            (keys, tags, 1nat)
        } else {
            let nk = keys.update(cur, keys[largest]).update(largest, keys[cur]);
            let nt = tags.update(cur, tags[largest]).update(largest, tags[cur]);
            let (fk, ft, rem) = spec_sift_down_trace(nk, nt, heap_len, largest);
            (fk, ft, 1nat + rem)
        }
    }
}

/// Independent pure trace specification of heapsort Phase 1 (bottom-up heap build).
pub open spec fn spec_heapsort_build_trace(
    keys: Seq<i64>,
    tags: Seq<i64>,
    i: int,
) -> (Seq<i64>, Seq<i64>, nat)
    decreases i,
{
    if i <= 0 || i > keys.len() || keys.len() != tags.len() {
        (keys, tags, 0nat)
    } else {
        let (k1, t1, s1) = spec_sift_down_trace(keys, tags, keys.len() as int, i - 1);
        let (kf, tf, s_rest) = spec_heapsort_build_trace(k1, t1, i - 1);
        (kf, tf, s1 + s_rest)
    }
}

/// Independent pure trace specification of heapsort Phase 2 (repeated root extraction + sift).
pub open spec fn spec_heapsort_extract_trace(
    keys: Seq<i64>,
    tags: Seq<i64>,
    end: int,
) -> (Seq<i64>, Seq<i64>, nat)
    decreases end,
{
    if end <= 1 || end > keys.len() || keys.len() != tags.len() {
        (keys, tags, 0nat)
    } else {
        let ne = end - 1;
        let ks = keys.update(0, keys[ne]).update(ne, keys[0]);
        let ts = tags.update(0, tags[ne]).update(ne, tags[0]);
        let (k1, t1, s1) = spec_sift_down_trace(ks, ts, ne, 0);
        let (kf, tf, s_rest) = spec_heapsort_extract_trace(k1, t1, ne);
        (kf, tf, s1 + 1nat + s_rest)
    }
}

/// Exact executed event count for `OpV1::SortBy` (entry + tag init + Phase 1 sifts + Phase 2 swaps & sifts).
pub open spec fn spec_heapsort_steps(keys: Seq<i64>) -> nat {
    let n = keys.len() as int;
    if n == 0 {
        1nat
    } else if n == 1 {
        2nat
    } else {
        let tags0 = Seq::new(n as nat, |j: int| j as i64);
        let (k1, t1, s1) = spec_heapsort_build_trace(keys, tags0, n);
        let (_, _, s2) = spec_heapsort_extract_trace(k1, t1, n);
        1nat + (n as nat) + s1 + s2
    }
}

proof fn lemma_subrange_after_swap(
    pre: Seq<i64>,
    post: Seq<i64>,
    off: int,
    len: int,
    a: int,
    b: int,
)
    requires
        0 <= off && 0 <= len && off + len <= pre.len(),
        post.len() == pre.len(),
        0 <= a < len && 0 <= b < len,
        spec_at(post, off, a) == spec_at(pre, off, b),
        spec_at(post, off, b) == spec_at(pre, off, a),
        forall|i: int| 0 <= i < len && i != a && i != b ==>
            #[trigger] spec_at(post, off, i) == spec_at(pre, off, i),
    ensures ({
        let ps = pre.subrange(off, off + len);
        post.subrange(off, off + len) =~= ps.update(a, ps[b]).update(b, ps[a])
    }),
{
    let ps = pre.subrange(off, off + len);
    let qs = post.subrange(off, off + len);
    let exp = ps.update(a, ps[b]).update(b, ps[a]);
    assert forall|i: int| 0 <= i < len implies qs[i] == exp[i] by {
        if i == a {
            assert(qs[i] == spec_at(post, off, a));
        } else if i == b {
            assert(qs[i] == spec_at(post, off, b));
        } else {
            assert(qs[i] == spec_at(post, off, i));
            assert(ps[i] == spec_at(pre, off, i));
        }
    };
}

proof fn lemma_sift_down_trace_bound(
    keys: Seq<i64>,
    tags: Seq<i64>,
    heap_len: int,
    cur: int,
    span_rem: nat,
)
    requires
        0 <= cur < heap_len <= keys.len(),
        keys.len() == tags.len(),
        span_rem >= 1nat,
        heap_len <= (cur + 1) * (span_rem as int),
    ensures ({
        let tr = spec_sift_down_trace(keys, tags, heap_len, cur);
        &&& tr.0.len() == keys.len()
        &&& tr.1.len() == tags.len()
        &&& tr.2 <= spec_ceil_log2(span_rem) + 1nat
    }),
    decreases heap_len - cur,
{
    let left = 2 * cur + 1;
    if left >= heap_len {
    } else {
        let l1 = if spec_kt_gt_seq(keys, tags, left, cur) { left } else { cur };
        let right = left + 1;
        let largest = if right < heap_len && spec_kt_gt_seq(keys, tags, right, l1) { right } else { l1 };
        if largest == cur {
        } else {
            assert(span_rem > 1nat) by (nonlinear_arith)
                requires
                    heap_len <= (cur + 1) * (span_rem as int),
                    2 * cur + 1 < heap_len,
                    cur >= 0,
                    span_rem >= 1nat;
            let next_span: nat = (span_rem + 1nat) / 2nat;
            assert(next_span >= 1nat && 2nat * next_span >= span_rem);
            assert(largest + 1 >= 2 * (cur + 1));
            assert(heap_len <= (largest + 1) * (next_span as int)) by (nonlinear_arith)
                requires
                    heap_len <= (cur + 1) * (span_rem as int),
                    largest + 1 >= 2 * (cur + 1),
                    2nat * next_span >= span_rem,
                    cur >= 0,
                    next_span >= 1nat;
            assert(spec_ceil_log2(span_rem) == 1nat + spec_ceil_log2(next_span));
            let nk = keys.update(cur, keys[largest]).update(largest, keys[cur]);
            let nt = tags.update(cur, tags[largest]).update(largest, tags[cur]);
            lemma_sift_down_trace_bound(nk, nt, heap_len, largest, next_span);
        }
    }
}

proof fn lemma_heapsort_build_trace_bound(
    keys: Seq<i64>,
    tags: Seq<i64>,
    i: int,
)
    requires
        2 <= keys.len(),
        keys.len() == tags.len(),
        0 <= i <= keys.len(),
    ensures ({
        let n = keys.len() as nat;
        let tr = spec_heapsort_build_trace(keys, tags, i);
        &&& tr.0.len() == keys.len()
        &&& tr.1.len() == tags.len()
        &&& tr.2 <= (i as nat) * (spec_ceil_log2(n) + 1nat)
    }),
    decreases i,
{
    if i == 0 {
    } else {
        let n = keys.len() as int;
        assert(n <= ((i - 1) + 1) * n) by (nonlinear_arith) requires i >= 1, n >= 2;
        lemma_sift_down_trace_bound(keys, tags, n, i - 1, n as nat);
        let (k1, t1, _s1) = spec_sift_down_trace(keys, tags, n, i - 1);
        lemma_heapsort_build_trace_bound(k1, t1, i - 1);
        let m = spec_ceil_log2(n as nat) + 1nat;
        assert((i as nat) * m == m + ((i - 1) as nat) * m) by (nonlinear_arith) requires i >= 1;
    }
}

proof fn lemma_heapsort_extract_trace_bound(
    keys: Seq<i64>,
    tags: Seq<i64>,
    end: int,
)
    requires
        2 <= keys.len(),
        keys.len() == tags.len(),
        1 <= end <= keys.len(),
    ensures ({
        let n = keys.len() as nat;
        let tr = spec_heapsort_extract_trace(keys, tags, end);
        &&& tr.0.len() == keys.len()
        &&& tr.1.len() == tags.len()
        &&& tr.2 <= ((end - 1) as nat) * (spec_ceil_log2(n) + 2nat)
    }),
    decreases end,
{
    if end == 1 {
    } else {
        let n = keys.len() as int;
        let ne = end - 1;
        let ks = keys.update(0, keys[ne]).update(ne, keys[0]);
        let ts = tags.update(0, tags[ne]).update(ne, tags[0]);
        assert(ne <= (0 + 1) * n) by (nonlinear_arith) requires ne <= n;
        lemma_sift_down_trace_bound(ks, ts, ne, 0, n as nat);
        let (k1, t1, _s1) = spec_sift_down_trace(ks, ts, ne, 0);
        lemma_heapsort_extract_trace_bound(k1, t1, ne);
        let m2 = spec_ceil_log2(n as nat) + 2nat;
        assert(((end - 1) as nat) * m2 == m2 + ((ne - 1) as nat) * m2) by (nonlinear_arith) requires end >= 2, ne == end - 1;
    }
}

proof fn lemma_heapsort_steps_le_work(keys: Seq<i64>)
    ensures ({
        let n = keys.len() as nat;
        spec_heapsort_steps(keys) <= 1nat + 3nat * n * (spec_ceil_log2(n) + 1nat)
    }),
{
    let n = keys.len() as nat;
    if n == 0nat {
    } else if n == 1nat {
        assert(spec_ceil_log2(1nat) == 0nat);
    } else {
        let tags0 = Seq::new(n, |j: int| j as i64);
        lemma_heapsort_build_trace_bound(keys, tags0, n as int);
        let (k1, t1, s1) = spec_heapsort_build_trace(keys, tags0, n as int);
        lemma_heapsort_extract_trace_bound(k1, t1, n as int);
        let (_, _, s2) = spec_heapsort_extract_trace(k1, t1, n as int);
        let m = spec_ceil_log2(n) + 1nat;
        assert(spec_ceil_log2(n) >= 1nat);
        assert(1nat + n + n * m + ((n - 1nat) as nat) * (m + 1nat) <= 1nat + 3nat * n * m) by (nonlinear_arith)
            requires n >= 2nat, m >= 2nat;
    }
}

/// Opaque frame predicate for `SortBy` helper loops so `mem[idx]` triggers never
/// flood Z3 inside `sift_down_kpt` across arbitrary solver seeds.
#[verifier::opaque]
pub open spec fn spec_sort_frame(
    orig_mem: Seq<i64>,
    cur_mem: Seq<i64>,
    k_off: int,
    k_len: int,
    p_off: int,
    t_off: int,
    has_payload: bool,
) -> bool {
    forall|idx: int| 0 <= idx < orig_mem.len()
        && !(k_off <= idx && idx < k_off + k_len)
        && !(t_off <= idx && idx < t_off + k_len)
        && !(has_payload && p_off <= idx && idx < p_off + k_len)
        ==> #[trigger] cur_mem[idx] == orig_mem[idx]
}

proof fn lemma_sort_frame_refl(
    orig_mem: Seq<i64>,
    k_off: int,
    k_len: int,
    p_off: int,
    t_off: int,
    has_payload: bool,
)
    ensures
        spec_sort_frame(orig_mem, orig_mem, k_off, k_len, p_off, t_off, has_payload),
{
    reveal(spec_sort_frame);
}

proof fn lemma_sort_frame_elim(
    orig_mem: Seq<i64>,
    cur_mem: Seq<i64>,
    k_off: int,
    k_len: int,
    p_off: int,
    t_off: int,
    has_payload: bool,
)
    requires
        spec_sort_frame(orig_mem, cur_mem, k_off, k_len, p_off, t_off, has_payload),
    ensures
        forall|idx: int| 0 <= idx < orig_mem.len()
            && !(k_off <= idx && idx < k_off + k_len)
            && !(t_off <= idx && idx < t_off + k_len)
            && !(has_payload && p_off <= idx && idx < p_off + k_len)
            ==> #[trigger] cur_mem[idx] == orig_mem[idx],
{
    reveal(spec_sort_frame);
}

proof fn lemma_sift_span_halve(
    heap_len: int,
    cur: int,
    largest: int,
    span_rem: u64,
    next_span: u64,
)
    requires
        0 <= cur,
        2 * cur + 1 < heap_len,
        largest + 1 >= 2 * (cur + 1),
        span_rem >= 1u64,
        heap_len <= (cur + 1) * (span_rem as int),
        next_span == (span_rem / 2u64) + (span_rem % 2u64),
    ensures
        next_span >= 1u64,
        heap_len <= (largest + 1) * (next_span as int),
        spec_ceil_log2(span_rem as nat) == 1nat + spec_ceil_log2(next_span as nat),
{
    assert(span_rem > 1u64) by (nonlinear_arith)
        requires
            heap_len <= (cur + 1) * (span_rem as int),
            2 * cur + 1 < heap_len,
            cur >= 0,
            span_rem >= 1u64;
    assert(next_span as int == (span_rem as int + 1) / 2);
    assert(2 * (next_span as int) >= span_rem as int);
    assert(heap_len <= (largest + 1) * (next_span as int)) by (nonlinear_arith)
        requires
            heap_len <= (cur + 1) * (span_rem as int),
            largest + 1 >= 2 * (cur + 1),
            2 * (next_span as int) >= span_rem as int,
            cur >= 0,
            next_span >= 1u64;
    assert(spec_ceil_log2(span_rem as nat) == 1nat + spec_ceil_log2(next_span as nat));
}

proof fn lemma_sift_perm_and_frame_step(
    orig_mem: Seq<i64>,
    pre: Seq<i64>,
    post: Seq<i64>,
    k_off: int,
    k_len: int,
    p_off: int,
    t_off: int,
    has_payload: bool,
    heap_len: int,
    old_q: Seq<int>,
    cur: int,
    largest: int,
) -> (new_q: Seq<int>)
    requires
        0 <= cur < heap_len <= k_len <= MAX_REGION_LEN as int,
        0 <= largest < heap_len,
        pre.len() == orig_mem.len(),
        post.len() == orig_mem.len(),
        0 <= k_off && k_off + k_len <= orig_mem.len(),
        0 <= t_off && t_off + k_len <= orig_mem.len(),
        !has_payload || (0 <= p_off && p_off + k_len <= orig_mem.len()),
        old_q.len() == k_len,
        spec_is_perm(old_q, k_len),
        spec_perm_in_prefix(old_q, heap_len, k_len),
        spec_permuted_by(orig_mem, pre, k_off, k_len, old_q),
        spec_permuted_by(orig_mem, pre, t_off, k_len, old_q),
        has_payload ==> spec_permuted_by(orig_mem, pre, p_off, k_len, old_q),
        spec_swap_at(pre, post, k_off, k_len, cur, largest),
        spec_swap_at(pre, post, t_off, k_len, cur, largest),
        has_payload ==> spec_swap_at(pre, post, p_off, k_len, cur, largest),
        spec_sort_frame(orig_mem, pre, k_off, k_len, p_off, t_off, has_payload),
        spec_sort_frame(pre, post, k_off, k_len, p_off, t_off, has_payload),
    ensures
        new_q == spec_perm_swap(old_q, cur, largest),
        new_q.len() == k_len,
        spec_is_perm(new_q, k_len),
        spec_perm_in_prefix(new_q, heap_len, k_len),
        spec_permuted_by(orig_mem, post, k_off, k_len, new_q),
        spec_permuted_by(orig_mem, post, t_off, k_len, new_q),
        has_payload ==> spec_permuted_by(orig_mem, post, p_off, k_len, new_q),
        spec_sort_frame(orig_mem, post, k_off, k_len, p_off, t_off, has_payload),
{
    reveal(spec_swap_at);
    reveal(spec_perm_in_prefix);
    reveal(spec_sort_frame);
    let q = spec_perm_swap(old_q, cur, largest);
    lemma_swap_keeps_perm(orig_mem, pre, post, k_off, k_len, old_q, cur, largest);
    lemma_swap_keeps_perm(orig_mem, pre, post, t_off, k_len, old_q, cur, largest);
    if has_payload {
        lemma_swap_keeps_perm(orig_mem, pre, post, p_off, k_len, old_q, cur, largest);
    }
    assert forall|j: int| 0 <= j < heap_len implies 0 <= #[trigger] q[j] < heap_len by {
        if j == cur {
            assert(q[j] == old_q[largest]);
        } else if j == largest {
            assert(q[j] == old_q[cur]);
        } else {
            assert(q[j] == old_q[j]);
        }
    };
    assert forall|j: int| heap_len <= j < k_len implies #[trigger] q[j] == j by {
        assert(j != cur && j != largest);
        assert(q[j] == old_q[j]);
    };
    q
}

proof fn lemma_kt_gt_seq_eq_mem(
    mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    a: int,
    b: int,
)
    requires
        0 <= k_off && 0 <= k_len && k_off + k_len <= mem.len(),
        0 <= t_off && t_off + k_len <= mem.len(),
        0 <= a < k_len && 0 <= b < k_len,
    ensures
        spec_kt_gt_seq(
            mem.subrange(k_off, k_off + k_len),
            mem.subrange(t_off, t_off + k_len),
            a,
            b,
        ) == spec_kt_lt(mem, k_off, t_off, b, a),
{
    let ks = mem.subrange(k_off, k_off + k_len);
    let ts = mem.subrange(t_off, t_off + k_len);
    assert(ks[a] == spec_at(mem, k_off, a));
    assert(ks[b] == spec_at(mem, k_off, b));
    assert(ts[a] == spec_at(mem, t_off, a));
    assert(ts[b] == spec_at(mem, t_off, b));
}

/// Opaque trace-continuation invariant for `sift_down_kpt` so `.subrange` and recursive
/// `spec_sift_down_trace` terms stay completely isolated from the heap/permutation loop context.
#[verifier::opaque]
pub open spec fn spec_sift_trace_inv(
    orig_mem: Seq<i64>,
    cur_mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    heap_len: int,
    root: int,
    cur: int,
    steps: nat,
) -> bool {
    let target = spec_sift_down_trace(
        orig_mem.subrange(k_off, k_off + k_len),
        orig_mem.subrange(t_off, t_off + k_len),
        heap_len,
        root,
    );
    let tr = spec_sift_down_trace(
        cur_mem.subrange(k_off, k_off + k_len),
        cur_mem.subrange(t_off, t_off + k_len),
        heap_len,
        cur,
    );
    &&& tr.0 == target.0
    &&& tr.1 == target.1
    &&& steps + tr.2 == target.2
}

proof fn lemma_sift_trace_inv_init(
    orig_mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    heap_len: int,
    root: int,
)
    ensures
        spec_sift_trace_inv(orig_mem, orig_mem, k_off, t_off, k_len, heap_len, root, root, 0nat),
{
    reveal(spec_sift_trace_inv);
}

#[verifier::opaque]
pub open spec fn spec_sift_trace_done(
    orig_mem: Seq<i64>,
    final_mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    heap_len: int,
    root: int,
    steps: nat,
) -> bool {
    let tr = spec_sift_down_trace(
        orig_mem.subrange(k_off, k_off + k_len),
        orig_mem.subrange(t_off, t_off + k_len),
        heap_len,
        root,
    );
    &&& final_mem.subrange(k_off, k_off + k_len) =~= tr.0
    &&& final_mem.subrange(t_off, t_off + k_len) =~= tr.1
    &&& steps == tr.2
}

proof fn lemma_sift_trace_done_elim(
    orig_mem: Seq<i64>,
    final_mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    heap_len: int,
    root: int,
    steps: nat,
)
    requires
        spec_sift_trace_done(orig_mem, final_mem, k_off, t_off, k_len, heap_len, root, steps),
    ensures ({
        let tr = spec_sift_down_trace(
            orig_mem.subrange(k_off, k_off + k_len),
            orig_mem.subrange(t_off, t_off + k_len),
            heap_len,
            root,
        );
        &&& final_mem.subrange(k_off, k_off + k_len) =~= tr.0
        &&& final_mem.subrange(t_off, t_off + k_len) =~= tr.1
        &&& steps == tr.2
    }),
{
    reveal(spec_sift_trace_done);
}

proof fn lemma_sift_trace_inv_exit(
    orig_mem: Seq<i64>,
    cur_mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    heap_len: int,
    root: int,
    cur: int,
    steps: nat,
)
    requires
        0 <= k_off && 0 <= k_len && k_off + k_len <= cur_mem.len(),
        0 <= t_off && t_off + k_len <= cur_mem.len(),
        0 <= cur < heap_len <= k_len,
        spec_sift_trace_inv(orig_mem, cur_mem, k_off, t_off, k_len, heap_len, root, cur, steps),
        2 * cur + 1 >= heap_len || (
            !spec_kt_lt(cur_mem, k_off, t_off, cur, 2 * cur + 1)
            && (2 * cur + 2 >= heap_len || !spec_kt_lt(cur_mem, k_off, t_off, cur, 2 * cur + 2))
        ),
    ensures
        spec_sift_trace_done(orig_mem, cur_mem, k_off, t_off, k_len, heap_len, root, steps + 1nat),
{
    reveal(spec_sift_trace_inv);
    reveal(spec_sift_trace_done);
    let ks = cur_mem.subrange(k_off, k_off + k_len);
    let ts = cur_mem.subrange(t_off, t_off + k_len);
    let left = 2 * cur + 1;
    if left < heap_len {
        lemma_kt_gt_seq_eq_mem(cur_mem, k_off, t_off, k_len, left, cur);
        let right = left + 1;
        if right < heap_len {
            lemma_kt_gt_seq_eq_mem(cur_mem, k_off, t_off, k_len, right, cur);
        }
    }
    assert(spec_sift_down_trace(ks, ts, heap_len, cur) == (ks, ts, 1nat));
}

proof fn lemma_sift_trace_inv_step(
    orig_mem: Seq<i64>,
    pre: Seq<i64>,
    post: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    heap_len: int,
    root: int,
    cur: int,
    largest: int,
    steps: nat,
)
    requires
        0 <= k_off && 0 <= k_len && k_off + k_len <= pre.len(),
        0 <= t_off && t_off + k_len <= pre.len(),
        post.len() == pre.len(),
        0 <= cur < heap_len <= k_len,
        2 * cur + 1 < heap_len,
        ({
            let left = 2 * cur + 1;
            let l1 = if spec_kt_lt(pre, k_off, t_off, cur, left) { left } else { cur };
            let right = left + 1;
            let chosen = if right < heap_len && spec_kt_lt(pre, k_off, t_off, l1, right) { right } else { l1 };
            largest == chosen && largest != cur
        }),
        spec_swap_at(pre, post, k_off, k_len, cur, largest),
        spec_swap_at(pre, post, t_off, k_len, cur, largest),
        spec_sift_trace_inv(orig_mem, pre, k_off, t_off, k_len, heap_len, root, cur, steps),
    ensures
        spec_sift_trace_inv(orig_mem, post, k_off, t_off, k_len, heap_len, root, largest, steps + 1nat),
{
    reveal(spec_swap_at);
    reveal(spec_sift_trace_inv);
    let left = 2 * cur + 1;
    let l1 = if spec_kt_lt(pre, k_off, t_off, cur, left) { left } else { cur };
    let right = left + 1;
    lemma_kt_gt_seq_eq_mem(pre, k_off, t_off, k_len, left, cur);
    if right < heap_len {
        lemma_kt_gt_seq_eq_mem(pre, k_off, t_off, k_len, right, l1);
    }
    lemma_subrange_after_swap(pre, post, k_off, k_len, cur, largest);
    lemma_subrange_after_swap(pre, post, t_off, k_len, cur, largest);
    let pre_ks = pre.subrange(k_off, k_off + k_len);
    let pre_ts = pre.subrange(t_off, t_off + k_len);
    let post_ks = post.subrange(k_off, k_off + k_len);
    let post_ts = post.subrange(t_off, t_off + k_len);
    assert(post_ks == pre_ks.update(cur, pre_ks[largest]).update(largest, pre_ks[cur]));
    assert(post_ts == pre_ts.update(cur, pre_ts[largest]).update(largest, pre_ts[cur]));
    let post_tr = spec_sift_down_trace(post_ks, post_ts, heap_len, largest);
    assert(spec_sift_down_trace(pre_ks, pre_ts, heap_len, cur) == (post_tr.0, post_tr.1, 1nat + post_tr.2));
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
        out.1@.len() == k_len as int,
        spec_is_perm(out.1@, k_len as int),
        spec_perm_in_prefix(out.1@, heap_len as int, k_len as int),
        spec_permuted_by(old(mem)@, final(mem)@, k_off as int, k_len as int, out.1@),
        spec_permuted_by(old(mem)@, final(mem)@, t_off as int, k_len as int, out.1@),
        has_payload ==> spec_permuted_by(old(mem)@, final(mem)@, p_off as int, k_len as int, out.1@),
        spec_sort_frame(old(mem)@, final(mem)@, k_off as int, k_len as int, p_off as int, t_off as int, has_payload),
        out.0 <= max_sift,
        spec_sift_trace_done(
            old(mem)@, final(mem)@, k_off as int, t_off as int, k_len as int,
            heap_len as int, root as int, out.0 as nat,
        ),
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
        lemma_sort_frame_refl(orig_mem, k_off as int, k_len as int, p_off as int, t_off as int, has_payload);
        lemma_perm_in_prefix_id(heap_len as int, k_len as int);
        lemma_sift_trace_inv_init(orig_mem, k_off as int, t_off as int, k_len as int, heap_len as int, root as int);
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
            q.len() == k_len as int,
            spec_is_perm(q, k_len as int),
            spec_perm_in_prefix(q, heap_len as int, k_len as int),
            spec_permuted_by(orig_mem, mem@, k_off as int, k_len as int, q),
            spec_permuted_by(orig_mem, mem@, t_off as int, k_len as int, q),
            has_payload ==> spec_permuted_by(orig_mem, mem@, p_off as int, k_len as int, q),
            spec_sort_frame(orig_mem, mem@, k_off as int, k_len as int, p_off as int, t_off as int, has_payload),
            span_rem >= 1,
            (heap_len as int) <= (cur as int + 1) * (span_rem as int),
            steps + spec_ceil_log2(span_rem as nat) + 1nat <= max_sift as nat,
            spec_sift_trace_inv(
                orig_mem, mem@, k_off as int, t_off as int, k_len as int,
                heap_len as int, root as int, cur as int, steps as nat,
            ),
        decreases heap_len - cur,
    {
        let left = 2 * cur + 1;
        if left >= heap_len {
            proof {
                assert(spec_heap_node_ok_kt(mem@, k_off as int, t_off as int, heap_len as int, cur as int));
                lemma_sift_trace_inv_exit(
                    orig_mem, mem@, k_off as int, t_off as int, k_len as int,
                    heap_len as int, root as int, cur as int, steps as nat,
                );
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
                lemma_sift_trace_inv_exit(
                    orig_mem, mem@, k_off as int, t_off as int, k_len as int,
                    heap_len as int, root as int, cur as int, steps as nat,
                );
            }
            return (steps + 1u64, Ghost(q));
        }
        let ghost pre = mem@;
        let ghost old_q = q;
        swap_kpt(mem, k_off, k_len, p_off, t_off, has_payload, cur, largest);
        let next_span: u64 = (span_rem / 2u64) + (span_rem % 2u64);
        proof {
            // 1. Update permutation witness q & opaque frame via extracted helper lemma
            q = lemma_sift_perm_and_frame_step(
                orig_mem, pre, mem@,
                k_off as int, k_len as int, p_off as int, t_off as int,
                has_payload, heap_len as int, old_q, cur as int, largest as int,
            );

            // 2. Restore heap invariant & parent invariant via extracted helper lemma
            lemma_sift_swap_restores_heap_kt(
                pre, mem@, k_off as int, t_off as int, k_len as int,
                root as int, heap_len as int, cur as int, largest as int,
            );

            // 3. Span halving bound via extracted nonlinear helper lemma
            lemma_sift_span_halve(
                heap_len as int, cur as int, largest as int, span_rem, next_span,
            );

            // 4. Exact sift-trace step linkage (opaque, isolated from loop context)
            lemma_sift_trace_inv_step(
                orig_mem, pre, mem@, k_off as int, t_off as int, k_len as int,
                heap_len as int, root as int, cur as int, largest as int, steps as nat,
            );
        }
        cur = largest;
        steps = steps + 1u64;
        span_rem = next_span;
    }
}

proof fn lemma_heapsort_extract_order(
    pre_swap: Seq<i64>,
    post_swap: Seq<i64>,
    post_sift: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    new_end: int,
    q: Seq<int>,
)
    requires
        1 <= new_end < k_len,
        spec_at(post_swap, k_off, 0) == spec_at(pre_swap, k_off, new_end),
        spec_at(post_swap, k_off, new_end) == spec_at(pre_swap, k_off, 0),
        forall|i: int| 0 <= i < k_len && i != 0 && i != new_end ==>
            #[trigger] spec_at(post_swap, k_off, i) == spec_at(pre_swap, k_off, i),
        spec_at(post_swap, t_off, 0) == spec_at(pre_swap, t_off, new_end),
        spec_at(post_swap, t_off, new_end) == spec_at(pre_swap, t_off, 0),
        forall|i: int| 0 <= i < k_len && i != 0 && i != new_end ==>
            #[trigger] spec_at(post_swap, t_off, i) == spec_at(pre_swap, t_off, i),
        forall|j: int| 0 <= j < new_end + 1 ==> #[trigger] spec_kt_le(pre_swap, k_off, t_off, j, 0),
        spec_sorted_range_kt(pre_swap, k_off, t_off, new_end + 1, k_len),
        forall|a: int, b: int| 0 <= a < new_end + 1 && new_end + 1 <= b < k_len ==>
            #[trigger] spec_kt_le(pre_swap, k_off, t_off, a, b),
        q.len() == k_len,
        forall|j: int| 0 <= j < new_end ==> 0 <= #[trigger] q[j] < new_end,
        forall|j: int| new_end <= j < k_len ==> #[trigger] q[j] == j,
        spec_permuted_by(post_swap, post_sift, k_off, k_len, q),
        spec_permuted_by(post_swap, post_sift, t_off, k_len, q),
    ensures
        spec_sorted_range_kt(post_sift, k_off, t_off, new_end, k_len),
        forall|a: int, b: int| 0 <= a < new_end && new_end <= b < k_len ==>
            #[trigger] spec_kt_le(post_sift, k_off, t_off, a, b),
{
    reveal(spec_permuted_by);
    assert(q[new_end] == new_end);
    assert(spec_at(post_sift, k_off, new_end) == spec_at(post_swap, k_off, new_end));
    assert(spec_at(post_sift, t_off, new_end) == spec_at(post_swap, t_off, new_end));
    assert(spec_at(post_swap, k_off, new_end) == spec_at(pre_swap, k_off, 0));
    assert(spec_at(post_swap, t_off, new_end) == spec_at(pre_swap, t_off, 0));

    assert forall|j: int| 0 <= j < new_end implies
        #[trigger] spec_kt_le(post_swap, k_off, t_off, j, new_end)
    by {
        if j == 0 {
            assert(spec_at(post_swap, k_off, 0) == spec_at(pre_swap, k_off, new_end));
            assert(spec_at(post_swap, t_off, 0) == spec_at(pre_swap, t_off, new_end));
            assert(spec_kt_le(pre_swap, k_off, t_off, new_end, 0));
        } else {
            assert(spec_at(post_swap, k_off, j) == spec_at(pre_swap, k_off, j));
            assert(spec_at(post_swap, t_off, j) == spec_at(pre_swap, t_off, j));
            assert(spec_kt_le(pre_swap, k_off, t_off, j, 0));
        }
    };

    assert forall|j: int| 0 <= j < new_end implies
        #[trigger] spec_kt_le(post_sift, k_off, t_off, j, new_end)
    by {
        let src = q[j];
        assert(0 <= src < new_end);
        assert(spec_at(post_sift, k_off, j) == spec_at(post_swap, k_off, src));
        assert(spec_at(post_sift, t_off, j) == spec_at(post_swap, t_off, src));
        assert(spec_kt_le(post_swap, k_off, t_off, src, new_end));
    };

    assert forall|a: int, b: int| new_end <= a < b < k_len
        implies #[trigger] spec_kt_le(post_sift, k_off, t_off, a, b)
    by {
        assert(q[a] == a && q[b] == b);
        assert(spec_at(post_sift, k_off, a) == spec_at(post_swap, k_off, a));
        assert(spec_at(post_sift, t_off, a) == spec_at(post_swap, t_off, a));
        assert(spec_at(post_sift, k_off, b) == spec_at(post_swap, k_off, b));
        assert(spec_at(post_sift, t_off, b) == spec_at(post_swap, t_off, b));
        if a == new_end {
            assert(spec_at(post_swap, k_off, b) == spec_at(pre_swap, k_off, b));
            assert(spec_at(post_swap, t_off, b) == spec_at(pre_swap, t_off, b));
            assert(spec_kt_le(pre_swap, k_off, t_off, 0, b));
        } else {
            assert(spec_at(post_swap, k_off, a) == spec_at(pre_swap, k_off, a));
            assert(spec_at(post_swap, t_off, a) == spec_at(pre_swap, t_off, a));
            assert(spec_at(post_swap, k_off, b) == spec_at(pre_swap, k_off, b));
            assert(spec_at(post_swap, t_off, b) == spec_at(pre_swap, t_off, b));
            assert(spec_kt_le(pre_swap, k_off, t_off, a, b));
        }
    };

    assert forall|a: int, b: int| 0 <= a < new_end && new_end <= b < k_len
        implies #[trigger] spec_kt_le(post_sift, k_off, t_off, a, b)
    by {
        assert(spec_kt_le(post_sift, k_off, t_off, a, new_end));
        if b > new_end {
            assert(spec_kt_le(post_sift, k_off, t_off, new_end, b));
        }
    };
}

proof fn lemma_heapsort_init_perm(
    orig_mem: Seq<i64>,
    m_tagged: Seq<i64>,
    k_off: int,
    k_len: int,
    p_off: int,
    t_off: int,
    has_payload: bool,
)
    requires
        0 <= k_len,
        0 <= k_off && k_off + k_len <= orig_mem.len(),
        0 <= t_off && t_off + k_len <= orig_mem.len(),
        !has_payload || (0 <= p_off && p_off + k_len <= orig_mem.len()),
        k_len == 0 || (k_off + k_len <= t_off) || (t_off + k_len <= k_off),
        !has_payload || k_len == 0 || (t_off + k_len <= p_off) || (p_off + k_len <= t_off),
        m_tagged.len() == orig_mem.len(),
        forall|idx: int| 0 <= idx < orig_mem.len()
            && !(t_off <= idx && idx < t_off + k_len)
            ==> m_tagged[idx] == orig_mem[idx],
    ensures
        spec_is_perm(spec_perm_id(k_len), k_len),
        spec_permuted_by(orig_mem, m_tagged, k_off, k_len, spec_perm_id(k_len)),
        spec_permuted_by(m_tagged, m_tagged, t_off, k_len, spec_perm_id(k_len)),
        has_payload ==> spec_permuted_by(orig_mem, m_tagged, p_off, k_len, spec_perm_id(k_len)),
{
    let perm = spec_perm_id(k_len);
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
    assert forall|j: int| 0 <= j < k_len implies #[trigger] spec_at(m_tagged, k_off, j) == spec_at(orig_mem, k_off, perm[j]) by {
        let idx = k_off + j;
        assert(!(t_off <= idx && idx < t_off + k_len));
    };
    if has_payload {
        assert forall|j: int| 0 <= j < k_len implies #[trigger] spec_at(m_tagged, p_off, j) == spec_at(orig_mem, p_off, perm[j]) by {
            let idx = p_off + j;
            assert(!(t_off <= idx && idx < t_off + k_len));
        };
    }
}

proof fn lemma_heapsort_finalize(
    m_tagged: Seq<i64>,
    final_mem: Seq<i64>,
    k_off: int,
    t_off: int,
    k_len: int,
    end: int,
    perm: Seq<int>,
)
    requires
        2 <= k_len,
        end == 1,
        spec_is_perm(perm, k_len),
        spec_permuted_by(m_tagged, final_mem, t_off, k_len, perm),
        forall|j: int| 0 <= j < k_len ==> #[trigger] spec_at(m_tagged, t_off, j) == j,
        spec_sorted_range_kt(final_mem, k_off, t_off, end, k_len),
        forall|a: int, b: int| 0 <= a < end && end <= b < k_len ==>
            #[trigger] spec_kt_le(final_mem, k_off, t_off, a, b),
    ensures
        forall|j: int| 0 <= j < k_len ==> #[trigger] spec_at(final_mem, t_off, j) == perm[j],
        spec_strict_sorted_kt(final_mem, k_off, t_off, k_len),
        spec_sorted_range(final_mem, k_off, 0, k_len),
{
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
    assert forall|j: int| 0 <= j < k_len implies #[trigger] spec_at(final_mem, t_off, j) == perm[j] by {
        let p = perm[j];
        assert(0 <= p < k_len);
        assert(spec_at(final_mem, t_off, j) == spec_at(m_tagged, t_off, p));
        assert(spec_at(m_tagged, t_off, p) == p);
    };
    assert(spec_sorted_range_kt(final_mem, k_off, t_off, 0, k_len)) by {
        assert forall|a: int, b: int| 0 <= a < b < k_len
            implies #[trigger] spec_kt_le(final_mem, k_off, t_off, a, b)
        by {
            if a == 0 {
                assert(0 <= 0 < end && end <= b < k_len);
            }
        };
    };
    assert(spec_strict_sorted_kt(final_mem, k_off, t_off, k_len)) by {
        assert forall|a: int, b: int| 0 <= a < b < k_len
            implies #[trigger] spec_kt_lt(final_mem, k_off, t_off, a, b)
        by {
            assert(spec_kt_le(final_mem, k_off, t_off, a, b));
            assert(spec_at(final_mem, t_off, a) == perm[a]);
            assert(spec_at(final_mem, t_off, b) == perm[b]);
            assert(perm[a] != perm[b]);
        };
    };
    assert(spec_sorted_range(final_mem, k_off, 0, k_len)) by {
        assert forall|a: int, b: int| 0 <= a < b < k_len
            implies #[trigger] spec_at(final_mem, k_off, a) <= #[trigger] spec_at(final_mem, k_off, b)
        by {
            assert(spec_kt_lt(final_mem, k_off, t_off, a, b));
        };
    };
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
        out.0 as nat == spec_heapsort_steps(old(mem)@.subrange(k_off as int, k_off as int + k_len as int)),
        out.0 as nat <= 1nat + 3nat * (k_len as nat) * (spec_ceil_log2(k_len as nat) + 1nat),
{
    let ghost orig_mem = mem@;
    let ghost orig_k = orig_mem.subrange(k_off as int, k_off as int + k_len as int);
    if k_len == 0 {
        proof {
            lemma_heapsort_init_perm(orig_mem, mem@, k_off as int, 0, p_off as int, t_off as int, has_payload);
        }
        return (1u64, Ghost(spec_perm_id(0)));
    }
    if k_len == 1 {
        mem[t_off] = 0i64;
        proof {
            lemma_heapsort_init_perm(orig_mem, mem@, k_off as int, 1, p_off as int, t_off as int, has_payload);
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
    let ghost tags0 = Seq::new(k_len as nat, |j: int| j as i64);
    let ghost target_b = spec_heapsort_build_trace(orig_k, tags0, k_len as int);
    let ghost target_e = spec_heapsort_extract_trace(target_b.0, target_b.1, k_len as int);
    let ghost mut perm: Seq<int> = spec_perm_id(k_len as int);
    proof {
        lemma_heapsort_init_perm(orig_mem, m_tagged, k_off as int, k_len as int, p_off as int, t_off as int, has_payload);
        assert(spec_ceil_log2(k_len as nat) >= 1nat);
        assert(m_tagged.subrange(k_off as int, k_off as int + k_len as int) =~= orig_k);
        assert(m_tagged.subrange(t_off as int, t_off as int + k_len as int) =~= tags0) by {
            assert forall|j: int| 0 <= j < k_len as int implies
                m_tagged.subrange(t_off as int, t_off as int + k_len as int)[j] == tags0[j]
            by {
                assert(spec_at(m_tagged, t_off as int, j) == j);
            };
        };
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
            ({
                let tr = spec_heapsort_build_trace(
                    mem@.subrange(k_off as int, k_off as int + k_len as int),
                    mem@.subrange(t_off as int, t_off as int + k_len as int),
                    i as int,
                );
                &&& tr.0 == target_b.0
                &&& tr.1 == target_b.1
                &&& total_steps as nat + tr.2 == 1nat + (k_len as nat) + target_b.2
            }),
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
            lemma_sort_frame_elim(pre_sift, mem@, k_off as int, k_len as int, p_off as int, t_off as int, has_payload);
            lemma_sift_trace_done_elim(
                pre_sift, mem@, k_off as int, t_off as int, k_len as int, k_len as int, i as int, s as nat,
            );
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
            ({
                let tr = spec_heapsort_extract_trace(
                    mem@.subrange(k_off as int, k_off as int + k_len as int),
                    mem@.subrange(t_off as int, t_off as int + k_len as int),
                    end as int,
                );
                total_steps as nat + tr.2 == 1nat + (k_len as nat) + target_b.2 + target_e.2
            }),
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
            reveal(spec_swap_at);
            lemma_sort_frame_elim(pre_swap, post_swap, k_off as int, k_len as int, p_off as int, t_off as int, has_payload);
            lemma_swap_keeps_perm(orig_mem, pre_swap, post_swap, k_off as int, k_len as int, perm_pre, 0, new_end as int);
            lemma_swap_keeps_perm(m_tagged, pre_swap, post_swap, t_off as int, k_len as int, perm_pre, 0, new_end as int);
            if has_payload {
                lemma_swap_keeps_perm(orig_mem, pre_swap, post_swap, p_off as int, k_len as int, perm_pre, 0, new_end as int);
            }
            lemma_subrange_after_swap(pre_swap, post_swap, k_off as int, k_len as int, 0, new_end as int);
            lemma_subrange_after_swap(pre_swap, post_swap, t_off as int, k_len as int, 0, new_end as int);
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
            lemma_perm_in_prefix_elim(q@, new_end as int, k_len as int);
            lemma_sort_frame_elim(post_swap, mem@, k_off as int, k_len as int, p_off as int, t_off as int, has_payload);
            lemma_sift_trace_done_elim(
                post_swap, mem@, k_off as int, t_off as int, k_len as int, new_end as int, 0, s as nat,
            );
            perm = spec_perm_compose(perm_mid, q@);
            lemma_perm_compose(orig_mem, post_swap, mem@, k_off as int, k_len as int, perm_mid, q@);
            lemma_perm_compose(m_tagged, post_swap, mem@, t_off as int, k_len as int, perm_mid, q@);
            if has_payload {
                lemma_perm_compose(orig_mem, post_swap, mem@, p_off as int, k_len as int, perm_mid, q@);
            }
            lemma_heapsort_extract_order(
                pre_swap, post_swap, mem@,
                k_off as int, t_off as int, k_len as int, new_end as int, q@,
            );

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
        lemma_heapsort_finalize(m_tagged, mem@, k_off as int, t_off as int, k_len as int, end as int, perm);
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
// Section 5b: Independent Constructive Mathematical Semantics (`spec_step_op`,
//             `spec_run_slice`, `spec_run_prog`) & Compositional Theorems
// ============================================================================

/// Strict ascending order on original indices `(orig[k_off + idx_a], idx_a) < (orig[k_off + idx_b], idx_b)`.
pub open spec fn spec_kt_orig_lt(orig: Seq<i64>, k_off: int, idx_a: int, idx_b: int) -> bool {
    spec_at(orig, k_off, idx_a) < spec_at(orig, k_off, idx_b)
    || (spec_at(orig, k_off, idx_a) == spec_at(orig, k_off, idx_b) && idx_a < idx_b)
}

/// Constructive insertion of original index `x` into a strictly `(key, orig_idx)`-sorted sequence of indices.
pub open spec fn spec_insert_sorted_perm(orig: Seq<i64>, k_off: int, sorted: Seq<int>, x: int) -> Seq<int>
    decreases sorted.len(),
{
    if sorted.len() == 0 {
        seq![x]
    } else if spec_kt_orig_lt(orig, k_off, x, sorted[0]) {
        seq![x] + sorted
    } else {
        seq![sorted[0]] + spec_insert_sorted_perm(orig, k_off, sorted.skip(1), x)
    }
}

/// Constructive canonical stable-sort permutation for `orig[k_off .. k_off + n]` (independent of heapsort!).
pub open spec fn spec_stable_sort_perm(orig: Seq<i64>, k_off: int, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        spec_insert_sorted_perm(orig, k_off, spec_stable_sort_perm(orig, k_off, n - 1), n - 1)
    }
}

proof fn lemma_insert_sorted_perm_props(orig: Seq<i64>, k_off: int, sorted: Seq<int>, x: int, bound: int)
    requires
        0 <= x < bound,
        forall|i: int| 0 <= i < sorted.len() ==> 0 <= #[trigger] sorted[i] < bound && sorted[i] != x,
        forall|i: int, j: int| 0 <= i < j < sorted.len() ==> sorted[i] != sorted[j],
        forall|a: int, b: int| 0 <= a < b < sorted.len() ==> #[trigger] spec_kt_orig_lt(orig, k_off, sorted[a], sorted[b]),
    ensures ({
        let res = spec_insert_sorted_perm(orig, k_off, sorted, x);
        &&& res.len() == sorted.len() + 1
        &&& forall|i: int| 0 <= i < res.len() ==> 0 <= #[trigger] res[i] < bound
        &&& forall|i: int| 0 <= i < res.len() ==>
                (res[i] == x || exists|k: int| 0 <= k < sorted.len() && #[trigger] sorted[k] == res[i])
        &&& forall|i: int, j: int| 0 <= i < j < res.len() ==> res[i] != res[j]
        &&& forall|a: int, b: int| 0 <= a < b < res.len() ==> #[trigger] spec_kt_orig_lt(orig, k_off, res[a], res[b])
    }),
    decreases sorted.len(),
{
    let res = spec_insert_sorted_perm(orig, k_off, sorted, x);
    if sorted.len() == 0 {
        return;
    }
    if spec_kt_orig_lt(orig, k_off, x, sorted[0]) {
        assert forall|i: int| 0 <= i < res.len() implies
            (res[i] == x || exists|k: int| 0 <= k < sorted.len() && #[trigger] sorted[k] == res[i])
        by {
            if i > 0 {
                assert(sorted[i - 1] == res[i]);
            }
        };
        assert forall|a: int, b: int| 0 <= a < b < res.len() implies #[trigger] spec_kt_orig_lt(orig, k_off, res[a], res[b]) by {
            if a == 0 {
                assert(res[0] == x);
                if b == 1 {
                    assert(res[1] == sorted[0]);
                } else {
                    assert(res[b] == sorted[b - 1]);
                    assert(spec_kt_orig_lt(orig, k_off, sorted[0], sorted[b - 1]));
                }
            } else {
                assert(res[a] == sorted[a - 1] && res[b] == sorted[b - 1]);
                assert(spec_kt_orig_lt(orig, k_off, sorted[a - 1], sorted[b - 1]));
            }
        };
    } else {
        let tail = sorted.skip(1);
        assert(forall|i: int| 0 <= i < tail.len() ==> 0 <= #[trigger] tail[i] < bound && tail[i] != x) by {
            assert forall|i: int| 0 <= i < tail.len() implies 0 <= #[trigger] tail[i] < bound && tail[i] != x by {
                assert(tail[i] == sorted[i + 1]);
            };
        };
        assert(forall|i: int, j: int| 0 <= i < j < tail.len() ==> tail[i] != tail[j]) by {
            assert forall|i: int, j: int| 0 <= i < j < tail.len() implies tail[i] != tail[j] by {
                assert(tail[i] == sorted[i + 1] && tail[j] == sorted[j + 1]);
            };
        };
        assert(forall|a: int, b: int| 0 <= a < b < tail.len() ==> #[trigger] spec_kt_orig_lt(orig, k_off, tail[a], tail[b])) by {
            assert forall|a: int, b: int| 0 <= a < b < tail.len() implies #[trigger] spec_kt_orig_lt(orig, k_off, tail[a], tail[b]) by {
                assert(tail[a] == sorted[a + 1] && tail[b] == sorted[b + 1]);
                assert(spec_kt_orig_lt(orig, k_off, sorted[a + 1], sorted[b + 1]));
            };
        };
        lemma_insert_sorted_perm_props(orig, k_off, tail, x, bound);
        let sub = spec_insert_sorted_perm(orig, k_off, tail, x);
        assert(spec_kt_orig_lt(orig, k_off, sorted[0], x)) by {
            assert(sorted[0] != x);
        };
        assert forall|i: int| 0 <= i < res.len() implies
            (res[i] == x || exists|k: int| 0 <= k < sorted.len() && #[trigger] sorted[k] == res[i])
        by {
            if i == 0 {
                assert(sorted[0] == res[0]);
            } else {
                assert(res[i] == sub[i - 1]);
                if sub[i - 1] != x {
                    let k = choose|k: int| 0 <= k < tail.len() && tail[k] == sub[i - 1];
                    assert(sorted[k + 1] == res[i]);
                }
            }
        };
        assert forall|i: int, j: int| 0 <= i < j < res.len() implies res[i] != res[j] by {
            if i == 0 {
                assert(res[0] == sorted[0] && res[j] == sub[j - 1]);
                if sub[j - 1] != x {
                    let k = choose|k: int| 0 <= k < tail.len() && tail[k] == sub[j - 1];
                    assert(tail[k] == sorted[k + 1]);
                    assert(sorted[0] != sorted[k + 1]);
                }
            } else {
                assert(res[i] == sub[i - 1] && res[j] == sub[j - 1]);
            }
        };
        assert forall|a: int, b: int| 0 <= a < b < res.len() implies #[trigger] spec_kt_orig_lt(orig, k_off, res[a], res[b]) by {
            if a == 0 {
                assert(res[0] == sorted[0] && res[b] == sub[b - 1]);
                if sub[b - 1] != x {
                    let k = choose|k: int| 0 <= k < tail.len() && tail[k] == sub[b - 1];
                    assert(tail[k] == sorted[k + 1]);
                    assert(spec_kt_orig_lt(orig, k_off, sorted[0], sorted[k + 1]));
                }
            } else {
                assert(res[a] == sub[a - 1] && res[b] == sub[b - 1]);
                assert(spec_kt_orig_lt(orig, k_off, sub[a - 1], sub[b - 1]));
            }
        };
    }
}

pub proof fn lemma_stable_sort_perm_valid(orig: Seq<i64>, k_off: int, n: int)
    requires
        0 <= n,
    ensures ({
        let p = spec_stable_sort_perm(orig, k_off, n);
        &&& spec_is_perm(p, n)
        &&& forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] spec_kt_orig_lt(orig, k_off, p[a], p[b])
    }),
    decreases n,
{
    reveal(spec_is_perm);
    if n == 0 {
        return;
    }
    lemma_stable_sort_perm_valid(orig, k_off, n - 1);
    let prev = spec_stable_sort_perm(orig, k_off, n - 1);
    lemma_insert_sorted_perm_props(orig, k_off, prev, n - 1, n);
}

proof fn lemma_insert_sorted_perm_congruence(m1: Seq<i64>, m2: Seq<i64>, k_off: int, n: int, sorted: Seq<int>, x: int)
    requires
        0 <= x < n,
        forall|i: int| 0 <= i < sorted.len() ==> 0 <= #[trigger] sorted[i] < n,
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, k_off, i) == spec_at(m2, k_off, i),
    ensures
        spec_insert_sorted_perm(m1, k_off, sorted, x) =~= spec_insert_sorted_perm(m2, k_off, sorted, x),
    decreases sorted.len(),
{
    if sorted.len() == 0 {
        return;
    }
    assert(spec_at(m1, k_off, x) == spec_at(m2, k_off, x));
    assert(spec_at(m1, k_off, sorted[0]) == spec_at(m2, k_off, sorted[0]));
    if !spec_kt_orig_lt(m1, k_off, x, sorted[0]) {
        let tail = sorted.skip(1);
        assert forall|i: int| 0 <= i < tail.len() implies 0 <= #[trigger] tail[i] < n by {
            assert(tail[i] == sorted[i + 1]);
        };
        lemma_insert_sorted_perm_congruence(m1, m2, k_off, n, tail, x);
    }
}

proof fn lemma_stable_sort_perm_congruence(m1: Seq<i64>, m2: Seq<i64>, k_off: int, n: int)
    requires
        0 <= n,
        forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m1, k_off, i) == spec_at(m2, k_off, i),
    ensures
        spec_stable_sort_perm(m1, k_off, n) =~= spec_stable_sort_perm(m2, k_off, n),
    decreases n,
{
    reveal(spec_is_perm);
    if n == 0 {
        return;
    }
    lemma_stable_sort_perm_congruence(m1, m2, k_off, n - 1);
    lemma_stable_sort_perm_valid(m1, k_off, n - 1);
    let prev = spec_stable_sort_perm(m1, k_off, n - 1);
    assert forall|i: int| 0 <= i < prev.len() implies 0 <= #[trigger] prev[i] < n by {
        assert(0 <= prev[i] < n - 1);
    };
    lemma_insert_sorted_perm_congruence(m1, m2, k_off, n, prev, n - 1);
}

/// Complete mathematical state of an IR v1 execution (arena memory, scalar registers, sticky fuel flag).
pub ghost struct V1State {
    pub mem: Seq<i64>,
    pub regs: Seq<i64>,
    pub fuel_exhausted: bool,
}

/// Recursive last-write-wins specification of `Scatter` over the first `n` indices.
pub open spec fn spec_scatter_mem(
    orig_mem: Seq<i64>,
    dr: RegionDesc,
    ir: RegionDesc,
    vr: RegionDesc,
    n: int,
) -> Seq<i64>
    decreases n,
{
    if n <= 0 {
        orig_mem
    } else {
        let prev = spec_scatter_mem(orig_mem, dr, ir, vr, n - 1);
        let i = n - 1;
        let k = orig_mem[ir.offset as int + i];
        let v = if i < vr.len as int { orig_mem[vr.offset as int + i] } else { 0i64 };
        if 0 <= k && k < dr.len as int {
            prev.update(dr.offset as int + k, v)
        } else {
            prev
        }
    }
}

proof fn lemma_scatter_mem_frame(
    orig_mem: Seq<i64>,
    dr: RegionDesc,
    ir: RegionDesc,
    vr: RegionDesc,
    n: int,
)
    requires
        0 <= n,
        dr.offset as int + dr.len as int <= orig_mem.len(),
    ensures ({
        let out = spec_scatter_mem(orig_mem, dr, ir, vr, n);
        &&& out.len() == orig_mem.len()
        &&& forall|idx: int| 0 <= idx < orig_mem.len()
            && !(dr.offset as int <= idx && idx < dr.offset as int + dr.len as int)
            ==> out[idx] == orig_mem[idx]
    }),
    decreases n,
{
    if n > 0 {
        lemma_scatter_mem_frame(orig_mem, dr, ir, vr, n - 1);
    }
}

/// Declarative stream filter specification for `Compact`: keeps `src[i]` where `i < mask.len() && mask[i] != 0`.
pub open spec fn spec_compact_filtered(src_seq: Seq<i64>, mask_seq: Seq<i64>) -> Seq<i64>
    decreases src_seq.len(),
{
    if src_seq.len() == 0 {
        Seq::empty()
    } else {
        let i = src_seq.len() - 1;
        let prev = spec_compact_filtered(src_seq.drop_last(), mask_seq);
        let keep = i < mask_seq.len() && mask_seq[i] != 0i64;
        if keep {
            prev.push(src_seq.last())
        } else {
            prev
        }
    }
}

proof fn lemma_compact_filtered_push(src_seq: Seq<i64>, mask_seq: Seq<i64>, x: i64)
    ensures ({
        let i = src_seq.len() as int;
        let keep = i < mask_seq.len() && mask_seq[i] != 0i64;
        spec_compact_filtered(src_seq.push(x), mask_seq)
            == if keep { spec_compact_filtered(src_seq, mask_seq).push(x) }
               else { spec_compact_filtered(src_seq, mask_seq) }
    }),
{
    let sp = src_seq.push(x);
    assert(sp.drop_last() =~= src_seq);
    assert(sp.last() == x);
}

/// Constructive memory output of stable `SortBy` using `spec_stable_sort_perm`.
pub open spec fn spec_sortby_mem(
    orig_mem: Seq<i64>,
    kr: RegionDesc,
    pr: RegionDesc,
    tr: RegionDesc,
    has_payload: bool,
) -> Seq<i64> {
    let n = kr.len as int;
    let p = spec_stable_sort_perm(orig_mem, kr.offset as int, n);
    Seq::new(
        orig_mem.len(),
        |idx: int|
            if kr.offset as int <= idx && idx < kr.offset as int + n {
                spec_at(orig_mem, kr.offset as int, p[idx - kr.offset as int])
            } else if tr.offset as int <= idx && idx < tr.offset as int + n {
                p[idx - tr.offset as int] as i64
            } else if has_payload && pr.offset as int <= idx && idx < pr.offset as int + n {
                spec_at(orig_mem, pr.offset as int, p[idx - pr.offset as int])
            } else {
                orig_mem[idx]
            },
    )
}

/// Independent constructive mathematical semantics for every non-control `OpV1` opcode (all 18 primitives).
/// All bulk/in-place operators (`MapUn`, `MapBin`, `MapSelect`, `Scan`, `SortBy`, etc.) reference the pre-operation `st.mem`.
pub open spec fn spec_step_op(op: OpV1, regions: Seq<RegionDesc>, st: V1State) -> V1State {
    match op {
        OpV1::SetConst { dst, val } =>
            V1State { mem: st.mem, regs: st.regs.update(dst as int, val), fuel_exhausted: st.fuel_exhausted },
        OpV1::SetUn { dst, op: uop, src } =>
            V1State {
                mem: st.mem,
                regs: st.regs.update(dst as int, spec_eval_un(uop, spec_reg_get(st.regs, src))),
                fuel_exhausted: st.fuel_exhausted,
            },
        OpV1::SetBin { dst, op: bop, a, b } =>
            V1State {
                mem: st.mem,
                regs: st.regs.update(dst as int, spec_eval_bin(bop, spec_reg_get(st.regs, a), spec_reg_get(st.regs, b))),
                fuel_exhausted: st.fuel_exhausted,
            },
        OpV1::SetBinImm { dst, op: bop, a, imm } =>
            V1State {
                mem: st.mem,
                regs: st.regs.update(dst as int, spec_eval_bin(bop, spec_reg_get(st.regs, a), imm)),
                fuel_exhausted: st.fuel_exhausted,
            },
        OpV1::SetSelect { dst, cond, t, f } =>
            V1State {
                mem: st.mem,
                regs: st.regs.update(
                    dst as int,
                    if spec_reg_get(st.regs, cond) != 0i64 { spec_reg_get(st.regs, t) } else { spec_reg_get(st.regs, f) },
                ),
                fuel_exhausted: st.fuel_exhausted,
            },
        OpV1::SetRegionLen { dst, region } =>
            V1State {
                mem: st.mem,
                regs: st.regs.update(dst as int, regions[region as int].len as i64),
                fuel_exhausted: st.fuel_exhausted,
            },
        OpV1::Load { dst, region, idx_reg } => {
            let rd = regions[region as int];
            let idx_i = spec_reg_get(st.regs, idx_reg);
            let v = if 0 <= idx_i as int && (idx_i as int) < rd.len as int {
                st.mem[rd.offset as int + idx_i as int]
            } else {
                0i64
            };
            V1State { mem: st.mem, regs: st.regs.update(dst as int, v), fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Store { region, idx_reg, val_reg } => {
            let rd = regions[region as int];
            let idx_i = spec_reg_get(st.regs, idx_reg);
            let val = spec_reg_get(st.regs, val_reg);
            let new_mem = if 0 <= idx_i as int && (idx_i as int) < rd.len as int {
                st.mem.update(rd.offset as int + idx_i as int, val)
            } else {
                st.mem
            };
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Swap { region, idx_a_reg, idx_b_reg } => {
            let rd = regions[region as int];
            let ia = spec_reg_get(st.regs, idx_a_reg);
            let ib = spec_reg_get(st.regs, idx_b_reg);
            let new_mem = if 0 <= ia as int && 0 <= ib as int
                && (ia as int) < rd.len as int && (ib as int) < rd.len as int
            {
                let va = st.mem[rd.offset as int + ia as int];
                let vb = st.mem[rd.offset as int + ib as int];
                st.mem.update(rd.offset as int + ia as int, vb).update(rd.offset as int + ib as int, va)
            } else {
                st.mem
            };
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Fill { dst, val_reg } => {
            let rd = regions[dst as int];
            let val = spec_reg_get(st.regs, val_reg);
            let new_mem = Seq::new(
                st.mem.len(),
                |idx: int|
                    if rd.offset as int <= idx && idx < rd.offset as int + rd.len as int {
                        val
                    } else {
                        st.mem[idx]
                    },
            );
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::MapUn { dst, src, op: uop } => {
            let dr = regions[dst as int];
            let sr = regions[src as int];
            let new_mem = Seq::new(
                st.mem.len(),
                |idx: int|
                    if dr.offset as int <= idx && idx < dr.offset as int + dr.len as int {
                        let k = idx - dr.offset as int;
                        let v = if k < sr.len as int { st.mem[sr.offset as int + k] } else { 0i64 };
                        spec_eval_un(uop, v)
                    } else {
                        st.mem[idx]
                    },
            );
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::MapBin { dst, a, b, op: bop } => {
            let dr = regions[dst as int];
            let ar = regions[a as int];
            let br = regions[b as int];
            let new_mem = Seq::new(
                st.mem.len(),
                |idx: int|
                    if dr.offset as int <= idx && idx < dr.offset as int + dr.len as int {
                        let k = idx - dr.offset as int;
                        let va = if k < ar.len as int { st.mem[ar.offset as int + k] } else { 0i64 };
                        let vb = if k < br.len as int { st.mem[br.offset as int + k] } else { 0i64 };
                        spec_eval_bin(bop, va, vb)
                    } else {
                        st.mem[idx]
                    },
            );
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::MapSelect { dst, cond, t, f } => {
            let dr = regions[dst as int];
            let cr = regions[cond as int];
            let tr = regions[t as int];
            let fr = regions[f as int];
            let new_mem = Seq::new(
                st.mem.len(),
                |idx: int|
                    if dr.offset as int <= idx && idx < dr.offset as int + dr.len as int {
                        let k = idx - dr.offset as int;
                        let vc = if k < cr.len as int { st.mem[cr.offset as int + k] } else { 0i64 };
                        let vt = if k < tr.len as int { st.mem[tr.offset as int + k] } else { 0i64 };
                        let vf = if k < fr.len as int { st.mem[fr.offset as int + k] } else { 0i64 };
                        spec_select_i64(vc, vt, vf)
                    } else {
                        st.mem[idx]
                    },
            );
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Reduce { dst_reg, src, op: rop } => {
            let v = spec_fold(rop, spec_region_seq(regions, st.mem, src as int));
            V1State { mem: st.mem, regs: st.regs.update(dst_reg as int, v), fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Scan { dst, src, op: rop, inclusive, reverse } => {
            let dr = regions[dst as int];
            let src_seq = spec_region_seq(regions, st.mem, src as int);
            let new_mem = Seq::new(
                st.mem.len(),
                |idx: int|
                    if dr.offset as int <= idx && idx < dr.offset as int + dr.len as int {
                        spec_scan_elem_result(src_seq, dr.len as int, rop, inclusive, reverse, idx - dr.offset as int)
                    } else {
                        st.mem[idx]
                    },
            );
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Gather { dst, table, idx } => {
            let dr = regions[dst as int];
            let tr = regions[table as int];
            let ir = regions[idx as int];
            let new_mem = Seq::new(
                st.mem.len(),
                |p: int|
                    if dr.offset as int <= p && p < dr.offset as int + dr.len as int {
                        let k = p - dr.offset as int;
                        if k < ir.len as int {
                            let ti = st.mem[ir.offset as int + k];
                            if 0 <= ti as int && (ti as int) < tr.len as int {
                                st.mem[tr.offset as int + ti as int]
                            } else {
                                0i64
                            }
                        } else {
                            0i64
                        }
                    } else {
                        st.mem[p]
                    },
            );
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Scatter { dst, idx, val } => {
            let dr = regions[dst as int];
            let ir = regions[idx as int];
            let vr = regions[val as int];
            let new_mem = spec_scatter_mem(st.mem, dr, ir, vr, ir.len as int);
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::Compact { dst, dst_len_reg, src, mask } => {
            let dr = regions[dst as int];
            let filtered = spec_compact_filtered(
                spec_region_seq(regions, st.mem, src as int),
                spec_region_seq(regions, st.mem, mask as int),
            );
            let out_n: int = if filtered.len() <= dr.len as int { filtered.len() as int } else { dr.len as int };
            let new_mem = Seq::new(
                st.mem.len(),
                |idx: int|
                    if dr.offset as int <= idx && idx < dr.offset as int + out_n {
                        filtered[idx - dr.offset as int]
                    } else {
                        st.mem[idx]
                    },
            );
            V1State {
                mem: new_mem,
                regs: st.regs.update(dst_len_reg as int, out_n as i64),
                fuel_exhausted: st.fuel_exhausted,
            }
        }
        OpV1::SortBy { key, payload, has_payload, tag } => {
            let kr = regions[key as int];
            let pr = regions[payload as int];
            let tr = regions[tag as int];
            let new_mem = spec_sortby_mem(st.mem, kr, pr, tr, has_payload);
            V1State { mem: new_mem, regs: st.regs, fuel_exhausted: st.fuel_exhausted }
        }
        OpV1::If { .. } | OpV1::Repeat { .. } => st,
    }
}

/// Fuel-bounded mathematical semantics of `Repeat` with explicit sticky `fuel_exhausted` flag.
pub open spec fn spec_run_repeat(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    b_start: int,
    b_end: int,
    cond_reg: u8,
    fuel: nat,
) -> V1State
    decreases b_end - b_start, fuel + 1nat,
{
    if spec_reg_get(st.regs, cond_reg) == 0i64 {
        st
    } else if fuel == 0nat {
        V1State { mem: st.mem, regs: st.regs, fuel_exhausted: true }
    } else {
        let st1 = spec_run_slice(prog, regions, st, b_start, b_end);
        spec_run_repeat(prog, regions, st1, b_start, b_end, cond_reg, (fuel - 1nat) as nat)
    }
}

/// Whole-slice constructive mathematical semantics covering all 21 `OpV1` opcodes (including nested `If` and `Repeat`).
pub open spec fn spec_run_slice(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    start: int,
    end: int,
) -> V1State
    decreases end - start, 0nat,
{
    if start < 0 || start >= end || end > prog.len() {
        st
    } else {
        let op = prog[start];
        match op {
            OpV1::If { cond_reg, then_len, else_len } => {
                let t_start = start + 1;
                let t_end = t_start + then_len as int;
                let e_end = t_end + else_len as int;
                if e_end <= end {
                    let st1 = if spec_reg_get(st.regs, cond_reg) != 0i64 {
                        spec_run_slice(prog, regions, st, t_start, t_end)
                    } else {
                        spec_run_slice(prog, regions, st, t_end, e_end)
                    };
                    spec_run_slice(prog, regions, st1, e_end, end)
                } else {
                    st
                }
            }
            OpV1::Repeat { fuel, cond_reg, body_len } => {
                let b_start = start + 1;
                let b_end = b_start + body_len as int;
                if b_end <= end {
                    let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
                    spec_run_slice(prog, regions, st1, b_end, end)
                } else {
                    st
                }
            }
            _ => {
                let st1 = spec_step_op(op, regions, st);
                spec_run_slice(prog, regions, st1, start + 1, end)
            }
        }
    }
}

/// Whole-program mathematical semantics of IR v1.
pub open spec fn spec_run_prog(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
) -> V1State {
    spec_run_slice(prog, regions, st, 0, prog.len() as int)
}

/// Exact single-op executed event count across ALL 21 `OpV1` variants (exhaustive, zero wildcard):
/// equals `spec_op_single_work` for every fixed-work leaf op and exact `spec_heapsort_steps` for `SortBy`.
pub open spec fn spec_op_exec_steps(op: OpV1, regions: Seq<RegionDesc>, st: V1State) -> nat {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => spec_op_single_work(op, regions),
        OpV1::SortBy { key, .. } =>
            if (key as int) < MAX_REGIONS {
                spec_heapsort_steps(spec_region_seq(regions, st.mem, key as int))
            } else {
                1nat
            },
    }
}

proof fn lemma_op_exec_steps_le_work(op: OpV1, regions: Seq<RegionDesc>, st: V1State)
    requires
        spec_regions_wf(regions, st.mem.len() as int),
    ensures
        spec_op_exec_steps(op, regions, st) <= spec_op_single_work(op, regions),
{
    match op {
        OpV1::SortBy { key, .. } => {
            if (key as int) < MAX_REGIONS {
                let kseq = spec_region_seq(regions, st.mem, key as int);
                lemma_heapsort_steps_le_work(kseq);
                assert(kseq.len() == regions[key as int].len);
            }
        }
        _ => {}
    }
}

proof fn lemma_op_exec_steps_reads_only(
    op: OpV1,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
)
    requires
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        spec_op_wf_indices(op),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, spec_op_reads_mask(op)),
    ensures
        spec_op_exec_steps(op, regions, s1) == spec_op_exec_steps(op, regions, s2),
{
    match op {
        OpV1::SortBy { key, payload, has_payload, tag } => {
            if has_payload {
                lemma_region_bit_in_or3(key, payload, tag);
            } else {
                lemma_region_bit_in_or2(key, tag);
            }
            assert(spec_region_seq(regions, s1.mem, key as int) =~= spec_region_seq(regions, s2.mem, key as int)) by {
                assert forall|i: int| 0 <= i < regions[key as int].len as int implies
                    spec_region_seq(regions, s1.mem, key as int)[i]
                        == spec_region_seq(regions, s2.mem, key as int)[i]
                by {
                    assert(spec_region_elem(regions, s1.mem, key as int, i)
                        == spec_region_elem(regions, s2.mem, key as int, i));
                };
            };
        }
        _ => {}
    }
}

/// Independent exact execution-charge specification for `Repeat` (counts exact executed iterations `<= fuel`).
pub open spec fn spec_run_repeat_steps(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    b_start: int,
    b_end: int,
    cond_reg: u8,
    fuel: nat,
) -> nat
    decreases b_end - b_start, fuel + 1nat,
{
    if spec_reg_get(st.regs, cond_reg) == 0i64 || fuel == 0nat {
        0nat
    } else {
        let s_body = spec_run_slice_steps(prog, regions, st, b_start, b_end);
        let st1 = spec_run_slice(prog, regions, st, b_start, b_end);
        1nat + s_body + spec_run_repeat_steps(prog, regions, st1, b_start, b_end, cond_reg, (fuel - 1nat) as nat)
    }
}

/// Independent exact execution-charge specification for a structured slice (taken `If` branch,
/// exact `Repeat` iterations, and exact `spec_op_exec_steps` per executed leaf op).
pub open spec fn spec_run_slice_steps(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    start: int,
    end: int,
) -> nat
    decreases end - start, 0nat,
{
    if start < 0 || start >= end || end > prog.len() {
        0nat
    } else {
        let op = prog[start];
        match op {
            OpV1::If { cond_reg, then_len, else_len } => {
                let t_start = start + 1;
                let t_end = t_start + then_len as int;
                let e_end = t_end + else_len as int;
                if e_end <= end {
                    let s_br = if spec_reg_get(st.regs, cond_reg) != 0i64 {
                        spec_run_slice_steps(prog, regions, st, t_start, t_end)
                    } else {
                        spec_run_slice_steps(prog, regions, st, t_end, e_end)
                    };
                    let st1 = if spec_reg_get(st.regs, cond_reg) != 0i64 {
                        spec_run_slice(prog, regions, st, t_start, t_end)
                    } else {
                        spec_run_slice(prog, regions, st, t_end, e_end)
                    };
                    1nat + s_br + spec_run_slice_steps(prog, regions, st1, e_end, end)
                } else {
                    0nat
                }
            }
            OpV1::Repeat { fuel, cond_reg, body_len } => {
                let b_start = start + 1;
                let b_end = b_start + body_len as int;
                if b_end <= end {
                    let s_loop = spec_run_repeat_steps(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
                    let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
                    1nat + s_loop + spec_run_slice_steps(prog, regions, st1, b_end, end)
                } else {
                    0nat
                }
            }
            _ => {
                let st1 = spec_step_op(op, regions, st);
                spec_op_exec_steps(op, regions, st) + spec_run_slice_steps(prog, regions, st1, start + 1, end)
            }
        }
    }
}

/// Independent whole-program exact execution-charge specification.
pub open spec fn spec_run_prog_steps(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
) -> nat {
    spec_run_slice_steps(prog, regions, st, 0, prog.len() as int)
}

/// Exact sequential additivity of independent execution steps at any structured boundary `b`.
pub proof fn lemma_run_slice_steps_seq_compose(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    a: int,
    b: int,
    c: int,
)
    requires
        0 <= a <= b <= c <= prog.len(),
        spec_slice_wf(prog, a, b),
        spec_slice_wf(prog, b, c),
    ensures
        spec_run_slice_steps(prog, regions, st, a, c)
            == spec_run_slice_steps(prog, regions, st, a, b)
                + spec_run_slice_steps(prog, regions, spec_run_slice(prog, regions, st, a, b), b, c),
    decreases b - a,
{
    if a == b {
        return;
    }
    let op = prog[a];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = a + 1;
            let t_end = t_start + then_len as int;
            let e_end = t_end + else_len as int;
            let st1 = if spec_reg_get(st.regs, cond_reg) != 0i64 {
                spec_run_slice(prog, regions, st, t_start, t_end)
            } else {
                spec_run_slice(prog, regions, st, t_end, e_end)
            };
            lemma_run_slice_steps_seq_compose(prog, regions, st1, e_end, b, c);
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = a + 1;
            let b_end = b_start + body_len as int;
            let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            lemma_run_slice_steps_seq_compose(prog, regions, st1, b_end, b, c);
        }
        _ => {
            let st1 = spec_step_op(op, regions, st);
            lemma_run_slice_steps_seq_compose(prog, regions, st1, a + 1, b, c);
        }
    }
}

proof fn lemma_run_repeat_steps_le_work(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    b_start: int,
    b_end: int,
    cond_reg: u8,
    fuel: nat,
)
    requires
        0 <= b_start <= b_end <= prog.len(),
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_slice_wf(prog, b_start, b_end),
        spec_slice_wf_regions(prog, regions, b_start, b_end),
    ensures
        spec_run_repeat_steps(prog, regions, st, b_start, b_end, cond_reg, fuel)
            <= fuel * (1nat + spec_slice_work(prog, regions, b_start, b_end)),
    decreases b_end - b_start, fuel + 1nat,
{
    if spec_reg_get(st.regs, cond_reg) == 0i64 || fuel == 0nat {
    } else {
        let wb = spec_slice_work(prog, regions, b_start, b_end);
        lemma_run_slice_steps_le_work(prog, regions, st, b_start, b_end);
        lemma_run_slice_regs_frame(prog, regions, st, b_start, b_end);
        let st1 = spec_run_slice(prog, regions, st, b_start, b_end);
        lemma_run_repeat_steps_le_work(prog, regions, st1, b_start, b_end, cond_reg, (fuel - 1nat) as nat);
        assert(fuel * (1nat + wb) == (1nat + wb) + ((fuel - 1nat) as nat) * (1nat + wb)) by (nonlinear_arith)
            requires fuel >= 1nat;
    }
}

/// Independent execution steps never exceed the static `AdmissionBound` (`spec_slice_work`).
pub proof fn lemma_run_slice_steps_le_work(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    start: int,
    end: int,
)
    requires
        0 <= start <= end <= prog.len(),
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_slice_wf(prog, start, end),
        spec_slice_wf_regions(prog, regions, start, end),
    ensures
        spec_run_slice_steps(prog, regions, st, start, end) <= spec_slice_work(prog, regions, start, end),
    decreases end - start, 0nat,
{
    if start == end {
        return;
    }
    let op = prog[start];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as int;
            let e_end = t_end + else_len as int;
            if spec_reg_get(st.regs, cond_reg) != 0i64 {
                lemma_run_slice_steps_le_work(prog, regions, st, t_start, t_end);
                lemma_run_slice_regs_frame(prog, regions, st, t_start, t_end);
                let st1 = spec_run_slice(prog, regions, st, t_start, t_end);
                lemma_run_slice_steps_le_work(prog, regions, st1, e_end, end);
            } else {
                lemma_run_slice_steps_le_work(prog, regions, st, t_end, e_end);
                lemma_run_slice_regs_frame(prog, regions, st, t_end, e_end);
                let st1 = spec_run_slice(prog, regions, st, t_end, e_end);
                lemma_run_slice_steps_le_work(prog, regions, st1, e_end, end);
            }
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as int;
            lemma_run_repeat_steps_le_work(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            lemma_run_repeat_regs_frame(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            lemma_run_slice_steps_le_work(prog, regions, st1, b_end, end);
        }
        _ => {
            lemma_op_exec_steps_le_work(op, regions, st);
            lemma_step_op_preserves_wf_and_frame(op, regions, st);
            let st1 = spec_step_op(op, regions, st);
            lemma_run_slice_steps_le_work(prog, regions, st1, start + 1, end);
        }
    }
}

pub proof fn lemma_run_prog_steps_le_work(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    requires
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_slice_wf(prog, 0, prog.len() as int),
        spec_slice_wf_regions(prog, regions, 0, prog.len() as int),
    ensures
        spec_run_prog_steps(prog, regions, st) <= spec_slice_work(prog, regions, 0, prog.len() as int),
{
    lemma_run_slice_steps_le_work(prog, regions, st, 0, prog.len() as int);
}

proof fn lemma_step_op_fuel_or(
    op: OpV1,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    ensures ({
        let st_clean = V1State { mem: st.mem, regs: st.regs, fuel_exhausted: false };
        let fin = spec_step_op(op, regions, st);
        let fin_clean = spec_step_op(op, regions, st_clean);
        &&& fin.mem == fin_clean.mem
        &&& fin.regs == fin_clean.regs
        &&& fin.fuel_exhausted == (st.fuel_exhausted || fin_clean.fuel_exhausted)
        &&& !fin_clean.fuel_exhausted
    }),
{
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => {}
    }
}

proof fn lemma_run_repeat_fuel_or(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    b_start: int,
    b_end: int,
    cond_reg: u8,
    fuel: nat,
)
    requires
        0 <= b_start <= b_end <= prog.len(),
    ensures ({
        let st_clean = V1State { mem: st.mem, regs: st.regs, fuel_exhausted: false };
        let fin = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel);
        let fin_clean = spec_run_repeat(prog, regions, st_clean, b_start, b_end, cond_reg, fuel);
        &&& fin.mem == fin_clean.mem
        &&& fin.regs == fin_clean.regs
        &&& fin.fuel_exhausted == (st.fuel_exhausted || fin_clean.fuel_exhausted)
        &&& spec_run_repeat_steps(prog, regions, st, b_start, b_end, cond_reg, fuel)
            == spec_run_repeat_steps(prog, regions, st_clean, b_start, b_end, cond_reg, fuel)
    }),
    decreases b_end - b_start, fuel + 1nat,
{
    let st_clean = V1State { mem: st.mem, regs: st.regs, fuel_exhausted: false };
    if spec_reg_get(st.regs, cond_reg) == 0i64 || fuel == 0nat {
    } else {
        lemma_run_slice_fuel_or(prog, regions, st, b_start, b_end);
        let st1 = spec_run_slice(prog, regions, st, b_start, b_end);
        let st1_c = spec_run_slice(prog, regions, st_clean, b_start, b_end);
        lemma_run_repeat_fuel_or(prog, regions, st1, b_start, b_end, cond_reg, (fuel - 1nat) as nat);
        lemma_run_repeat_fuel_or(prog, regions, st1_c, b_start, b_end, cond_reg, (fuel - 1nat) as nat);
        assert(V1State { mem: st1.mem, regs: st1.regs, fuel_exhausted: false }
            == V1State { mem: st1_c.mem, regs: st1_c.regs, fuel_exhausted: false });
    }
}

/// Incoming `fuel_exhausted` combines strictly by logical OR across any slice, while `mem`, `regs`,
/// and exact step counts are completely independent of the incoming `fuel_exhausted` bit.
pub proof fn lemma_run_slice_fuel_or(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    start: int,
    end: int,
)
    requires
        0 <= start <= end <= prog.len(),
    ensures ({
        let st_clean = V1State { mem: st.mem, regs: st.regs, fuel_exhausted: false };
        let fin = spec_run_slice(prog, regions, st, start, end);
        let fin_clean = spec_run_slice(prog, regions, st_clean, start, end);
        &&& fin.mem == fin_clean.mem
        &&& fin.regs == fin_clean.regs
        &&& fin.fuel_exhausted == (st.fuel_exhausted || fin_clean.fuel_exhausted)
        &&& spec_run_slice_steps(prog, regions, st, start, end)
            == spec_run_slice_steps(prog, regions, st_clean, start, end)
    }),
    decreases end - start, 0nat,
{
    let st_clean = V1State { mem: st.mem, regs: st.regs, fuel_exhausted: false };
    if start == end {
        return;
    }
    let op = prog[start];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as int;
            let e_end = t_end + else_len as int;
            if e_end <= end {
                let (st1, st1_c) = if spec_reg_get(st.regs, cond_reg) != 0i64 {
                    lemma_run_slice_fuel_or(prog, regions, st, t_start, t_end);
                    (
                        spec_run_slice(prog, regions, st, t_start, t_end),
                        spec_run_slice(prog, regions, st_clean, t_start, t_end),
                    )
                } else {
                    lemma_run_slice_fuel_or(prog, regions, st, t_end, e_end);
                    (
                        spec_run_slice(prog, regions, st, t_end, e_end),
                        spec_run_slice(prog, regions, st_clean, t_end, e_end),
                    )
                };
                lemma_run_slice_fuel_or(prog, regions, st1, e_end, end);
                lemma_run_slice_fuel_or(prog, regions, st1_c, e_end, end);
                assert(V1State { mem: st1.mem, regs: st1.regs, fuel_exhausted: false }
                    == V1State { mem: st1_c.mem, regs: st1_c.regs, fuel_exhausted: false });
            }
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as int;
            if b_end <= end {
                lemma_run_repeat_fuel_or(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
                let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
                let st1_c = spec_run_repeat(prog, regions, st_clean, b_start, b_end, cond_reg, fuel as nat);
                lemma_run_slice_fuel_or(prog, regions, st1, b_end, end);
                lemma_run_slice_fuel_or(prog, regions, st1_c, b_end, end);
                assert(V1State { mem: st1.mem, regs: st1.regs, fuel_exhausted: false }
                    == V1State { mem: st1_c.mem, regs: st1_c.regs, fuel_exhausted: false });
            }
        }
        _ => {
            lemma_step_op_fuel_or(op, regions, st);
            let st1 = spec_step_op(op, regions, st);
            let st1_c = spec_step_op(op, regions, st_clean);
            lemma_run_slice_fuel_or(prog, regions, st1, start + 1, end);
            lemma_run_slice_fuel_or(prog, regions, st1_c, start + 1, end);
            assert(V1State { mem: st1.mem, regs: st1.regs, fuel_exhausted: false }
                == V1State { mem: st1_c.mem, regs: st1_c.regs, fuel_exhausted: false });
        }
    }
}

/// Whole-program incoming `fuel_exhausted` OR-composition theorem.
pub proof fn lemma_run_prog_fuel_or(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    ensures ({
        let st_clean = V1State { mem: st.mem, regs: st.regs, fuel_exhausted: false };
        let fin = spec_run_prog(prog, regions, st);
        let fin_clean = spec_run_prog(prog, regions, st_clean);
        &&& fin.mem == fin_clean.mem
        &&& fin.regs == fin_clean.regs
        &&& fin.fuel_exhausted == (st.fuel_exhausted || fin_clean.fuel_exhausted)
        &&& spec_run_prog_steps(prog, regions, st) == spec_run_prog_steps(prog, regions, st_clean)
    }),
{
    lemma_run_slice_fuel_or(prog, regions, st, 0, prog.len() as int);
}

/// Corollary: `fuel_exhausted` is sticky/monotonic across whole-program execution.
pub proof fn lemma_run_prog_fuel_monotone(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    requires
        st.fuel_exhausted,
    ensures
        spec_run_prog(prog, regions, st).fuel_exhausted,
{
    lemma_run_prog_fuel_or(prog, regions, st);
}

/// Sequential well-formedness composition at any structured statement boundary `b`.
pub proof fn lemma_slice_wf_concat(prog: Seq<OpV1>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= prog.len(),
        spec_slice_wf(prog, a, b),
        spec_slice_wf(prog, b, c),
    ensures
        spec_slice_wf(prog, a, c),
    decreases b - a,
{
    if a == b {
        return;
    }
    let op = prog[a];
    match op {
        OpV1::If { then_len, else_len, .. } => {
            let e_end = a + 1 + then_len as int + else_len as int;
            lemma_slice_wf_concat(prog, e_end, b, c);
        }
        OpV1::Repeat { body_len, .. } => {
            let b_end = a + 1 + body_len as int;
            lemma_slice_wf_concat(prog, b_end, b, c);
        }
        _ => {
            lemma_slice_wf_concat(prog, a + 1, b, c);
        }
    }
}

/// Sequential composition theorem: running `[a..c)` equals running `[a..b)` followed by `[b..c)`
/// at any structured statement boundary `b`.
pub proof fn lemma_run_slice_seq_compose(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    a: int,
    b: int,
    c: int,
)
    requires
        0 <= a <= b <= c <= prog.len(),
        spec_slice_wf(prog, a, b),
        spec_slice_wf(prog, b, c),
    ensures
        spec_run_slice(prog, regions, st, a, c)
            == spec_run_slice(prog, regions, spec_run_slice(prog, regions, st, a, b), b, c),
    decreases b - a,
{
    if a == b {
        return;
    }
    let op = prog[a];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = a + 1;
            let t_end = t_start + then_len as int;
            let e_end = t_end + else_len as int;
            let st1 = if spec_reg_get(st.regs, cond_reg) != 0i64 {
                spec_run_slice(prog, regions, st, t_start, t_end)
            } else {
                spec_run_slice(prog, regions, st, t_end, e_end)
            };
            lemma_run_slice_seq_compose(prog, regions, st1, e_end, b, c);
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = a + 1;
            let b_end = b_start + body_len as int;
            let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            lemma_run_slice_seq_compose(prog, regions, st1, b_end, b, c);
        }
        _ => {
            let st1 = spec_step_op(op, regions, st);
            lemma_run_slice_seq_compose(prog, regions, st1, a + 1, b, c);
        }
    }
}

/// Determinism theorem (SEM-2): identical certified inputs always yield identical whole-program outputs.
pub proof fn lemma_run_prog_deterministic(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st1: V1State,
    st2: V1State,
)
    requires
        st1.mem =~= st2.mem,
        st1.regs =~= st2.regs,
        st1.fuel_exhausted == st2.fuel_exhausted,
    ensures
        spec_run_prog(prog, regions, st1) == spec_run_prog(prog, regions, st2),
{
    assert(st1 == st2);
}

/// Peephole link: `simplify_scalar_op` preserves full whole-state `spec_step_op` semantics.
pub proof fn lemma_simplify_scalar_op_step_equiv(
    op: OpV1,
    out: OpV1,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    requires
        st.regs.len() == MAX_REGS,
        forall|regs: Seq<i64>| regs.len() == MAX_REGS ==>
            spec_eval_scalar_op(out, regs) == spec_eval_scalar_op(op, regs),
        spec_eval_scalar_op(op, st.regs).is_some() || out == op,
    ensures
        spec_step_op(out, regions, st) == spec_step_op(op, regions, st),
{
    if out == op {
        return;
    }
    assert(spec_eval_scalar_op(out, st.regs) == spec_eval_scalar_op(op, st.regs));
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. } => {
            match out {
                OpV1::SetConst { .. }
                | OpV1::SetUn { .. }
                | OpV1::SetBin { .. }
                | OpV1::SetBinImm { .. }
                | OpV1::SetSelect { .. } => {}
                _ => { assert(false); }
            }
        }
        _ => { assert(false); }
    }
}

/// Memory agreement predicate on every region whose bit is set in `mask`.
pub open spec fn spec_mem_agree_on_mask(
    regions: Seq<RegionDesc>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    mask: u16,
) -> bool {
    &&& m1.len() == m2.len()
    &&& forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (mask & spec_region_bit(r as u8)) != 0u16
        && 0 <= k < regions[r].len as int
        ==> #[trigger] spec_region_elem(regions, m1, r, k)
            == spec_region_elem(regions, m2, r, k)
}

proof fn lemma_mem_agree_weaken(
    regions: Seq<RegionDesc>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    m_small: u16,
    m_big: u16,
)
    requires
        spec_mem_agree_on_mask(regions, m1, m2, m_big),
        (m_small & (!m_big)) == 0u16,
    ensures
        spec_mem_agree_on_mask(regions, m1, m2, m_small),
{
    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && (m_small & spec_region_bit(r as u8)) != 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, m1, r, k)
            == spec_region_elem(regions, m2, r, k)
    by {
        let bit = spec_region_bit(r as u8);
        assert((m_big & bit) != 0u16) by (bit_vector)
            requires (m_small & (!m_big)) == 0u16, (m_small & bit) != 0u16;
    };
}

proof fn lemma_step_op_preserves_wf_and_frame(
    op: OpV1,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    requires
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions),
        !matches!(op, OpV1::If { .. } | OpV1::Repeat { .. }),
    ensures ({
        let st1 = spec_step_op(op, regions, st);
        &&& st1.mem.len() == st.mem.len()
        &&& st1.regs.len() == MAX_REGS
        &&& st1.fuel_exhausted == st.fuel_exhausted
        &&& spec_arena_frame(regions, st.mem, st1.mem, spec_op_writes_mask(op))
        &&& spec_unmasked_preserved(regions, st.mem, st1.mem, spec_op_writes_mask(op))
        &&& spec_regs_frame(st.regs, st1.regs, spec_op_reg_writes_mask(op))
    }),
{
    let st1 = spec_step_op(op, regions, st);
    match op {
        OpV1::SetConst { dst, .. }
        | OpV1::SetUn { dst, .. }
        | OpV1::SetBin { dst, .. }
        | OpV1::SetBinImm { dst, .. }
        | OpV1::SetSelect { dst, .. }
        | OpV1::SetRegionLen { dst, .. }
        | OpV1::Load { dst, .. } => {
            lemma_regs_frame_single_update(st.regs, dst, st1.regs[dst as int]);
        }
        OpV1::Reduce { dst_reg, .. } => {
            lemma_regs_frame_single_update(st.regs, dst_reg, st1.regs[dst_reg as int]);
        }
        OpV1::Store { region, .. }
        | OpV1::Swap { region, .. } => {
            lemma_write_only_in_region_arena_frame(regions, st.mem, st1.mem, region);
        }
        OpV1::Fill { dst, .. }
        | OpV1::MapUn { dst, .. }
        | OpV1::MapBin { dst, .. }
        | OpV1::MapSelect { dst, .. }
        | OpV1::Scan { dst, .. }
        | OpV1::Gather { dst, .. } => {
            lemma_write_only_in_region_arena_frame(regions, st.mem, st1.mem, dst);
        }
        OpV1::Compact { dst, dst_len_reg, .. } => {
            lemma_write_only_in_region_arena_frame(regions, st.mem, st1.mem, dst);
            lemma_regs_frame_single_update(st.regs, dst_len_reg, st1.regs[dst_len_reg as int]);
        }
        OpV1::Scatter { dst, idx, val } => {
            lemma_scatter_mem_frame(st.mem, regions[dst as int], regions[idx as int], regions[val as int], regions[idx as int].len as int);
            lemma_write_only_in_region_arena_frame(regions, st.mem, st1.mem, dst);
        }
        OpV1::SortBy { key, payload, has_payload, tag } => {
            if has_payload {
                lemma_write_only_in_three_regions_arena_frame(regions, st.mem, st1.mem, key, payload, tag);
            } else {
                lemma_write_only_in_two_regions_arena_frame(regions, st.mem, st1.mem, key, tag);
            }
        }
        OpV1::If { .. } | OpV1::Repeat { .. } => {}
    }
    lemma_arena_frame_implies_unmasked_preserved(regions, st.mem, st1.mem, spec_op_writes_mask(op));
}

proof fn lemma_run_repeat_regs_frame(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    b_start: int,
    b_end: int,
    cond_reg: u8,
    fuel: nat,
)
    requires
        0 <= b_start <= b_end <= prog.len(),
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_slice_wf(prog, b_start, b_end),
        spec_slice_wf_regions(prog, regions, b_start, b_end),
    ensures ({
        let fin = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel);
        &&& fin.mem.len() == st.mem.len()
        &&& fin.regs.len() == MAX_REGS
        &&& spec_regs_frame(st.regs, fin.regs, spec_slice_reg_writes(prog, b_start, b_end))
    }),
    decreases b_end - b_start, fuel + 1nat,
{
    if spec_reg_get(st.regs, cond_reg) == 0i64 || fuel == 0nat {
    } else {
        let rw = spec_slice_reg_writes(prog, b_start, b_end);
        lemma_run_slice_regs_frame(prog, regions, st, b_start, b_end);
        let st1 = spec_run_slice(prog, regions, st, b_start, b_end);
        lemma_run_repeat_regs_frame(prog, regions, st1, b_start, b_end, cond_reg, (fuel - 1nat) as nat);
        let fin = spec_run_repeat(prog, regions, st1, b_start, b_end, cond_reg, (fuel - 1nat) as nat);
        assert((rw & (!rw)) == 0u32) by (bit_vector);
        lemma_regs_frame_trans(st.regs, st1.regs, fin.regs, rw, rw, rw);
    }
}

/// Whole-slice register preservation theorem: registers outside `spec_slice_reg_writes` are untouched.
pub proof fn lemma_run_slice_regs_frame(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    start: int,
    end: int,
)
    requires
        0 <= start <= end <= prog.len(),
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_slice_wf(prog, start, end),
        spec_slice_wf_regions(prog, regions, start, end),
    ensures ({
        let fin = spec_run_slice(prog, regions, st, start, end);
        &&& fin.mem.len() == st.mem.len()
        &&& fin.regs.len() == MAX_REGS
        &&& spec_regs_frame(st.regs, fin.regs, spec_slice_reg_writes(prog, start, end))
    }),
    decreases end - start, 0nat,
{
    if start == end {
        return;
    }
    let op = prog[start];
    let rw_all = spec_slice_reg_writes(prog, start, end);
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as int;
            let e_end = t_end + else_len as int;
            let rw_t = spec_slice_reg_writes(prog, t_start, t_end);
            let rw_e = spec_slice_reg_writes(prog, t_end, e_end);
            let rw_r = spec_slice_reg_writes(prog, e_end, end);
            lemma_slice_reg_writes_split(prog, t_start, t_end, end);
            lemma_slice_reg_writes_split(prog, t_end, e_end, end);
            assert(rw_all == (0u32 | (rw_t | (rw_e | rw_r))));
            assert((rw_t & (!rw_all)) == 0u32 && (rw_e & (!rw_all)) == 0u32 && (rw_r & (!rw_all)) == 0u32)
                by (bit_vector) requires rw_all == (0u32 | (rw_t | (rw_e | rw_r)));
            if spec_reg_get(st.regs, cond_reg) != 0i64 {
                lemma_run_slice_regs_frame(prog, regions, st, t_start, t_end);
                let st1 = spec_run_slice(prog, regions, st, t_start, t_end);
                lemma_run_slice_regs_frame(prog, regions, st1, e_end, end);
                let fin = spec_run_slice(prog, regions, st1, e_end, end);
                lemma_regs_frame_trans(st.regs, st1.regs, fin.regs, rw_t, rw_r, rw_all);
            } else {
                lemma_run_slice_regs_frame(prog, regions, st, t_end, e_end);
                let st1 = spec_run_slice(prog, regions, st, t_end, e_end);
                lemma_run_slice_regs_frame(prog, regions, st1, e_end, end);
                let fin = spec_run_slice(prog, regions, st1, e_end, end);
                lemma_regs_frame_trans(st.regs, st1.regs, fin.regs, rw_e, rw_r, rw_all);
            }
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as int;
            let rw_b = spec_slice_reg_writes(prog, b_start, b_end);
            let rw_r = spec_slice_reg_writes(prog, b_end, end);
            lemma_slice_reg_writes_split(prog, b_start, b_end, end);
            assert(rw_all == (0u32 | (rw_b | rw_r)));
            assert((rw_b & (!rw_all)) == 0u32 && (rw_r & (!rw_all)) == 0u32)
                by (bit_vector) requires rw_all == (0u32 | (rw_b | rw_r));
            lemma_run_repeat_regs_frame(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            let st1 = spec_run_repeat(prog, regions, st, b_start, b_end, cond_reg, fuel as nat);
            lemma_run_slice_regs_frame(prog, regions, st1, b_end, end);
            let fin = spec_run_slice(prog, regions, st1, b_end, end);
            lemma_regs_frame_trans(st.regs, st1.regs, fin.regs, rw_b, rw_r, rw_all);
        }
        _ => {
            let rw1 = spec_op_reg_writes_mask(op);
            let rw2 = spec_slice_reg_writes(prog, start + 1, end);
            lemma_reg_mask_or_contains_left(rw1, rw2);
            lemma_step_op_preserves_wf_and_frame(op, regions, st);
            let st1 = spec_step_op(op, regions, st);
            lemma_run_slice_regs_frame(prog, regions, st1, start + 1, end);
            let fin = spec_run_slice(prog, regions, st1, start + 1, end);
            lemma_regs_frame_trans(st.regs, st1.regs, fin.regs, rw1, rw2, rw_all);
        }
    }
}

/// Whole-program register preservation theorem: registers outside `spec_slice_reg_writes` are untouched.
pub proof fn lemma_run_prog_regs_frame(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
)
    requires
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
        spec_slice_wf(prog, 0, prog.len() as int),
        spec_slice_wf_regions(prog, regions, 0, prog.len() as int),
    ensures
        spec_regs_frame(st.regs, spec_run_prog(prog, regions, st).regs, spec_slice_reg_writes(prog, 0, prog.len() as int)),
{
    lemma_run_slice_regs_frame(prog, regions, st, 0, prog.len() as int);
}

} // verus! (sort_sem)

mod reads_ni {
use super::*;

verus! {

proof fn lemma_scatter_mem_reads_only(
    regions: Seq<RegionDesc>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    dst: u8,
    idx: u8,
    val: u8,
    n: int,
)
    requires
        spec_regions_wf(regions, m1.len() as int),
        m1.len() == m2.len(),
        (dst as int) < MAX_REGIONS,
        (idx as int) < MAX_REGIONS,
        (val as int) < MAX_REGIONS,
        0 <= n <= regions[idx as int].len as int,
        spec_mem_agree_on_mask(regions, m1, m2, spec_region_bit(dst) | spec_region_bit(idx) | spec_region_bit(val)),
    ensures ({
        let o1 = spec_scatter_mem(m1, regions[dst as int], regions[idx as int], regions[val as int], n);
        let o2 = spec_scatter_mem(m2, regions[dst as int], regions[idx as int], regions[val as int], n);
        &&& o1.len() == m1.len()
        &&& o2.len() == m2.len()
        &&& forall|k: int| 0 <= k < regions[dst as int].len as int ==>
                #[trigger] spec_region_elem(regions, o1, dst as int, k)
                    == spec_region_elem(regions, o2, dst as int, k)
    }),
    decreases n,
{
    lemma_region_bit_in_or3(dst, idx, val);
    let dr = regions[dst as int];
    let ir = regions[idx as int];
    let vr = regions[val as int];
    if n == 0 {
        return;
    }
    lemma_scatter_mem_reads_only(regions, m1, m2, dst, idx, val, n - 1);
    let prev1 = spec_scatter_mem(m1, dr, ir, vr, n - 1);
    let prev2 = spec_scatter_mem(m2, dr, ir, vr, n - 1);
    let o1 = spec_scatter_mem(m1, dr, ir, vr, n);
    let o2 = spec_scatter_mem(m2, dr, ir, vr, n);
    let i = n - 1;
    assert(spec_region_elem(regions, m1, idx as int, i) == spec_region_elem(regions, m2, idx as int, i));
    let ki = m1[ir.offset as int + i];
    assert(ki == m2[ir.offset as int + i]);
    if i < vr.len as int {
        assert(spec_region_elem(regions, m1, val as int, i) == spec_region_elem(regions, m2, val as int, i));
    }
    assert forall|k: int| 0 <= k < dr.len as int implies
        #[trigger] spec_region_elem(regions, o1, dst as int, k)
            == spec_region_elem(regions, o2, dst as int, k)
    by {
        assert(spec_region_elem(regions, prev1, dst as int, k)
            == spec_region_elem(regions, prev2, dst as int, k));
        if 0 <= ki as int && (ki as int) < dr.len as int && k == ki as int {
            assert(o1[dr.offset as int + k] == o2[dr.offset as int + k]);
        } else {
            assert(o1[dr.offset as int + k] == prev1[dr.offset as int + k]);
            assert(o2[dr.offset as int + k] == prev2[dr.offset as int + k]);
        }
    };
}

proof fn lemma_step_op_reads_only_scalar_mem(
    op: OpV1,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
)
    requires
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions),
        matches!(
            op,
            OpV1::SetConst { .. }
                | OpV1::SetUn { .. }
                | OpV1::SetBin { .. }
                | OpV1::SetBinImm { .. }
                | OpV1::SetSelect { .. }
                | OpV1::SetRegionLen { .. }
                | OpV1::Load { .. }
                | OpV1::Store { .. }
                | OpV1::Swap { .. }
                | OpV1::Fill { .. }
        ),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, spec_op_reads_mask(op)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, spec_op_reg_reads_mask(op)),
    ensures ({
        let o1 = spec_step_op(op, regions, s1);
        let o2 = spec_step_op(op, regions, s2);
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, spec_op_writes_mask(op))
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, spec_op_reg_writes_mask(op))
    }),
{
    let o1 = spec_step_op(op, regions, s1);
    let o2 = spec_step_op(op, regions, s2);
    match op {
        OpV1::SetConst { dst, .. } => {
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let b = spec_region_bit(r as u8);
                assert((0u16 & b) == 0u16) by (bit_vector);
            };
        }
        OpV1::SetUn { dst, src, .. } => {
            lemma_reg_bit_self(src);
            assert(s1.regs[src as int] == s2.regs[src as int]);
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let b = spec_region_bit(r as u8);
                assert((0u16 & b) == 0u16) by (bit_vector);
            };
        }
        OpV1::SetBin { dst, a, b, .. } => {
            lemma_reg_bit_in_or2(a, b);
            assert(s1.regs[a as int] == s2.regs[a as int]);
            assert(s1.regs[b as int] == s2.regs[b as int]);
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let bb = spec_region_bit(r as u8);
                assert((0u16 & bb) == 0u16) by (bit_vector);
            };
        }
        OpV1::SetBinImm { dst, a, .. } => {
            lemma_reg_bit_self(a);
            assert(s1.regs[a as int] == s2.regs[a as int]);
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let bb = spec_region_bit(r as u8);
                assert((0u16 & bb) == 0u16) by (bit_vector);
            };
        }
        OpV1::SetSelect { dst, cond, t, f } => {
            lemma_reg_bit_in_or3(cond, t, f);
            assert(s1.regs[cond as int] == s2.regs[cond as int]);
            assert(s1.regs[t as int] == s2.regs[t as int]);
            assert(s1.regs[f as int] == s2.regs[f as int]);
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let bb = spec_region_bit(r as u8);
                assert((0u16 & bb) == 0u16) by (bit_vector);
            };
        }
        OpV1::SetRegionLen { dst, .. } => {
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let bb = spec_region_bit(r as u8);
                assert((0u16 & bb) == 0u16) by (bit_vector);
            };
        }
        OpV1::Load { dst, region, idx_reg } => {
            lemma_region_bit_self(region);
            lemma_reg_bit_self(idx_reg);
            assert(s1.regs[idx_reg as int] == s2.regs[idx_reg as int]);
            let idx_i = spec_reg_get(s1.regs, idx_reg);
            if 0 <= idx_i as int && (idx_i as int) < regions[region as int].len as int {
                assert(spec_region_elem(regions, s1.mem, region as int, idx_i as int)
                    == spec_region_elem(regions, s2.mem, region as int, idx_i as int));
            }
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst as int { lemma_reg_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let b = spec_region_bit(r as u8);
                assert((0u16 & b) == 0u16) by (bit_vector);
            };
        }
        OpV1::Store { region, idx_reg, val_reg } => {
            lemma_region_bit_self(region);
            lemma_reg_bit_in_or2(idx_reg, val_reg);
            assert(s1.regs[idx_reg as int] == s2.regs[idx_reg as int]);
            assert(s1.regs[val_reg as int] == s2.regs[val_reg as int]);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(region) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != region as int { lemma_region_bit_disjoint(region, r as u8); }
                assert(spec_region_elem(regions, s1.mem, region as int, k)
                    == spec_region_elem(regions, s2.mem, region as int, k));
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        OpV1::Swap { region, idx_a_reg, idx_b_reg } => {
            lemma_region_bit_self(region);
            lemma_reg_bit_in_or2(idx_a_reg, idx_b_reg);
            assert(s1.regs[idx_a_reg as int] == s2.regs[idx_a_reg as int]);
            assert(s1.regs[idx_b_reg as int] == s2.regs[idx_b_reg as int]);
            let rd = regions[region as int];
            let ia = spec_reg_get(s1.regs, idx_a_reg);
            let ib = spec_reg_get(s1.regs, idx_b_reg);
            if 0 <= ia as int && (ia as int) < rd.len as int {
                assert(spec_region_elem(regions, s1.mem, region as int, ia as int)
                    == spec_region_elem(regions, s2.mem, region as int, ia as int));
            }
            if 0 <= ib as int && (ib as int) < rd.len as int {
                assert(spec_region_elem(regions, s1.mem, region as int, ib as int)
                    == spec_region_elem(regions, s2.mem, region as int, ib as int));
            }
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(region) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != region as int { lemma_region_bit_disjoint(region, r as u8); }
                assert(spec_region_elem(regions, s1.mem, region as int, k)
                    == spec_region_elem(regions, s2.mem, region as int, k));
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        OpV1::Fill { dst, val_reg } => {
            lemma_reg_bit_self(val_reg);
            assert(s1.regs[val_reg as int] == s2.regs[val_reg as int]);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        _ => {}
    }
}

proof fn lemma_step_op_reads_only_map_red_scan(
    op: OpV1,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
)
    requires
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions),
        matches!(
            op,
            OpV1::MapUn { .. }
                | OpV1::MapBin { .. }
                | OpV1::MapSelect { .. }
                | OpV1::Reduce { .. }
                | OpV1::Scan { .. }
        ),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, spec_op_reads_mask(op)),
    ensures ({
        let o1 = spec_step_op(op, regions, s1);
        let o2 = spec_step_op(op, regions, s2);
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, spec_op_writes_mask(op))
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, spec_op_reg_writes_mask(op))
    }),
{
    let o1 = spec_step_op(op, regions, s1);
    let o2 = spec_step_op(op, regions, s2);
    match op {
        OpV1::MapUn { dst, src, .. } => {
            lemma_region_bit_self(src);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
                if k < regions[src as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, src as int, k)
                        == spec_region_elem(regions, s2.mem, src as int, k));
                }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        OpV1::MapBin { dst, a, b, .. } => {
            lemma_region_bit_in_or2(a, b);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
                if k < regions[a as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, a as int, k)
                        == spec_region_elem(regions, s2.mem, a as int, k));
                }
                if k < regions[b as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, b as int, k)
                        == spec_region_elem(regions, s2.mem, b as int, k));
                }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let bb = spec_reg_bit(r as u8);
                assert((0u32 & bb) == 0u32) by (bit_vector);
            };
        }
        OpV1::MapSelect { dst, cond, t, f } => {
            lemma_region_bit_in_or3(cond, t, f);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
                if k < regions[cond as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, cond as int, k)
                        == spec_region_elem(regions, s2.mem, cond as int, k));
                }
                if k < regions[t as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, t as int, k)
                        == spec_region_elem(regions, s2.mem, t as int, k));
                }
                if k < regions[f as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, f as int, k)
                        == spec_region_elem(regions, s2.mem, f as int, k));
                }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let bb = spec_reg_bit(r as u8);
                assert((0u32 & bb) == 0u32) by (bit_vector);
            };
        }
        OpV1::Reduce { dst_reg, src, .. } => {
            lemma_region_bit_self(src);
            assert(spec_region_seq(regions, s1.mem, src as int) =~= spec_region_seq(regions, s2.mem, src as int)) by {
                assert forall|k: int| 0 <= k < regions[src as int].len as int implies
                    spec_region_seq(regions, s1.mem, src as int)[k] == spec_region_seq(regions, s2.mem, src as int)[k]
                by {
                    assert(spec_region_elem(regions, s1.mem, src as int, k)
                        == spec_region_elem(regions, s2.mem, src as int, k));
                };
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst_reg) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst_reg as int { lemma_reg_bit_disjoint(dst_reg, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS && (0u16 & spec_region_bit(r as u8)) != 0u16 && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                let b = spec_region_bit(r as u8);
                assert((0u16 & b) == 0u16) by (bit_vector);
            };
        }
        OpV1::Scan { dst, src, .. } => {
            lemma_region_bit_self(src);
            assert(spec_region_seq(regions, s1.mem, src as int) =~= spec_region_seq(regions, s2.mem, src as int)) by {
                assert forall|k: int| 0 <= k < regions[src as int].len as int implies
                    spec_region_seq(regions, s1.mem, src as int)[k] == spec_region_seq(regions, s2.mem, src as int)[k]
                by {
                    assert(spec_region_elem(regions, s1.mem, src as int, k)
                        == spec_region_elem(regions, s2.mem, src as int, k));
                };
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        _ => {}
    }
}

proof fn lemma_step_op_reads_only_complex(
    op: OpV1,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
)
    requires
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions),
        matches!(op, OpV1::Gather { .. } | OpV1::Scatter { .. } | OpV1::Compact { .. } | OpV1::SortBy { .. }),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, spec_op_reads_mask(op)),
    ensures ({
        let o1 = spec_step_op(op, regions, s1);
        let o2 = spec_step_op(op, regions, s2);
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, spec_op_writes_mask(op))
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, spec_op_reg_writes_mask(op))
    }),
{
    let o1 = spec_step_op(op, regions, s1);
    let o2 = spec_step_op(op, regions, s2);
    match op {
        OpV1::Gather { dst, table, idx } => {
            lemma_region_bit_in_or2(table, idx);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
                if k < regions[idx as int].len as int {
                    assert(spec_region_elem(regions, s1.mem, idx as int, k)
                        == spec_region_elem(regions, s2.mem, idx as int, k));
                    let ti = s1.mem[regions[idx as int].offset as int + k];
                    if 0 <= ti as int && (ti as int) < regions[table as int].len as int {
                        assert(spec_region_elem(regions, s1.mem, table as int, ti as int)
                            == spec_region_elem(regions, s2.mem, table as int, ti as int));
                    }
                }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        OpV1::Scatter { dst, idx, val } => {
            lemma_scatter_mem_reads_only(regions, s1.mem, s2.mem, dst, idx, val, regions[idx as int].len as int);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        OpV1::Compact { dst, dst_len_reg, src, mask } => {
            lemma_region_bit_in_or3(dst, src, mask);
            assert(spec_region_seq(regions, s1.mem, src as int) =~= spec_region_seq(regions, s2.mem, src as int)) by {
                assert forall|k: int| 0 <= k < regions[src as int].len as int implies
                    spec_region_seq(regions, s1.mem, src as int)[k] == spec_region_seq(regions, s2.mem, src as int)[k]
                by {
                    assert(spec_region_elem(regions, s1.mem, src as int, k)
                        == spec_region_elem(regions, s2.mem, src as int, k));
                };
            };
            assert(spec_region_seq(regions, s1.mem, mask as int) =~= spec_region_seq(regions, s2.mem, mask as int)) by {
                assert forall|k: int| 0 <= k < regions[mask as int].len as int implies
                    spec_region_seq(regions, s1.mem, mask as int)[k] == spec_region_seq(regions, s2.mem, mask as int)[k]
                by {
                    assert(spec_region_elem(regions, s1.mem, mask as int, k)
                        == spec_region_elem(regions, s2.mem, mask as int, k));
                };
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (spec_reg_bit(dst_len_reg) & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                if r != dst_len_reg as int { lemma_reg_bit_disjoint(dst_len_reg, r as u8); }
            };
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (spec_region_bit(dst) & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if r != dst as int { lemma_region_bit_disjoint(dst, r as u8); }
                assert(spec_region_elem(regions, s1.mem, dst as int, k)
                    == spec_region_elem(regions, s2.mem, dst as int, k));
            };
        }
        OpV1::SortBy { key, payload, has_payload, tag } => {
            let kr = regions[key as int];
            let pr = regions[payload as int];
            let tr = regions[tag as int];
            let n = kr.len as int;
            assert(spec_regions_disjoint_pair(kr, tr));
            if has_payload {
                lemma_region_bit_in_or3(key, payload, tag);
                assert(spec_regions_disjoint_pair(kr, pr));
                assert(spec_regions_disjoint_pair(tr, pr));
            } else {
                lemma_region_bit_in_or2(key, tag);
            }
            assert forall|i: int| 0 <= i < n implies
                #[trigger] spec_at(s1.mem, kr.offset as int, i) == spec_at(s2.mem, kr.offset as int, i)
            by {
                assert(spec_region_elem(regions, s1.mem, key as int, i)
                    == spec_region_elem(regions, s2.mem, key as int, i));
            };
            lemma_stable_sort_perm_congruence(s1.mem, s2.mem, kr.offset as int, n);
            lemma_stable_sort_perm_valid(s1.mem, kr.offset as int, n);
            reveal(spec_is_perm);
            let p = spec_stable_sort_perm(s1.mem, kr.offset as int, n);
            let wmask = spec_op_writes_mask(op);
            assert forall|r: int, k: int|
                0 <= r < MAX_REGIONS
                && (wmask & spec_region_bit(r as u8)) != 0u16
                && 0 <= k < regions[r].len as int
                implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
                    == spec_region_elem(regions, o2.mem, r, k)
            by {
                if has_payload {
                    if r != key as int && r != payload as int && r != tag as int {
                        lemma_region_bit_not_in_or3(key, payload, tag, r as u8);
                    }
                } else {
                    if r != key as int && r != tag as int {
                        lemma_region_bit_not_in_or2(key, tag, r as u8);
                    }
                }
                if r == key as int {
                    assert(0 <= p[k] < n);
                    assert(spec_at(s1.mem, kr.offset as int, p[k]) == spec_at(s2.mem, kr.offset as int, p[k]));
                } else if r == payload as int && has_payload {
                    assert(0 <= p[k] < n);
                    assert(spec_region_elem(regions, s1.mem, payload as int, p[k])
                        == spec_region_elem(regions, s2.mem, payload as int, p[k]));
                }
            };
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32
                implies o1.regs[r] == o2.regs[r]
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        }
        _ => {}
    }
}

/// Single-op memory + register read-mask non-interference:
/// If `s1` and `s2` agree on `fuel_exhausted`, all regions in `keep_mask | reads(op)`,
/// and all registers in `keep_reg_mask | reg_reads(op)`, then post-states agree on
/// `fuel_exhausted`, all regions in `keep_mask | writes(op)`, and all registers in
/// `keep_reg_mask | reg_writes(op)`.
proof fn lemma_step_op_reads_only(
    op: OpV1,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    keep_mask: u16,
    keep_reg_mask: u32,
)
    requires
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions),
        !matches!(op, OpV1::If { .. } | OpV1::Repeat { .. }),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, keep_mask | spec_op_reads_mask(op)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, keep_reg_mask | spec_op_reg_reads_mask(op)),
    ensures ({
        let o1 = spec_step_op(op, regions, s1);
        let o2 = spec_step_op(op, regions, s2);
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, keep_mask | spec_op_writes_mask(op))
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, keep_reg_mask | spec_op_reg_writes_mask(op))
    }),
{
    let o1 = spec_step_op(op, regions, s1);
    let o2 = spec_step_op(op, regions, s2);
    let rmask = spec_op_reads_mask(op);
    let wmask = spec_op_writes_mask(op);
    let in_mask = keep_mask | rmask;
    let rrmask = spec_op_reg_reads_mask(op);
    let rwmask = spec_op_reg_writes_mask(op);
    let in_reg_mask = keep_reg_mask | rrmask;
    lemma_step_op_preserves_wf_and_frame(op, regions, s1);
    lemma_step_op_preserves_wf_and_frame(op, regions, s2);

    assert((rmask & (!in_mask)) == 0u16) by (bit_vector) requires in_mask == (keep_mask | rmask);
    assert((keep_mask & (!in_mask)) == 0u16) by (bit_vector) requires in_mask == (keep_mask | rmask);
    lemma_mem_agree_weaken(regions, s1.mem, s2.mem, rmask, in_mask);
    lemma_mem_agree_weaken(regions, s1.mem, s2.mem, keep_mask, in_mask);

    assert((rrmask & (!in_reg_mask)) == 0u32) by (bit_vector) requires in_reg_mask == (keep_reg_mask | rrmask);
    assert((keep_reg_mask & (!in_reg_mask)) == 0u32) by (bit_vector) requires in_reg_mask == (keep_reg_mask | rrmask);
    lemma_regs_agree_weaken(s1.regs, s2.regs, rrmask, in_reg_mask);
    lemma_regs_agree_weaken(s1.regs, s2.regs, keep_reg_mask, in_reg_mask);

    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. } => lemma_step_op_reads_only_scalar_mem(op, regions, s1, s2),
        OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. } => lemma_step_op_reads_only_map_red_scan(op, regions, s1, s2),
        OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. } => lemma_step_op_reads_only_complex(op, regions, s1, s2),
        OpV1::If { .. } | OpV1::Repeat { .. } => {}
    }

    assert forall|r: int, k: int|
        0 <= r < MAX_REGIONS
        && ((keep_mask | wmask) & spec_region_bit(r as u8)) != 0u16
        && 0 <= k < regions[r].len as int
        implies #[trigger] spec_region_elem(regions, o1.mem, r, k)
            == spec_region_elem(regions, o2.mem, r, k)
    by {
        let bit = spec_region_bit(r as u8);
        if (wmask & bit) == 0u16 {
            assert((keep_mask & bit) != 0u16) by (bit_vector)
                requires ((keep_mask | wmask) & bit) != 0u16, (wmask & bit) == 0u16;
            assert(spec_region_elem(regions, o1.mem, r, k) == spec_region_elem(regions, s1.mem, r, k));
            assert(spec_region_elem(regions, o2.mem, r, k) == spec_region_elem(regions, s2.mem, r, k));
            assert(spec_region_elem(regions, s1.mem, r, k) == spec_region_elem(regions, s2.mem, r, k));
        }
    };

    assert forall|r: int|
        0 <= r < MAX_REGS
        && ((keep_reg_mask | rwmask) & spec_reg_bit(r as u8)) != 0u32
        implies o1.regs[r] == o2.regs[r]
    by {
        let bit = spec_reg_bit(r as u8);
        if (rwmask & bit) == 0u32 {
            assert((keep_reg_mask & bit) != 0u32) by (bit_vector)
                requires ((keep_reg_mask | rwmask) & bit) != 0u32, (rwmask & bit) == 0u32;
            assert(o1.regs[r] == s1.regs[r]);
            assert(o2.regs[r] == s2.regs[r]);
            assert(s1.regs[r] == s2.regs[r]);
        }
    };
}

proof fn lemma_if_reads_inputs(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    start: int,
    end: int,
    cond_reg: u8,
    then_len: u16,
    else_len: u16,
    keep_mask: u16,
    keep_reg_mask: u32,
)
    requires
        0 <= start < end <= prog.len(),
        prog[start] == (OpV1::If { cond_reg, then_len, else_len }),
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        spec_slice_wf(prog, start, end),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, keep_mask | spec_slice_reads(prog, start, end)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, keep_reg_mask | spec_slice_reg_reads(prog, start, end)),
    ensures ({
        let t_start = start + 1;
        let t_end = t_start + then_len as int;
        let e_end = t_end + else_len as int;
        let lo = if spec_reg_get(s1.regs, cond_reg) != 0i64 { t_start } else { t_end };
        let hi = if spec_reg_get(s1.regs, cond_reg) != 0i64 { t_end } else { e_end };
        let next_keep = keep_mask | spec_slice_reads(prog, e_end, end);
        let next_reg_keep = keep_reg_mask | spec_slice_reg_reads(prog, e_end, end);
        &&& s1.regs[cond_reg as int] == s2.regs[cond_reg as int]
        &&& spec_mem_agree_on_mask(regions, s1.mem, s2.mem, next_keep | spec_slice_reads(prog, lo, hi))
        &&& spec_regs_agree_on_mask(s1.regs, s2.regs, next_reg_keep | spec_slice_reg_reads(prog, lo, hi))
    }),
{
    let t_start = start + 1;
    let t_end = t_start + then_len as int;
    let e_end = t_end + else_len as int;
    let r_all = spec_slice_reads(prog, start, end);
    let r_t = spec_slice_reads(prog, t_start, t_end);
    let r_e = spec_slice_reads(prog, t_end, e_end);
    let r_r = spec_slice_reads(prog, e_end, end);
    lemma_slice_reads_split(prog, t_start, t_end, end);
    lemma_slice_reads_split(prog, t_end, e_end, end);
    assert(r_all == (0u16 | (r_t | (r_e | r_r))));
    let next_keep = keep_mask | r_r;

    let rr_all = spec_slice_reg_reads(prog, start, end);
    let cbit = spec_reg_bit(cond_reg);
    let rr_t = spec_slice_reg_reads(prog, t_start, t_end);
    let rr_e = spec_slice_reg_reads(prog, t_end, e_end);
    let rr_r = spec_slice_reg_reads(prog, e_end, end);
    lemma_slice_reg_reads_split(prog, t_start, t_end, end);
    lemma_slice_reg_reads_split(prog, t_end, e_end, end);
    assert(rr_all == (cbit | (rr_t | (rr_e | rr_r))));
    lemma_reg_bit_self(cond_reg);
    assert(((keep_reg_mask | rr_all) & cbit) != 0u32) by (bit_vector)
        requires rr_all == (cbit | (rr_t | (rr_e | rr_r))), (cbit & cbit) != 0u32;
    assert(s1.regs[cond_reg as int] == s2.regs[cond_reg as int]);
    let next_reg_keep = keep_reg_mask | rr_r;

    if spec_reg_get(s1.regs, cond_reg) != 0i64 {
        assert(((next_keep | r_t) & (!(keep_mask | r_all))) == 0u16) by (bit_vector)
            requires r_all == (0u16 | (r_t | (r_e | r_r))), next_keep == (keep_mask | r_r);
        assert(((next_reg_keep | rr_t) & (!(keep_reg_mask | rr_all))) == 0u32) by (bit_vector)
            requires rr_all == (cbit | (rr_t | (rr_e | rr_r))), next_reg_keep == (keep_reg_mask | rr_r);
        lemma_mem_agree_weaken(regions, s1.mem, s2.mem, next_keep | r_t, keep_mask | r_all);
        lemma_regs_agree_weaken(s1.regs, s2.regs, next_reg_keep | rr_t, keep_reg_mask | rr_all);
    } else {
        assert(((next_keep | r_e) & (!(keep_mask | r_all))) == 0u16) by (bit_vector)
            requires r_all == (0u16 | (r_t | (r_e | r_r))), next_keep == (keep_mask | r_r);
        assert(((next_reg_keep | rr_e) & (!(keep_reg_mask | rr_all))) == 0u32) by (bit_vector)
            requires rr_all == (cbit | (rr_t | (rr_e | rr_r))), next_reg_keep == (keep_reg_mask | rr_r);
        lemma_mem_agree_weaken(regions, s1.mem, s2.mem, next_keep | r_e, keep_mask | r_all);
        lemma_regs_agree_weaken(s1.regs, s2.regs, next_reg_keep | rr_e, keep_reg_mask | rr_all);
    }
}

proof fn lemma_leaf_reads_only_keep(
    op: OpV1,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    r2: u16,
    rr2: u32,
    keep_mask: u16,
    keep_reg_mask: u32,
)
    requires
        !(op is If) && !(op is Repeat),
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, keep_mask | (spec_op_reads_mask(op) | r2)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, keep_reg_mask | (spec_op_reg_reads_mask(op) | rr2)),
    ensures ({
        let m1 = spec_step_op(op, regions, s1);
        let m2 = spec_step_op(op, regions, s2);
        &&& m1.mem.len() == s1.mem.len()
        &&& m2.mem.len() == s2.mem.len()
        &&& m1.regs.len() == MAX_REGS
        &&& m2.regs.len() == MAX_REGS
        &&& m1.fuel_exhausted == m2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, m1.mem, m2.mem, keep_mask | r2)
        &&& spec_regs_agree_on_mask(m1.regs, m2.regs, keep_reg_mask | rr2)
        &&& spec_op_exec_steps(op, regions, s1) == spec_op_exec_steps(op, regions, s2)
    }),
{
    let r1 = spec_op_reads_mask(op);
    let r_all = r1 | r2;
    let next_keep = keep_mask | r2;
    let rr1 = spec_op_reg_reads_mask(op);
    let rr_all = rr1 | rr2;
    let next_reg_keep = keep_reg_mask | rr2;

    assert(((next_keep | r1) & (!(keep_mask | r_all))) == 0u16) by (bit_vector)
        requires r_all == (r1 | r2), next_keep == (keep_mask | r2);
    assert(((next_reg_keep | rr1) & (!(keep_reg_mask | rr_all))) == 0u32) by (bit_vector)
        requires rr_all == (rr1 | rr2), next_reg_keep == (keep_reg_mask | rr2);
    lemma_mem_agree_weaken(regions, s1.mem, s2.mem, next_keep | r1, keep_mask | r_all);
    lemma_regs_agree_weaken(s1.regs, s2.regs, next_reg_keep | rr1, keep_reg_mask | rr_all);
    lemma_mask_or_contains_left(next_keep, r1);
    lemma_mem_agree_weaken(regions, s1.mem, s2.mem, r1, next_keep | r1);
    lemma_op_exec_steps_reads_only(op, regions, s1, s2);
    lemma_step_op_preserves_wf_and_frame(op, regions, s1);
    lemma_step_op_preserves_wf_and_frame(op, regions, s2);
    lemma_step_op_reads_only(op, regions, s1, s2, next_keep, next_reg_keep);
    let m1 = spec_step_op(op, regions, s1);
    let m2 = spec_step_op(op, regions, s2);
    let w_op = spec_op_writes_mask(op);
    lemma_mask_or_contains_left(next_keep, w_op);
    lemma_mem_agree_weaken(regions, m1.mem, m2.mem, next_keep, next_keep | w_op);
    let rw_op = spec_op_reg_writes_mask(op);
    lemma_reg_mask_or_contains_left(next_reg_keep, rw_op);
    lemma_regs_agree_weaken(m1.regs, m2.regs, next_reg_keep, next_reg_keep | rw_op);
}

proof fn lemma_run_slice_reads_only_keep(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    start: int,
    end: int,
    keep_mask: u16,
    keep_reg_mask: u32,
)
    requires
        0 <= start <= end <= prog.len(),
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_slice_wf(prog, start, end),
        spec_slice_wf_regions(prog, regions, start, end),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, keep_mask | spec_slice_reads(prog, start, end)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, keep_reg_mask | spec_slice_reg_reads(prog, start, end)),
    ensures ({
        let o1 = spec_run_slice(prog, regions, s1, start, end);
        let o2 = spec_run_slice(prog, regions, s2, start, end);
        &&& o1.mem.len() == s1.mem.len()
        &&& o2.mem.len() == s2.mem.len()
        &&& o1.regs.len() == MAX_REGS
        &&& o2.regs.len() == MAX_REGS
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, keep_mask)
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, keep_reg_mask)
        &&& spec_run_slice_steps(prog, regions, s1, start, end)
            == spec_run_slice_steps(prog, regions, s2, start, end)
    }),
    decreases end - start, 0nat,
{
    if start == end {
        let r_e = spec_slice_reads(prog, start, end);
        lemma_mask_or_contains_left(keep_mask, r_e);
        lemma_mem_agree_weaken(regions, s1.mem, s2.mem, keep_mask, keep_mask | r_e);
        let rr_e = spec_slice_reg_reads(prog, start, end);
        lemma_reg_mask_or_contains_left(keep_reg_mask, rr_e);
        lemma_regs_agree_weaken(s1.regs, s2.regs, keep_reg_mask, keep_reg_mask | rr_e);
        return;
    }
    let op = prog[start];
    let r_all = spec_slice_reads(prog, start, end);
    let rr_all = spec_slice_reg_reads(prog, start, end);
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as int;
            let e_end = t_end + else_len as int;
            lemma_if_reads_inputs(prog, regions, s1, s2, start, end, cond_reg, then_len, else_len, keep_mask, keep_reg_mask);
            let next_keep = keep_mask | spec_slice_reads(prog, e_end, end);
            let next_reg_keep = keep_reg_mask | spec_slice_reg_reads(prog, e_end, end);
            let (lo, hi) = if spec_reg_get(s1.regs, cond_reg) != 0i64 {
                (t_start, t_end)
            } else {
                (t_end, e_end)
            };
            lemma_run_slice_reads_only_keep(prog, regions, s1, s2, lo, hi, next_keep, next_reg_keep);
            let m1 = spec_run_slice(prog, regions, s1, lo, hi);
            let m2 = spec_run_slice(prog, regions, s2, lo, hi);
            lemma_run_slice_reads_only_keep(prog, regions, m1, m2, e_end, end, keep_mask, keep_reg_mask);
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as int;
            let r_b = spec_slice_reads(prog, b_start, b_end);
            let r_r = spec_slice_reads(prog, b_end, end);
            lemma_slice_reads_split(prog, b_start, b_end, end);
            assert(r_all == (0u16 | (r_b | r_r)));
            let next_keep = keep_mask | r_r;

            let cbit = spec_reg_bit(cond_reg);
            let rr_b = spec_slice_reg_reads(prog, b_start, b_end);
            let rr_r = spec_slice_reg_reads(prog, b_end, end);
            lemma_slice_reg_reads_split(prog, b_start, b_end, end);
            assert(rr_all == (cbit | (rr_b | rr_r)));
            let next_reg_keep = keep_reg_mask | rr_r;

            assert(((next_keep | r_b) & (!(keep_mask | r_all))) == 0u16) by (bit_vector)
                requires r_all == (0u16 | (r_b | r_r)), next_keep == (keep_mask | r_r);
            assert((((next_reg_keep | cbit) | rr_b) & (!(keep_reg_mask | rr_all))) == 0u32) by (bit_vector)
                requires rr_all == (cbit | (rr_b | rr_r)), next_reg_keep == (keep_reg_mask | rr_r);
            lemma_mem_agree_weaken(regions, s1.mem, s2.mem, next_keep | r_b, keep_mask | r_all);
            lemma_regs_agree_weaken(s1.regs, s2.regs, (next_reg_keep | cbit) | rr_b, keep_reg_mask | rr_all);
            lemma_run_repeat_reads_only_keep(
                prog, regions, s1, s2, b_start, b_end, cond_reg, fuel as nat, next_keep, next_reg_keep,
            );
            let m1 = spec_run_repeat(prog, regions, s1, b_start, b_end, cond_reg, fuel as nat);
            let m2 = spec_run_repeat(prog, regions, s2, b_start, b_end, cond_reg, fuel as nat);
            lemma_run_slice_reads_only_keep(prog, regions, m1, m2, b_end, end, keep_mask, keep_reg_mask);
        }
        _ => {
            let r2 = spec_slice_reads(prog, start + 1, end);
            let rr2 = spec_slice_reg_reads(prog, start + 1, end);
            lemma_leaf_reads_only_keep(op, regions, s1, s2, r2, rr2, keep_mask, keep_reg_mask);
            let m1 = spec_step_op(op, regions, s1);
            let m2 = spec_step_op(op, regions, s2);
            lemma_run_slice_reads_only_keep(prog, regions, m1, m2, start + 1, end, keep_mask, keep_reg_mask);
        }
    }
}

proof fn lemma_run_repeat_reads_only_keep(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    b_start: int,
    b_end: int,
    cond_reg: u8,
    fuel: nat,
    keep_mask: u16,
    keep_reg_mask: u32,
)
    requires
        0 <= b_start <= b_end <= prog.len(),
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        (cond_reg as int) < MAX_REGS,
        spec_slice_wf(prog, b_start, b_end),
        spec_slice_wf_regions(prog, regions, b_start, b_end),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, keep_mask | spec_slice_reads(prog, b_start, b_end)),
        spec_regs_agree_on_mask(
            s1.regs,
            s2.regs,
            (keep_reg_mask | spec_reg_bit(cond_reg)) | spec_slice_reg_reads(prog, b_start, b_end),
        ),
    ensures ({
        let o1 = spec_run_repeat(prog, regions, s1, b_start, b_end, cond_reg, fuel);
        let o2 = spec_run_repeat(prog, regions, s2, b_start, b_end, cond_reg, fuel);
        &&& o1.mem.len() == s1.mem.len()
        &&& o2.mem.len() == s2.mem.len()
        &&& o1.regs.len() == MAX_REGS
        &&& o2.regs.len() == MAX_REGS
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, keep_mask)
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, keep_reg_mask)
        &&& spec_run_repeat_steps(prog, regions, s1, b_start, b_end, cond_reg, fuel)
            == spec_run_repeat_steps(prog, regions, s2, b_start, b_end, cond_reg, fuel)
    }),
    decreases b_end - b_start, fuel + 1nat,
{
    let r_b = spec_slice_reads(prog, b_start, b_end);
    let cbit = spec_reg_bit(cond_reg);
    let rr_b = spec_slice_reg_reads(prog, b_start, b_end);
    let in_reg = (keep_reg_mask | cbit) | rr_b;
    lemma_reg_bit_self(cond_reg);
    assert((in_reg & cbit) != 0u32) by (bit_vector)
        requires in_reg == ((keep_reg_mask | cbit) | rr_b), (cbit & cbit) != 0u32;
    assert(s1.regs[cond_reg as int] == s2.regs[cond_reg as int]);

    if spec_reg_get(s1.regs, cond_reg) == 0i64 || fuel == 0nat {
        assert((keep_mask & (!(keep_mask | r_b))) == 0u16) by (bit_vector);
        lemma_mem_agree_weaken(regions, s1.mem, s2.mem, keep_mask, keep_mask | r_b);
        assert((keep_reg_mask & (!in_reg)) == 0u32) by (bit_vector)
            requires in_reg == ((keep_reg_mask | cbit) | rr_b);
        lemma_regs_agree_weaken(s1.regs, s2.regs, keep_reg_mask, in_reg);
    } else {
        let next_keep = keep_mask | r_b;
        assert(((next_keep | r_b) == (keep_mask | r_b))) by (bit_vector) requires next_keep == (keep_mask | r_b);
        let next_reg_keep = in_reg;
        assert((next_reg_keep | rr_b) == in_reg) by (bit_vector)
            requires next_reg_keep == in_reg, in_reg == ((keep_reg_mask | cbit) | rr_b);
        lemma_run_slice_reads_only_keep(prog, regions, s1, s2, b_start, b_end, next_keep, next_reg_keep);
        let m1 = spec_run_slice(prog, regions, s1, b_start, b_end);
        let m2 = spec_run_slice(prog, regions, s2, b_start, b_end);
        lemma_run_repeat_reads_only_keep(
            prog, regions, m1, m2, b_start, b_end, cond_reg, (fuel - 1nat) as nat, keep_mask, keep_reg_mask,
        );
    }
}

/// Whole-slice memory + register read-mask non-interference (SEM-4 read side):
/// Unread regions AND unread starting registers outside `obs_mask | reads` cannot affect
/// observed regions, observed registers, `fuel_exhausted`, or exact execution step counts.
pub proof fn lemma_run_slice_reads_only(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    start: int,
    end: int,
    obs_mem_mask: u16,
    obs_reg_mask: u32,
)
    requires
        0 <= start <= end <= prog.len(),
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_slice_wf(prog, start, end),
        spec_slice_wf_regions(prog, regions, start, end),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, obs_mem_mask | spec_slice_reads(prog, start, end)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, obs_reg_mask | spec_slice_reg_reads(prog, start, end)),
    ensures ({
        let o1 = spec_run_slice(prog, regions, s1, start, end);
        let o2 = spec_run_slice(prog, regions, s2, start, end);
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, obs_mem_mask)
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, obs_reg_mask)
        &&& spec_run_slice_steps(prog, regions, s1, start, end)
            == spec_run_slice_steps(prog, regions, s2, start, end)
    }),
{
    lemma_run_slice_reads_only_keep(prog, regions, s1, s2, start, end, obs_mem_mask, obs_reg_mask);
}

/// Whole-program memory + register read-mask non-interference (SEM-4 read side):
/// Unread regions outside `obs_mem_mask | reads(prog)` and unread starting registers outside
/// `obs_reg_mask | reg_reads(prog)` cannot affect observed regions, observed registers,
/// `fuel_exhausted`, or exact execution step counts.
pub proof fn lemma_run_prog_reads_only(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    s1: V1State,
    s2: V1State,
    obs_mem_mask: u16,
    obs_reg_mask: u32,
)
    requires
        spec_regions_wf(regions, s1.mem.len() as int),
        s1.mem.len() == s2.mem.len(),
        s1.regs.len() == MAX_REGS,
        s2.regs.len() == MAX_REGS,
        s2.fuel_exhausted == s1.fuel_exhausted,
        spec_slice_wf(prog, 0, prog.len() as int),
        spec_slice_wf_regions(prog, regions, 0, prog.len() as int),
        spec_mem_agree_on_mask(regions, s1.mem, s2.mem, obs_mem_mask | spec_slice_reads(prog, 0, prog.len() as int)),
        spec_regs_agree_on_mask(s1.regs, s2.regs, obs_reg_mask | spec_slice_reg_reads(prog, 0, prog.len() as int)),
    ensures ({
        let o1 = spec_run_prog(prog, regions, s1);
        let o2 = spec_run_prog(prog, regions, s2);
        &&& o1.fuel_exhausted == o2.fuel_exhausted
        &&& spec_mem_agree_on_mask(regions, o1.mem, o2.mem, obs_mem_mask)
        &&& spec_regs_agree_on_mask(o1.regs, o2.regs, obs_reg_mask)
        &&& spec_run_prog_steps(prog, regions, s1) == spec_run_prog_steps(prog, regions, s2)
    }),
{
    lemma_run_slice_reads_only(prog, regions, s1, s2, 0, prog.len() as int, obs_mem_mask, obs_reg_mask);
}

} // verus! (reads_ni)
} // mod reads_ni

mod interp {
use super::*;

verus! {

// ============================================================================
// Section 6: Proved Deterministic Reference Interpreter (`exec_prog_v1`)
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ExecResult {
    pub ok: bool,
    pub reject: Option<RejectV1>,
    pub fuel_exhausted: bool,
    pub steps: u64,
    pub cert: ProgCert,
}

/// Verified helper for `OpV1::Fill`.
fn exec_fill_region(
    mem: &mut [i64],
    d_off: usize,
    d_len: usize,
    val: i64,
) -> (steps: u64)
    requires
        d_len <= MAX_REGION_LEN,
        d_off + d_len <= old(mem).len(),
    ensures
        final(mem)@ =~= Seq::new(
            old(mem)@.len(),
            |idx: int|
                if d_off as int <= idx && idx < d_off as int + d_len as int {
                    val
                } else {
                    old(mem)@[idx]
                },
        ),
        steps == 1u64 + d_len as u64,
{
    let ghost orig_mem = mem@;
    let mut i: usize = 0;
    while i < d_len
        invariant
            orig_mem == old(mem)@,
            mem.len() == orig_mem.len(),
            0 <= i <= d_len <= MAX_REGION_LEN,
            d_off + d_len <= mem.len(),
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_at(mem@, d_off as int, k) == val,
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(d_off as int <= idx && idx < d_off as int + i as int)
                ==> mem[idx] == orig_mem[idx],
        decreases d_len - i,
    {
        let ghost prev_mem = mem@;
        mem[d_off + i] = val;
        proof {
            assert forall|k: int| 0 <= k <= i as int implies #[trigger] spec_at(mem@, d_off as int, k) == val by {
                if k < i as int {
                    assert(spec_at(prev_mem, d_off as int, k) == val);
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|idx: int| 0 <= idx < orig_mem.len() implies
            mem@[idx] == (if d_off as int <= idx && idx < d_off as int + d_len as int { val } else { orig_mem[idx] })
        by {
            if d_off as int <= idx && idx < d_off as int + d_len as int {
                assert(spec_at(mem@, d_off as int, idx - d_off as int) == val);
            }
        };
    }
    1u64 + d_len as u64
}

/// Verified helper for `OpV1::MapUn` (handles BOTH disjoint `dst != src` AND in-place `dst == src`
/// while proving every element reads pre-operation `old(mem)@`).
fn exec_map_un_region(
    mem: &mut [i64],
    d_off: usize,
    d_len: usize,
    s_off: usize,
    s_len: usize,
    uop: UnOpV1,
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
        final(mem)@ =~= Seq::new(
            old(mem)@.len(),
            |idx: int|
                if d_off as int <= idx && idx < d_off as int + d_len as int {
                    let k = idx - d_off as int;
                    let v = if k < s_len as int { old(mem)@[s_off as int + k] } else { 0i64 };
                    spec_eval_un(uop, v)
                } else {
                    old(mem)@[idx]
                },
        ),
        steps == 1u64 + d_len as u64,
{
    let ghost orig_mem = mem@;
    let mut i: usize = 0;
    while i < d_len
        invariant
            orig_mem == old(mem)@,
            mem.len() == orig_mem.len(),
            0 <= i <= d_len <= MAX_REGION_LEN,
            s_len <= MAX_REGION_LEN,
            d_off + d_len <= mem.len(),
            s_off + s_len <= mem.len(),
            (d_off == s_off && d_len == s_len)
                || d_len == 0
                || s_len == 0
                || (d_off + d_len <= s_off)
                || (s_off + s_len <= d_off),
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_at(mem@, d_off as int, k)
                == spec_eval_un(uop, if k < s_len as int { orig_mem[s_off as int + k] } else { 0i64 }),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(d_off as int <= idx && idx < d_off as int + i as int)
                ==> mem[idx] == orig_mem[idx],
        decreases d_len - i,
    {
        let v = if i < s_len { mem[s_off + i] } else { 0i64 };
        proof {
            if i < s_len {
                let sidx = s_off as int + i as int;
                assert(!(d_off as int <= sidx && sidx < d_off as int + i as int));
                assert(v == orig_mem[sidx]);
            }
        }
        let ghost prev_mem = mem@;
        mem[d_off + i] = eval_un(uop, v);
        proof {
            assert forall|k: int| 0 <= k <= i as int implies #[trigger] spec_at(mem@, d_off as int, k)
                == spec_eval_un(uop, if k < s_len as int { orig_mem[s_off as int + k] } else { 0i64 })
            by {
                if k < i as int {
                    assert(spec_at(prev_mem, d_off as int, k)
                        == spec_eval_un(uop, if k < s_len as int { orig_mem[s_off as int + k] } else { 0i64 }));
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|idx: int| 0 <= idx < orig_mem.len() implies
            mem@[idx] == (if d_off as int <= idx && idx < d_off as int + d_len as int {
                let k = idx - d_off as int;
                spec_eval_un(uop, if k < s_len as int { orig_mem[s_off as int + k] } else { 0i64 })
            } else {
                orig_mem[idx]
            })
        by {
            if d_off as int <= idx && idx < d_off as int + d_len as int {
                let k = idx - d_off as int;
                assert(spec_at(mem@, d_off as int, k)
                    == spec_eval_un(uop, if k < s_len as int { orig_mem[s_off as int + k] } else { 0i64 }));
            }
        };
    }
    1u64 + d_len as u64
}

/// Verified helper for `OpV1::MapBin` (handles disjoint AND in-place `dst == a`, `dst == b`, `dst == a == b`
/// while proving every element reads pre-operation `old(mem)@`).
fn exec_map_bin_region(
    mem: &mut [i64],
    d_off: usize,
    d_len: usize,
    a_off: usize,
    a_len: usize,
    b_off: usize,
    b_len: usize,
    bop: BinOpV1,
) -> (steps: u64)
    requires
        d_len <= MAX_REGION_LEN,
        a_len <= MAX_REGION_LEN,
        b_len <= MAX_REGION_LEN,
        d_off + d_len <= old(mem).len(),
        a_off + a_len <= old(mem).len(),
        b_off + b_len <= old(mem).len(),
        (d_off == a_off && d_len == a_len)
            || d_len == 0
            || a_len == 0
            || (d_off + d_len <= a_off)
            || (a_off + a_len <= d_off),
        (d_off == b_off && d_len == b_len)
            || d_len == 0
            || b_len == 0
            || (d_off + d_len <= b_off)
            || (b_off + b_len <= d_off),
    ensures
        final(mem)@ =~= Seq::new(
            old(mem)@.len(),
            |idx: int|
                if d_off as int <= idx && idx < d_off as int + d_len as int {
                    let k = idx - d_off as int;
                    let va = if k < a_len as int { old(mem)@[a_off as int + k] } else { 0i64 };
                    let vb = if k < b_len as int { old(mem)@[b_off as int + k] } else { 0i64 };
                    spec_eval_bin(bop, va, vb)
                } else {
                    old(mem)@[idx]
                },
        ),
        steps == 1u64 + d_len as u64,
{
    let ghost orig_mem = mem@;
    let mut i: usize = 0;
    while i < d_len
        invariant
            orig_mem == old(mem)@,
            mem.len() == orig_mem.len(),
            0 <= i <= d_len <= MAX_REGION_LEN,
            a_len <= MAX_REGION_LEN,
            b_len <= MAX_REGION_LEN,
            d_off + d_len <= mem.len(),
            a_off + a_len <= mem.len(),
            b_off + b_len <= mem.len(),
            (d_off == a_off && d_len == a_len)
                || d_len == 0
                || a_len == 0
                || (d_off + d_len <= a_off)
                || (a_off + a_len <= d_off),
            (d_off == b_off && d_len == b_len)
                || d_len == 0
                || b_len == 0
                || (d_off + d_len <= b_off)
                || (b_off + b_len <= d_off),
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_at(mem@, d_off as int, k)
                == spec_eval_bin(
                    bop,
                    if k < a_len as int { orig_mem[a_off as int + k] } else { 0i64 },
                    if k < b_len as int { orig_mem[b_off as int + k] } else { 0i64 },
                ),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(d_off as int <= idx && idx < d_off as int + i as int)
                ==> mem[idx] == orig_mem[idx],
        decreases d_len - i,
    {
        let va = if i < a_len { mem[a_off + i] } else { 0i64 };
        let vb = if i < b_len { mem[b_off + i] } else { 0i64 };
        proof {
            if i < a_len {
                let aidx = a_off as int + i as int;
                assert(!(d_off as int <= aidx && aidx < d_off as int + i as int));
                assert(va == orig_mem[aidx]);
            }
            if i < b_len {
                let bidx = b_off as int + i as int;
                assert(!(d_off as int <= bidx && bidx < d_off as int + i as int));
                assert(vb == orig_mem[bidx]);
            }
        }
        let ghost prev_mem = mem@;
        mem[d_off + i] = eval_bin(bop, va, vb);
        proof {
            assert forall|k: int| 0 <= k <= i as int implies #[trigger] spec_at(mem@, d_off as int, k)
                == spec_eval_bin(
                    bop,
                    if k < a_len as int { orig_mem[a_off as int + k] } else { 0i64 },
                    if k < b_len as int { orig_mem[b_off as int + k] } else { 0i64 },
                )
            by {
                if k < i as int {
                    assert(spec_at(prev_mem, d_off as int, k)
                        == spec_eval_bin(
                            bop,
                            if k < a_len as int { orig_mem[a_off as int + k] } else { 0i64 },
                            if k < b_len as int { orig_mem[b_off as int + k] } else { 0i64 },
                        ));
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|idx: int| 0 <= idx < orig_mem.len() implies
            mem@[idx] == (if d_off as int <= idx && idx < d_off as int + d_len as int {
                let k = idx - d_off as int;
                spec_eval_bin(
                    bop,
                    if k < a_len as int { orig_mem[a_off as int + k] } else { 0i64 },
                    if k < b_len as int { orig_mem[b_off as int + k] } else { 0i64 },
                )
            } else {
                orig_mem[idx]
            })
        by {
            if d_off as int <= idx && idx < d_off as int + d_len as int {
                let k = idx - d_off as int;
                assert(spec_at(mem@, d_off as int, k)
                    == spec_eval_bin(
                        bop,
                        if k < a_len as int { orig_mem[a_off as int + k] } else { 0i64 },
                        if k < b_len as int { orig_mem[b_off as int + k] } else { 0i64 },
                    ));
            }
        };
    }
    1u64 + d_len as u64
}

/// Verified helper for `OpV1::MapSelect` (handles disjoint AND all in-place aliasing
/// combinations `dst == cond`, `dst == t`, `dst == f`, while proving every element reads
/// pre-operation `old(mem)@` with zero-padded short inputs).
fn exec_map_select_region(
    mem: &mut [i64],
    d_off: usize,
    d_len: usize,
    c_off: usize,
    c_len: usize,
    t_off: usize,
    t_len: usize,
    f_off: usize,
    f_len: usize,
) -> (steps: u64)
    requires
        d_len <= MAX_REGION_LEN,
        c_len <= MAX_REGION_LEN,
        t_len <= MAX_REGION_LEN,
        f_len <= MAX_REGION_LEN,
        d_off + d_len <= old(mem).len(),
        c_off + c_len <= old(mem).len(),
        t_off + t_len <= old(mem).len(),
        f_off + f_len <= old(mem).len(),
        (d_off == c_off && d_len == c_len)
            || d_len == 0
            || c_len == 0
            || (d_off + d_len <= c_off)
            || (c_off + c_len <= d_off),
        (d_off == t_off && d_len == t_len)
            || d_len == 0
            || t_len == 0
            || (d_off + d_len <= t_off)
            || (t_off + t_len <= d_off),
        (d_off == f_off && d_len == f_len)
            || d_len == 0
            || f_len == 0
            || (d_off + d_len <= f_off)
            || (f_off + f_len <= d_off),
    ensures
        final(mem)@ =~= Seq::new(
            old(mem)@.len(),
            |idx: int|
                if d_off as int <= idx && idx < d_off as int + d_len as int {
                    let k = idx - d_off as int;
                    let vc = if k < c_len as int { old(mem)@[c_off as int + k] } else { 0i64 };
                    let vt = if k < t_len as int { old(mem)@[t_off as int + k] } else { 0i64 };
                    let vf = if k < f_len as int { old(mem)@[f_off as int + k] } else { 0i64 };
                    spec_select_i64(vc, vt, vf)
                } else {
                    old(mem)@[idx]
                },
        ),
        steps == 1u64 + d_len as u64,
{
    let ghost orig_mem = mem@;
    let mut i: usize = 0;
    while i < d_len
        invariant
            orig_mem == old(mem)@,
            mem.len() == orig_mem.len(),
            0 <= i <= d_len <= MAX_REGION_LEN,
            c_len <= MAX_REGION_LEN,
            t_len <= MAX_REGION_LEN,
            f_len <= MAX_REGION_LEN,
            d_off + d_len <= mem.len(),
            c_off + c_len <= mem.len(),
            t_off + t_len <= mem.len(),
            f_off + f_len <= mem.len(),
            (d_off == c_off && d_len == c_len)
                || d_len == 0
                || c_len == 0
                || (d_off + d_len <= c_off)
                || (c_off + c_len <= d_off),
            (d_off == t_off && d_len == t_len)
                || d_len == 0
                || t_len == 0
                || (d_off + d_len <= t_off)
                || (t_off + t_len <= d_off),
            (d_off == f_off && d_len == f_len)
                || d_len == 0
                || f_len == 0
                || (d_off + d_len <= f_off)
                || (f_off + f_len <= d_off),
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_at(mem@, d_off as int, k)
                == spec_select_i64(
                    if k < c_len as int { orig_mem[c_off as int + k] } else { 0i64 },
                    if k < t_len as int { orig_mem[t_off as int + k] } else { 0i64 },
                    if k < f_len as int { orig_mem[f_off as int + k] } else { 0i64 },
                ),
            forall|idx: int| 0 <= idx < orig_mem.len()
                && !(d_off as int <= idx && idx < d_off as int + i as int)
                ==> mem[idx] == orig_mem[idx],
        decreases d_len - i,
    {
        let vc = if i < c_len { mem[c_off + i] } else { 0i64 };
        let vt = if i < t_len { mem[t_off + i] } else { 0i64 };
        let vf = if i < f_len { mem[f_off + i] } else { 0i64 };
        proof {
            if i < c_len {
                let cidx = c_off as int + i as int;
                assert(!(d_off as int <= cidx && cidx < d_off as int + i as int));
                assert(vc == orig_mem[cidx]);
            }
            if i < t_len {
                let tidx = t_off as int + i as int;
                assert(!(d_off as int <= tidx && tidx < d_off as int + i as int));
                assert(vt == orig_mem[tidx]);
            }
            if i < f_len {
                let fidx = f_off as int + i as int;
                assert(!(d_off as int <= fidx && fidx < d_off as int + i as int));
                assert(vf == orig_mem[fidx]);
            }
        }
        let ghost prev_mem = mem@;
        mem[d_off + i] = if vc != 0i64 { vt } else { vf };
        proof {
            assert forall|k: int| 0 <= k <= i as int implies #[trigger] spec_at(mem@, d_off as int, k)
                == spec_select_i64(
                    if k < c_len as int { orig_mem[c_off as int + k] } else { 0i64 },
                    if k < t_len as int { orig_mem[t_off as int + k] } else { 0i64 },
                    if k < f_len as int { orig_mem[f_off as int + k] } else { 0i64 },
                )
            by {
                if k < i as int {
                    assert(spec_at(prev_mem, d_off as int, k)
                        == spec_select_i64(
                            if k < c_len as int { orig_mem[c_off as int + k] } else { 0i64 },
                            if k < t_len as int { orig_mem[t_off as int + k] } else { 0i64 },
                            if k < f_len as int { orig_mem[f_off as int + k] } else { 0i64 },
                        ));
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|idx: int| 0 <= idx < orig_mem.len() implies
            mem@[idx] == (if d_off as int <= idx && idx < d_off as int + d_len as int {
                let k = idx - d_off as int;
                spec_select_i64(
                    if k < c_len as int { orig_mem[c_off as int + k] } else { 0i64 },
                    if k < t_len as int { orig_mem[t_off as int + k] } else { 0i64 },
                    if k < f_len as int { orig_mem[f_off as int + k] } else { 0i64 },
                )
            } else {
                orig_mem[idx]
            })
        by {
            if d_off as int <= idx && idx < d_off as int + d_len as int {
                let k = idx - d_off as int;
                assert(spec_at(mem@, d_off as int, k)
                    == spec_select_i64(
                        if k < c_len as int { orig_mem[c_off as int + k] } else { 0i64 },
                        if k < t_len as int { orig_mem[t_off as int + k] } else { 0i64 },
                        if k < f_len as int { orig_mem[f_off as int + k] } else { 0i64 },
                    ));
            }
        };
    }
    1u64 + d_len as u64
}

/// Verified helper for `OpV1::Gather`.
fn exec_gather_region(
    mem: &mut [i64],
    d_off: usize,
    d_len: usize,
    t_off: usize,
    t_len: usize,
    i_off: usize,
    i_len: usize,
) -> (steps: u64)
    requires
        d_len <= MAX_REGION_LEN,
        t_len <= MAX_REGION_LEN,
        i_len <= MAX_REGION_LEN,
        d_off + d_len <= old(mem).len(),
        t_off + t_len <= old(mem).len(),
        i_off + i_len <= old(mem).len(),
        d_len == 0 || t_len == 0 || (d_off + d_len <= t_off) || (t_off + t_len <= d_off),
        d_len == 0 || i_len == 0 || (d_off + d_len <= i_off) || (i_off + i_len <= d_off),
    ensures
        final(mem)@ =~= Seq::new(
            old(mem)@.len(),
            |p: int|
                if d_off as int <= p && p < d_off as int + d_len as int {
                    let k = p - d_off as int;
                    if k < i_len as int {
                        let ti = old(mem)@[i_off as int + k];
                        if 0 <= ti as int && (ti as int) < t_len as int {
                            old(mem)@[t_off as int + ti as int]
                        } else {
                            0i64
                        }
                    } else {
                        0i64
                    }
                } else {
                    old(mem)@[p]
                },
        ),
        steps == 1u64 + d_len as u64,
{
    let ghost orig_mem = mem@;
    let mut i: usize = 0;
    while i < d_len
        invariant
            orig_mem == old(mem)@,
            mem.len() == orig_mem.len(),
            0 <= i <= d_len <= MAX_REGION_LEN,
            t_len <= MAX_REGION_LEN,
            i_len <= MAX_REGION_LEN,
            d_off + d_len <= mem.len(),
            t_off + t_len <= mem.len(),
            i_off + i_len <= mem.len(),
            d_len == 0 || t_len == 0 || (d_off + d_len <= t_off) || (t_off + t_len <= d_off),
            d_len == 0 || i_len == 0 || (d_off + d_len <= i_off) || (i_off + i_len <= d_off),
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_at(mem@, d_off as int, k) == (
                if k < i_len as int {
                    let ti = orig_mem[i_off as int + k];
                    if 0 <= ti as int && (ti as int) < t_len as int {
                        orig_mem[t_off as int + ti as int]
                    } else {
                        0i64
                    }
                } else {
                    0i64
                }
            ),
            forall|idx2: int| 0 <= idx2 < orig_mem.len()
                && !(d_off as int <= idx2 && idx2 < d_off as int + i as int)
                ==> mem[idx2] == orig_mem[idx2],
        decreases d_len - i,
    {
        let v = if i < i_len {
            let k = mem[i_off + i];
            proof {
                let iidx = i_off as int + i as int;
                assert(!(d_off as int <= iidx && iidx < d_off as int + d_len as int));
                assert(k == orig_mem[iidx]);
            }
            if k >= 0i64 && k < (t_len as i64) {
                proof {
                    let tidx = t_off as int + k as int;
                    assert(!(d_off as int <= tidx && tidx < d_off as int + d_len as int));
                }
                mem[t_off + (k as usize)]
            } else {
                0i64
            }
        } else {
            0i64
        };
        let ghost prev_mem = mem@;
        mem[d_off + i] = v;
        proof {
            assert forall|k: int| 0 <= k <= i as int implies #[trigger] spec_at(mem@, d_off as int, k) == (
                if k < i_len as int {
                    let ti = orig_mem[i_off as int + k];
                    if 0 <= ti as int && (ti as int) < t_len as int {
                        orig_mem[t_off as int + ti as int]
                    } else {
                        0i64
                    }
                } else {
                    0i64
                }
            ) by {
                if k < i as int {
                    assert(spec_at(prev_mem, d_off as int, k) == spec_at(mem@, d_off as int, k));
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|p: int| 0 <= p < orig_mem.len() implies mem@[p] == (
            if d_off as int <= p && p < d_off as int + d_len as int {
                let k = p - d_off as int;
                if k < i_len as int {
                    let ti = orig_mem[i_off as int + k];
                    if 0 <= ti as int && (ti as int) < t_len as int {
                        orig_mem[t_off as int + ti as int]
                    } else {
                        0i64
                    }
                } else {
                    0i64
                }
            } else {
                orig_mem[p]
            }
        ) by {
            if d_off as int <= p && p < d_off as int + d_len as int {
                let k = p - d_off as int;
                assert(spec_at(mem@, d_off as int, k) == mem@[p]);
            }
        };
    }
    1u64 + d_len as u64
}

/// Verified helper for `OpV1::Scatter`.
fn exec_scatter_region(
    mem: &mut [i64],
    dr: RegionDesc,
    ir: RegionDesc,
    vr: RegionDesc,
) -> (steps: u64)
    requires
        dr.len <= MAX_REGION_LEN,
        ir.len <= MAX_REGION_LEN,
        vr.len <= MAX_REGION_LEN,
        dr.offset + dr.len <= old(mem).len(),
        ir.offset + ir.len <= old(mem).len(),
        vr.offset + vr.len <= old(mem).len(),
        spec_regions_disjoint_pair(dr, ir),
        spec_regions_disjoint_pair(dr, vr),
    ensures
        final(mem)@ =~= spec_scatter_mem(old(mem)@, dr, ir, vr, ir.len as int),
        steps == 1u64 + ir.len as u64,
{
    let ghost orig_mem = mem@;
    let mut i: usize = 0;
    while i < ir.len
        invariant
            orig_mem == old(mem)@,
            mem.len() == orig_mem.len(),
            0 <= i <= ir.len <= MAX_REGION_LEN,
            dr.len <= MAX_REGION_LEN,
            vr.len <= MAX_REGION_LEN,
            dr.offset + dr.len <= mem.len(),
            ir.offset + ir.len <= mem.len(),
            vr.offset + vr.len <= mem.len(),
            spec_regions_disjoint_pair(dr, ir),
            spec_regions_disjoint_pair(dr, vr),
            mem@ =~= spec_scatter_mem(orig_mem, dr, ir, vr, i as int),
        decreases ir.len - i,
    {
        proof {
            lemma_scatter_mem_frame(orig_mem, dr, ir, vr, i as int);
        }
        let k = mem[ir.offset + i];
        let v = if i < vr.len { mem[vr.offset + i] } else { 0i64 };
        proof {
            let iidx = ir.offset as int + i as int;
            assert(!(dr.offset as int <= iidx && iidx < dr.offset as int + dr.len as int));
            assert(k == orig_mem[iidx]);
            if i < vr.len {
                let vidx = vr.offset as int + i as int;
                assert(!(dr.offset as int <= vidx && vidx < dr.offset as int + dr.len as int));
                assert(v == orig_mem[vidx]);
            }
        }
        if k >= 0i64 && k < (dr.len as i64) {
            mem[dr.offset + (k as usize)] = v;
        }
        i = i + 1;
    }
    1u64 + ir.len as u64
}

/// Verified helper for `OpV1::Compact` (proves exact match with declarative `spec_compact_filtered`).
fn exec_compact_region(
    mem: &mut [i64],
    dr: RegionDesc,
    sr: RegionDesc,
    mr: RegionDesc,
) -> (out: (usize, u64))
    requires
        dr.len <= MAX_REGION_LEN,
        sr.len <= MAX_REGION_LEN,
        mr.len <= MAX_REGION_LEN,
        dr.offset + dr.len <= old(mem).len(),
        sr.offset + sr.len <= old(mem).len(),
        mr.offset + mr.len <= old(mem).len(),
        spec_regions_disjoint_pair(dr, sr),
        spec_regions_disjoint_pair(dr, mr),
    ensures ({
        let src_seq = old(mem)@.subrange(sr.offset as int, sr.offset as int + sr.len as int);
        let mask_seq = old(mem)@.subrange(mr.offset as int, mr.offset as int + mr.len as int);
        let filtered = spec_compact_filtered(src_seq, mask_seq);
        let out_n: int = if filtered.len() <= dr.len as int { filtered.len() as int } else { dr.len as int };
        &&& out.0 as int == out_n
        &&& out.1 == 1u64 + sr.len as u64
        &&& final(mem)@ =~= Seq::new(
                old(mem)@.len(),
                |idx: int|
                    if dr.offset as int <= idx && idx < dr.offset as int + out_n {
                        filtered[idx - dr.offset as int]
                    } else {
                        old(mem)@[idx]
                    },
            )
    }),
{
    let ghost orig_mem = mem@;
    let ghost src_seq = orig_mem.subrange(sr.offset as int, sr.offset as int + sr.len as int);
    let ghost mask_seq = orig_mem.subrange(mr.offset as int, mr.offset as int + mr.len as int);
    let mut out_n: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(src_seq.subrange(0, 0).len() == 0);
    }
    while i < sr.len
        invariant
            orig_mem == old(mem)@,
            src_seq == orig_mem.subrange(sr.offset as int, sr.offset as int + sr.len as int),
            mask_seq == orig_mem.subrange(mr.offset as int, mr.offset as int + mr.len as int),
            mem.len() == orig_mem.len(),
            0 <= i <= sr.len <= MAX_REGION_LEN,
            dr.len <= MAX_REGION_LEN,
            mr.len <= MAX_REGION_LEN,
            dr.offset + dr.len <= mem.len(),
            sr.offset + sr.len <= mem.len(),
            mr.offset + mr.len <= mem.len(),
            spec_regions_disjoint_pair(dr, sr),
            spec_regions_disjoint_pair(dr, mr),
            ({
                let f = spec_compact_filtered(src_seq.subrange(0, i as int), mask_seq);
                &&& out_n as int == (if f.len() <= dr.len as int { f.len() as int } else { dr.len as int })
                &&& forall|k: int| 0 <= k < out_n as int ==> #[trigger] spec_at(mem@, dr.offset as int, k) == f[k]
                &&& forall|idx: int| 0 <= idx < orig_mem.len()
                    && !(dr.offset as int <= idx && idx < dr.offset as int + out_n as int)
                    ==> mem[idx] == orig_mem[idx]
            }),
        decreases sr.len - i,
    {
        let keep = if i < mr.len { mem[mr.offset + i] != 0i64 } else { false };
        let val = mem[sr.offset + i];
        proof {
            if i < mr.len {
                let midx = mr.offset as int + i as int;
                assert(!(dr.offset as int <= midx && midx < dr.offset as int + dr.len as int));
                assert(mem[midx] == mask_seq[i as int]);
            }
            let sidx = sr.offset as int + i as int;
            assert(!(dr.offset as int <= sidx && sidx < dr.offset as int + dr.len as int));
            assert(val == src_seq[i as int]);
            assert(src_seq.subrange(0, i as int + 1) =~= src_seq.subrange(0, i as int).push(val));
            lemma_compact_filtered_push(src_seq.subrange(0, i as int), mask_seq, val);
        }
        if keep && out_n < dr.len {
            let ghost prev_mem = mem@;
            let ghost prev_out = out_n as int;
            mem[dr.offset + out_n] = val;
            out_n = out_n + 1;
            proof {
                let f1 = spec_compact_filtered(src_seq.subrange(0, i as int + 1), mask_seq);
                assert forall|k: int| 0 <= k < out_n as int implies
                    #[trigger] spec_at(mem@, dr.offset as int, k) == f1[k]
                by {
                    if k < prev_out {
                        assert(spec_at(prev_mem, dr.offset as int, k)
                            == spec_compact_filtered(src_seq.subrange(0, i as int), mask_seq)[k]);
                    }
                };
            }
        }
        i = i + 1;
    }
    proof {
        assert(src_seq.subrange(0, sr.len as int) =~= src_seq);
        let filtered = spec_compact_filtered(src_seq, mask_seq);
        assert forall|idx: int| 0 <= idx < orig_mem.len() implies mem@[idx] == (
            if dr.offset as int <= idx && idx < dr.offset as int + out_n as int {
                filtered[idx - dr.offset as int]
            } else {
                orig_mem[idx]
            }
        ) by {
            if dr.offset as int <= idx && idx < dr.offset as int + out_n as int {
                assert(spec_at(mem@, dr.offset as int, idx - dr.offset as int) == filtered[idx - dr.offset as int]);
            }
        };
    }
    (out_n, 1u64 + sr.len as u64)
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

fn exec_single_op_scalar_mem(
    op: OpV1,
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    fuel_ex: bool,
) -> (steps: u64)
    requires
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions@),
        matches!(
            op,
            OpV1::SetConst { .. }
                | OpV1::SetUn { .. }
                | OpV1::SetBin { .. }
                | OpV1::SetBinImm { .. }
                | OpV1::SetSelect { .. }
                | OpV1::SetRegionLen { .. }
                | OpV1::Load { .. }
                | OpV1::Store { .. }
                | OpV1::Swap { .. }
        ),
    ensures ({
        let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: fuel_ex };
        let fin = spec_step_op(op, regions@, st0);
        &&& final(mem)@ =~= fin.mem
        &&& final(regs)@ =~= fin.regs
        &&& fin.fuel_exhausted == fuel_ex
        &&& steps as nat == spec_op_single_work(op, regions@)
    }),
{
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
            let v = if idx_i >= 0i64 && idx_i < (rd.len as i64) {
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
            if idx_i >= 0i64 && idx_i < (rd.len as i64) {
                mem[rd.offset + (idx_i as usize)] = val;
            }
            1u64
        }
        OpV1::Swap { region, idx_a_reg, idx_b_reg } => {
            let rd = regions[region as usize];
            let ia = regs[idx_a_reg as usize];
            let ib = regs[idx_b_reg as usize];
            if ia >= 0i64 && ib >= 0i64 && ia < (rd.len as i64) && ib < (rd.len as i64) {
                let va = mem[rd.offset + (ia as usize)];
                let vb = mem[rd.offset + (ib as usize)];
                mem[rd.offset + (ia as usize)] = vb;
                mem[rd.offset + (ib as usize)] = va;
            }
            1u64
        }
        _ => {
            proof { assert(false); }
            0u64
        }
    }
}

fn exec_single_op_array_basic(
    op: OpV1,
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    fuel_ex: bool,
) -> (steps: u64)
    requires
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions@),
        matches!(
            op,
            OpV1::Fill { .. }
                | OpV1::MapUn { .. }
                | OpV1::MapBin { .. }
                | OpV1::MapSelect { .. }
                | OpV1::Reduce { .. }
                | OpV1::Scan { .. }
        ),
    ensures ({
        let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: fuel_ex };
        let fin = spec_step_op(op, regions@, st0);
        &&& final(mem)@ =~= fin.mem
        &&& final(regs)@ =~= fin.regs
        &&& fin.fuel_exhausted == fuel_ex
        &&& steps as nat == spec_op_single_work(op, regions@)
    }),
{
    let ghost orig_mem = mem@;
    match op {
        OpV1::Fill { dst, val_reg } => {
            let rd = regions[dst as usize];
            let val = regs[val_reg as usize];
            exec_fill_region(mem, rd.offset, rd.len, val)
        }
        OpV1::MapUn { dst, src, op: uop } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            proof {
                if dst != src {
                    assert(spec_regions_disjoint_pair(dr, sr));
                }
            }
            exec_map_un_region(mem, dr.offset, dr.len, sr.offset, sr.len, uop)
        }
        OpV1::MapBin { dst, a, b, op: bop } => {
            let dr = regions[dst as usize];
            let ar = regions[a as usize];
            let br = regions[b as usize];
            proof {
                if dst != a {
                    assert(spec_regions_disjoint_pair(dr, ar));
                }
                if dst != b {
                    assert(spec_regions_disjoint_pair(dr, br));
                }
            }
            exec_map_bin_region(mem, dr.offset, dr.len, ar.offset, ar.len, br.offset, br.len, bop)
        }
        OpV1::MapSelect { dst, cond, t, f } => {
            let dr = regions[dst as usize];
            let cr = regions[cond as usize];
            let tr = regions[t as usize];
            let fr = regions[f as usize];
            proof {
                if dst != cond {
                    assert(spec_regions_disjoint_pair(dr, cr));
                }
                if dst != t {
                    assert(spec_regions_disjoint_pair(dr, tr));
                }
                if dst != f {
                    assert(spec_regions_disjoint_pair(dr, fr));
                }
            }
            exec_map_select_region(
                mem, dr.offset, dr.len, cr.offset, cr.len, tr.offset, tr.len, fr.offset, fr.len,
            )
        }
        OpV1::Reduce { dst_reg, src, op: rop } => {
            let sr = regions[src as usize];
            let (acc, steps) = exec_reduce_region(mem, sr.offset, sr.len, rop);
            regs[dst_reg as usize] = acc;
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
                let src_seq = orig_mem.subrange(sr.offset as int, sr.offset as int + sr.len as int);
                assert forall|idx: int| 0 <= idx < orig_mem.len() implies mem@[idx] == (
                    if dr.offset as int <= idx && idx < dr.offset as int + dr.len as int {
                        spec_scan_elem_result(src_seq, dr.len as int, rop, inclusive, reverse, idx - dr.offset as int)
                    } else {
                        orig_mem[idx]
                    }
                ) by {
                    if dr.offset as int <= idx && idx < dr.offset as int + dr.len as int {
                        assert(spec_at(mem@, dr.offset as int, idx - dr.offset as int)
                            == spec_scan_elem_result(src_seq, dr.len as int, rop, inclusive, reverse, idx - dr.offset as int));
                    }
                };
            }
            steps
        }
        _ => {
            proof { assert(false); }
            0u64
        }
    }
}

proof fn lemma_sortby_exec_matches_spec(
    orig_mem: Seq<i64>,
    final_mem: Seq<i64>,
    kr: RegionDesc,
    pr: RegionDesc,
    tr: RegionDesc,
    has_payload: bool,
    perm_exec: Seq<int>,
)
    requires
        kr.len <= MAX_REGION_LEN,
        kr.offset as int + kr.len as int <= orig_mem.len(),
        tr.offset as int + kr.len as int <= orig_mem.len(),
        tr.len == kr.len,
        spec_regions_disjoint_pair(kr, tr),
        has_payload ==> (
            pr.len == kr.len
            && pr.offset as int + kr.len as int <= orig_mem.len()
            && spec_regions_disjoint_pair(kr, pr)
            && spec_regions_disjoint_pair(tr, pr)
        ),
        final_mem.len() == orig_mem.len(),
        spec_is_perm(perm_exec, kr.len as int),
        spec_permuted_by(orig_mem, final_mem, kr.offset as int, kr.len as int, perm_exec),
        forall|i: int| 0 <= i < kr.len as int ==> #[trigger] spec_at(final_mem, tr.offset as int, i) == perm_exec[i],
        has_payload ==> spec_permuted_by(orig_mem, final_mem, pr.offset as int, kr.len as int, perm_exec),
        spec_strict_sorted_kt(final_mem, kr.offset as int, tr.offset as int, kr.len as int),
        forall|idx: int| 0 <= idx < orig_mem.len()
            && !(kr.offset as int <= idx && idx < kr.offset as int + kr.len as int)
            && !(tr.offset as int <= idx && idx < tr.offset as int + kr.len as int)
            && !(has_payload && pr.offset as int <= idx && idx < pr.offset as int + kr.len as int)
            ==> final_mem[idx] == orig_mem[idx],
    ensures
        final_mem =~= spec_sortby_mem(orig_mem, kr, pr, tr, has_payload),
{
    let n = kr.len as int;
    let p_spec = spec_stable_sort_perm(orig_mem, kr.offset as int, n);
    let m_spec = spec_sortby_mem(orig_mem, kr, pr, tr, has_payload);
    lemma_stable_sort_perm_valid(orig_mem, kr.offset as int, n);
    reveal(spec_is_perm);
    reveal(spec_permuted_by);
    assert(spec_permuted_by(orig_mem, m_spec, kr.offset as int, n, p_spec)) by {
        assert forall|i: int| 0 <= i < n implies
            #[trigger] spec_at(m_spec, kr.offset as int, i) == spec_at(orig_mem, kr.offset as int, p_spec[i])
        by {};
    };
    assert(forall|i: int| 0 <= i < n ==> #[trigger] spec_at(m_spec, tr.offset as int, i) == p_spec[i]) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] spec_at(m_spec, tr.offset as int, i) == p_spec[i] by {
            let idx = tr.offset as int + i;
            assert(!(kr.offset as int <= idx && idx < kr.offset as int + n));
            assert(0 <= p_spec[i] < n <= MAX_REGION_LEN as int);
            assert((p_spec[i] as i64) as int == p_spec[i]);
        };
    };
    if has_payload {
        assert(spec_permuted_by(orig_mem, m_spec, pr.offset as int, n, p_spec)) by {
            assert forall|i: int| 0 <= i < n implies
                #[trigger] spec_at(m_spec, pr.offset as int, i) == spec_at(orig_mem, pr.offset as int, p_spec[i])
            by {
                let idx = pr.offset as int + i;
                assert(!(kr.offset as int <= idx && idx < kr.offset as int + n));
                assert(!(tr.offset as int <= idx && idx < tr.offset as int + n));
            };
        };
    }
    assert(spec_strict_sorted_kt(m_spec, kr.offset as int, tr.offset as int, n)) by {
        assert forall|a: int, b: int| 0 <= a < b < n implies
            #[trigger] spec_kt_lt(m_spec, kr.offset as int, tr.offset as int, a, b)
        by {
            assert(spec_kt_orig_lt(orig_mem, kr.offset as int, p_spec[a], p_spec[b]));
            assert(spec_at(m_spec, kr.offset as int, a) == spec_at(orig_mem, kr.offset as int, p_spec[a]));
            assert(spec_at(m_spec, kr.offset as int, b) == spec_at(orig_mem, kr.offset as int, p_spec[b]));
            assert(spec_at(m_spec, tr.offset as int, a) == p_spec[a]);
            assert(spec_at(m_spec, tr.offset as int, b) == p_spec[b]);
        };
    };
    lemma_stable_sort_unique(
        orig_mem, final_mem, m_spec,
        kr.offset as int, pr.offset as int, tr.offset as int,
        n, has_payload, perm_exec, p_spec,
    );
    assert forall|idx: int| 0 <= idx < orig_mem.len() implies final_mem[idx] == m_spec[idx] by {
        if kr.offset as int <= idx && idx < kr.offset as int + n {
            let k = idx - kr.offset as int;
            assert(spec_at(final_mem, kr.offset as int, k) == spec_at(m_spec, kr.offset as int, k));
        } else if tr.offset as int <= idx && idx < tr.offset as int + n {
            let k = idx - tr.offset as int;
            assert(spec_at(final_mem, tr.offset as int, k) == spec_at(m_spec, tr.offset as int, k));
        } else if has_payload && pr.offset as int <= idx && idx < pr.offset as int + n {
            let k = idx - pr.offset as int;
            assert(spec_at(final_mem, pr.offset as int, k) == spec_at(m_spec, pr.offset as int, k));
        } else {
            assert(final_mem[idx] == orig_mem[idx]);
            assert(m_spec[idx] == orig_mem[idx]);
        }
    };
}

fn exec_single_op_array_complex(
    op: OpV1,
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    fuel_ex: bool,
) -> (steps: u64)
    requires
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions@),
        matches!(
            op,
            OpV1::Gather { .. } | OpV1::Scatter { .. } | OpV1::Compact { .. } | OpV1::SortBy { .. }
        ),
    ensures ({
        let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: fuel_ex };
        let fin = spec_step_op(op, regions@, st0);
        &&& final(mem)@ =~= fin.mem
        &&& final(regs)@ =~= fin.regs
        &&& fin.fuel_exhausted == fuel_ex
        &&& steps as nat == spec_op_exec_steps(op, regions@, st0)
        &&& steps as nat <= spec_op_single_work(op, regions@)
    }),
{
    let ghost orig_mem = mem@;
    match op {
        OpV1::Gather { dst, table, idx } => {
            let dr = regions[dst as usize];
            let tr = regions[table as usize];
            let ir = regions[idx as usize];
            proof {
                assert(dst != table && dst != idx);
                assert(spec_regions_disjoint_pair(dr, tr));
                assert(spec_regions_disjoint_pair(dr, ir));
            }
            exec_gather_region(mem, dr.offset, dr.len, tr.offset, tr.len, ir.offset, ir.len)
        }
        OpV1::Scatter { dst, idx, val } => {
            let dr = regions[dst as usize];
            let ir = regions[idx as usize];
            let vr = regions[val as usize];
            proof {
                assert(dst != idx && dst != val);
                assert(spec_regions_disjoint_pair(dr, ir));
                assert(spec_regions_disjoint_pair(dr, vr));
            }
            exec_scatter_region(mem, dr, ir, vr)
        }
        OpV1::Compact { dst, dst_len_reg, src, mask } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            let mr = regions[mask as usize];
            proof {
                assert(dst != src && dst != mask);
                assert(spec_regions_disjoint_pair(dr, sr));
                assert(spec_regions_disjoint_pair(dr, mr));
            }
            let (out_n, steps) = exec_compact_region(mem, dr, sr, mr);
            regs[dst_len_reg as usize] = out_n as i64;
            steps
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
            let (actual_steps, perm_exec) = sort_region_stable(mem, kr.offset, kr.len, pr.offset, tr.offset, has_payload);
            proof {
                lemma_sortby_exec_matches_spec(orig_mem, mem@, kr, pr, tr, has_payload, perm_exec@);
            }
            actual_steps
        }
        _ => {
            proof { assert(false); }
            0u64
        }
    }
}

fn exec_single_op(
    op: OpV1,
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    fuel_ex: bool,
) -> (steps: u64)
    requires
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_op_wf_indices(op),
        spec_op_wf_regions(op, regions@),
        !matches!(op, OpV1::If { .. } | OpV1::Repeat { .. }),
    ensures ({
        let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: fuel_ex };
        let fin = spec_step_op(op, regions@, st0);
        &&& final(mem)@ =~= fin.mem
        &&& final(regs)@ =~= fin.regs
        &&& fin.fuel_exhausted == fuel_ex
        &&& final(mem).len() == old(mem).len()
        &&& spec_arena_frame(regions@, old(mem)@, final(mem)@, spec_op_writes_mask(op))
        &&& spec_unmasked_preserved(regions@, old(mem)@, final(mem)@, spec_op_writes_mask(op))
        &&& spec_regs_frame(old(regs)@, final(regs)@, spec_op_reg_writes_mask(op))
        &&& steps as nat == spec_op_exec_steps(op, regions@, st0)
        &&& steps as nat <= spec_op_single_work(op, regions@)
    }),
{
    let ghost st0 = V1State { mem: mem@, regs: regs@, fuel_exhausted: fuel_ex };
    let steps = match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. } => exec_single_op_scalar_mem(op, regions, mem, regs, fuel_ex),
        OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. } => exec_single_op_array_basic(op, regions, mem, regs, fuel_ex),
        OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. } => exec_single_op_array_complex(op, regions, mem, regs, fuel_ex),
        OpV1::If { .. } | OpV1::Repeat { .. } => {
            proof { assert(false); }
            0u64
        }
    };
    proof {
        lemma_step_op_preserves_wf_and_frame(op, regions@, st0);
    }
    steps
}

proof fn lemma_if_exec_frames(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    start: int,
    t_start: int,
    t_end: int,
    e_end: int,
    end: int,
    lo: int,
    hi: int,
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    r0: Seq<i64>,
    r1: Seq<i64>,
    r2: Seq<i64>,
)
    requires
        0 <= start < t_start <= t_end <= e_end <= end <= prog.len(),
        t_start == start + 1,
        prog[start] matches OpV1::If { then_len, else_len, .. }
            && t_end == t_start + then_len as int && e_end == t_end + else_len as int,
        (lo == t_start && hi == t_end) || (lo == t_end && hi == e_end),
        spec_regions_wf(regions, m0.len() as int),
        spec_slice_wf(prog, start, end),
        spec_arena_frame(regions, m0, m1, spec_slice_writes(prog, lo, hi)),
        spec_arena_frame(regions, m1, m2, spec_slice_writes(prog, e_end, end)),
        spec_regs_frame(r0, r1, spec_slice_reg_writes(prog, lo, hi)),
        spec_regs_frame(r1, r2, spec_slice_reg_writes(prog, e_end, end)),
    ensures
        spec_arena_frame(regions, m0, m2, spec_slice_writes(prog, start, end)),
        spec_unmasked_preserved(regions, m0, m2, spec_slice_writes(prog, start, end)),
        spec_regs_frame(r0, r2, spec_slice_reg_writes(prog, start, end)),
{
    let w_all = spec_slice_writes(prog, start, end);
    let w_t = spec_slice_writes(prog, t_start, t_end);
    let w_e = spec_slice_writes(prog, t_end, e_end);
    let w_r = spec_slice_writes(prog, e_end, end);
    lemma_slice_writes_split(prog, t_start, t_end, end);
    lemma_slice_writes_split(prog, t_end, e_end, end);
    assert(w_all == (0u16 | (w_t | (w_e | w_r))));
    assert((w_t & (!w_all)) == 0u16 && (w_e & (!w_all)) == 0u16 && (w_r & (!w_all)) == 0u16)
        by (bit_vector) requires w_all == (0u16 | (w_t | (w_e | w_r)));

    let rw_all = spec_slice_reg_writes(prog, start, end);
    let rw_t = spec_slice_reg_writes(prog, t_start, t_end);
    let rw_e = spec_slice_reg_writes(prog, t_end, e_end);
    let rw_r = spec_slice_reg_writes(prog, e_end, end);
    lemma_slice_reg_writes_split(prog, t_start, t_end, end);
    lemma_slice_reg_writes_split(prog, t_end, e_end, end);
    assert(rw_all == (0u32 | (rw_t | (rw_e | rw_r))));
    assert((rw_t & (!rw_all)) == 0u32 && (rw_e & (!rw_all)) == 0u32 && (rw_r & (!rw_all)) == 0u32)
        by (bit_vector) requires rw_all == (0u32 | (rw_t | (rw_e | rw_r)));

    let w_br = spec_slice_writes(prog, lo, hi);
    let rw_br = spec_slice_reg_writes(prog, lo, hi);
    lemma_arena_frame_trans(regions, m0, m1, m2, w_br, w_r, w_all);
    lemma_regs_frame_trans(r0, r1, r2, rw_br, rw_r, rw_all);
    lemma_arena_frame_implies_unmasked_preserved(regions, m0, m2, w_all);
}

proof fn lemma_repeat_exec_frames(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    start: int,
    b_start: int,
    b_end: int,
    end: int,
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    r0: Seq<i64>,
    r1: Seq<i64>,
    r2: Seq<i64>,
)
    requires
        0 <= start < b_start <= b_end <= end <= prog.len(),
        b_start == start + 1,
        prog[start] matches OpV1::Repeat { body_len, .. } && b_end == b_start + body_len as int,
        spec_regions_wf(regions, m0.len() as int),
        spec_slice_wf(prog, start, end),
        spec_arena_frame(regions, m0, m1, spec_slice_writes(prog, b_start, b_end)),
        spec_arena_frame(regions, m1, m2, spec_slice_writes(prog, b_end, end)),
        spec_regs_frame(r0, r1, spec_slice_reg_writes(prog, b_start, b_end)),
        spec_regs_frame(r1, r2, spec_slice_reg_writes(prog, b_end, end)),
    ensures
        spec_arena_frame(regions, m0, m2, spec_slice_writes(prog, start, end)),
        spec_unmasked_preserved(regions, m0, m2, spec_slice_writes(prog, start, end)),
        spec_regs_frame(r0, r2, spec_slice_reg_writes(prog, start, end)),
{
    let w_all = spec_slice_writes(prog, start, end);
    let w_body = spec_slice_writes(prog, b_start, b_end);
    let w_r = spec_slice_writes(prog, b_end, end);
    lemma_slice_writes_split(prog, b_start, b_end, end);
    assert(w_all == (0u16 | (w_body | w_r)));
    assert((w_body & (!w_all)) == 0u16 && (w_r & (!w_all)) == 0u16)
        by (bit_vector) requires w_all == (0u16 | (w_body | w_r));
    lemma_arena_frame_trans(regions, m0, m1, m2, w_body, w_r, w_all);
    lemma_arena_frame_implies_unmasked_preserved(regions, m0, m2, w_all);

    let rw_all = spec_slice_reg_writes(prog, start, end);
    let rw_body = spec_slice_reg_writes(prog, b_start, b_end);
    let rw_r = spec_slice_reg_writes(prog, b_end, end);
    lemma_slice_reg_writes_split(prog, b_start, b_end, end);
    assert(rw_all == (0u32 | (rw_body | rw_r)));
    assert((rw_body & (!rw_all)) == 0u32 && (rw_r & (!rw_all)) == 0u32)
        by (bit_vector) requires rw_all == (0u32 | (rw_body | rw_r));
    lemma_regs_frame_trans(r0, r1, r2, rw_body, rw_r, rw_all);
}

proof fn lemma_leaf_exec_frames(
    op: OpV1,
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    start: int,
    end: int,
    m0: Seq<i64>,
    m1: Seq<i64>,
    m2: Seq<i64>,
    r0: Seq<i64>,
    r1: Seq<i64>,
    r2: Seq<i64>,
)
    requires
        0 <= start < end <= prog.len(),
        prog[start] == op,
        !(op is If) && !(op is Repeat),
        spec_regions_wf(regions, m0.len() as int),
        spec_arena_frame(regions, m0, m1, spec_op_writes_mask(op)),
        spec_arena_frame(regions, m1, m2, spec_slice_writes(prog, start + 1, end)),
        spec_regs_frame(r0, r1, spec_op_reg_writes_mask(op)),
        spec_regs_frame(r1, r2, spec_slice_reg_writes(prog, start + 1, end)),
    ensures
        spec_arena_frame(regions, m0, m2, spec_slice_writes(prog, start, end)),
        spec_unmasked_preserved(regions, m0, m2, spec_slice_writes(prog, start, end)),
        spec_regs_frame(r0, r2, spec_slice_reg_writes(prog, start, end)),
{
    let w1 = spec_op_writes_mask(op);
    let w2 = spec_slice_writes(prog, start + 1, end);
    let w_all = w1 | w2;
    lemma_mask_or_contains_left(w1, w2);
    lemma_arena_frame_trans(regions, m0, m1, m2, w1, w2, w_all);
    lemma_arena_frame_implies_unmasked_preserved(regions, m0, m2, w_all);

    let rw1 = spec_op_reg_writes_mask(op);
    let rw2 = spec_slice_reg_writes(prog, start + 1, end);
    let rw_all = rw1 | rw2;
    lemma_reg_mask_or_contains_left(rw1, rw2);
    lemma_regs_frame_trans(r0, r1, r2, rw1, rw2, rw_all);
}

fn exec_repeat_body(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    b_start: usize,
    b_end: usize,
    cond_reg: u8,
    fuel: u32,
    work_limit: u64,
    fuel_ex: bool,
) -> (out: (u64, bool))
    requires
        b_start <= b_end <= prog.len(),
        (cond_reg as int) < MAX_REGS,
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_slice_wf(prog@, b_start as int, b_end as int),
        spec_slice_wf_regions(prog@, regions@, b_start as int, b_end as int),
        1nat + (fuel as nat) * (1nat + spec_slice_work(prog@, regions@, b_start as int, b_end as int))
            <= work_limit as nat,
    ensures ({
        let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: fuel_ex };
        let fin = spec_run_repeat(prog@, regions@, st0, b_start as int, b_end as int, cond_reg, fuel as nat);
        let wb = spec_slice_work(prog@, regions@, b_start as int, b_end as int);
        &&& final(mem)@ =~= fin.mem
        &&& final(regs)@ =~= fin.regs
        &&& out.1 == fin.fuel_exhausted
        &&& final(mem).len() == old(mem).len()
        &&& spec_arena_frame(regions@, old(mem)@, final(mem)@, spec_slice_writes(prog@, b_start as int, b_end as int))
        &&& spec_regs_frame(old(regs)@, final(regs)@, spec_slice_reg_writes(prog@, b_start as int, b_end as int))
        &&& out.0 as nat == 1nat + spec_run_repeat_steps(prog@, regions@, st0, b_start as int, b_end as int, cond_reg, fuel as nat)
        &&& out.0 as nat <= 1nat + (fuel as nat) * (1nat + wb)
    }),
    decreases b_end - b_start, 1nat,
{
    let ghost m0 = mem@;
    let ghost r0 = regs@;
    let mut iter: u32 = 0u32;
    let mut loop_steps: u64 = 1u64;
    let mut ex: bool = fuel_ex;
    let ghost wb = spec_slice_work(prog@, regions@, b_start as int, b_end as int);
    let ghost w_body = spec_slice_writes(prog@, b_start as int, b_end as int);
    let ghost rw_body = spec_slice_reg_writes(prog@, b_start as int, b_end as int);
    let ghost st_loop0 = V1State { mem: m0, regs: r0, fuel_exhausted: fuel_ex };
    let ghost target_loop_fin = spec_run_repeat(
        prog@, regions@, st_loop0, b_start as int, b_end as int, cond_reg, fuel as nat,
    );
    let ghost target_loop_steps = spec_run_repeat_steps(
        prog@, regions@, st_loop0, b_start as int, b_end as int, cond_reg, fuel as nat,
    );
    proof {
        lemma_run_repeat_steps_le_work(prog@, regions@, st_loop0, b_start as int, b_end as int, cond_reg, fuel as nat);
        if fuel > 0u32 {
            assert(wb <= work_limit as nat) by (nonlinear_arith)
                requires fuel > 0u32, 1nat + (fuel as nat) * (1nat + wb) <= work_limit as nat;
        }
    }
    while iter < fuel && regs[cond_reg as usize] != 0i64
        invariant
            mem.len() == m0.len(),
            0 <= iter <= fuel,
            b_start <= b_end <= prog.len(),
            (cond_reg as int) < MAX_REGS,
            spec_regions_wf(regions@, mem.len() as int),
            spec_slice_wf(prog@, b_start as int, b_end as int),
            spec_slice_wf_regions(prog@, regions@, b_start as int, b_end as int),
            wb == spec_slice_work(prog@, regions@, b_start as int, b_end as int),
            w_body == spec_slice_writes(prog@, b_start as int, b_end as int),
            rw_body == spec_slice_reg_writes(prog@, b_start as int, b_end as int),
            spec_arena_frame(regions@, m0, mem@, w_body),
            spec_regs_frame(r0, regs@, rw_body),
            spec_run_repeat(
                prog@, regions@, V1State { mem: mem@, regs: regs@, fuel_exhausted: ex },
                b_start as int, b_end as int, cond_reg, (fuel - iter) as nat,
            ) == target_loop_fin,
            loop_steps as nat + spec_run_repeat_steps(
                prog@, regions@, V1State { mem: mem@, regs: regs@, fuel_exhausted: ex },
                b_start as int, b_end as int, cond_reg, (fuel - iter) as nat,
            ) == 1nat + target_loop_steps,
            1nat + target_loop_steps <= 1nat + (fuel as nat) * (1nat + wb),
            1nat + (fuel as nat) * (1nat + wb) <= work_limit as nat,
            fuel > 0u32 ==> wb <= work_limit as nat,
        decreases fuel - iter,
    {
        let ghost m_pre = mem@;
        let ghost r_pre = regs@;
        let ghost st_pre = V1State { mem: mem@, regs: regs@, fuel_exhausted: ex };
        proof {
            assert(spec_reg_get(st_pre.regs, cond_reg) != 0i64);
            let st_mid = spec_run_slice(prog@, regions@, st_pre, b_start as int, b_end as int);
            assert(spec_run_repeat(
                prog@, regions@, st_mid, b_start as int, b_end as int, cond_reg, (fuel - iter - 1) as nat,
            ) == target_loop_fin);
            assert(spec_run_repeat_steps(
                prog@, regions@, st_pre, b_start as int, b_end as int, cond_reg, (fuel - iter) as nat,
            ) == 1nat
                + spec_run_slice_steps(prog@, regions@, st_pre, b_start as int, b_end as int)
                + spec_run_repeat_steps(
                    prog@, regions@, st_mid, b_start as int, b_end as int, cond_reg, (fuel - iter - 1) as nat,
                ));
        }
        let (s_b, ex_next) = exec_slice(prog, regions, mem, regs, b_start, b_end, work_limit, ex);
        ex = ex_next;
        proof {
            let st_post = V1State { mem: mem@, regs: regs@, fuel_exhausted: ex };
            let st_mid = spec_run_slice(prog@, regions@, st_pre, b_start as int, b_end as int);
            assert(st_post.mem =~= st_mid.mem && st_post.regs =~= st_mid.regs && st_post.fuel_exhausted == st_mid.fuel_exhausted);
            assert(st_post == st_mid);
            assert((w_body & (!w_body)) == 0u16) by (bit_vector);
            lemma_arena_frame_trans(regions@, m0, m_pre, mem@, w_body, w_body, w_body);
            assert((rw_body & (!rw_body)) == 0u32) by (bit_vector);
            lemma_regs_frame_trans(r0, r_pre, regs@, rw_body, rw_body, rw_body);
        }
        loop_steps = loop_steps + 1u64 + s_b;
        iter = iter + 1u32;
    }
    if regs[cond_reg as usize] != 0i64 {
        ex = true;
    }
    proof {
        let st_after_loop = V1State { mem: mem@, regs: regs@, fuel_exhausted: ex };
        assert(st_after_loop == target_loop_fin);
        assert(loop_steps as nat == 1nat + target_loop_steps);
    }
    (loop_steps, ex)
}

fn exec_slice(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    start: usize,
    end: usize,
    work_limit: u64,
    fuel_ex: bool,
) -> (out: (u64, bool))
    requires
        start <= end <= prog.len(),
        spec_regions_wf(regions@, old(mem).len() as int),
        spec_slice_wf(prog@, start as int, end as int),
        spec_slice_wf_regions(prog@, regions@, start as int, end as int),
        spec_slice_work(prog@, regions@, start as int, end as int) <= work_limit as nat,
    ensures ({
        let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: fuel_ex };
        let fin = spec_run_slice(prog@, regions@, st0, start as int, end as int);
        &&& final(mem)@ =~= fin.mem
        &&& final(regs)@ =~= fin.regs
        &&& out.1 == fin.fuel_exhausted
        &&& final(mem).len() == old(mem).len()
        &&& spec_arena_frame(
                regions@,
                old(mem)@,
                final(mem)@,
                spec_slice_writes(prog@, start as int, end as int),
            )
        &&& spec_unmasked_preserved(
                regions@,
                old(mem)@,
                final(mem)@,
                spec_slice_writes(prog@, start as int, end as int),
            )
        &&& spec_regs_frame(
                old(regs)@,
                final(regs)@,
                spec_slice_reg_writes(prog@, start as int, end as int),
            )
        &&& out.0 as nat == spec_run_slice_steps(prog@, regions@, st0, start as int, end as int)
        &&& out.0 as nat <= spec_slice_work(prog@, regions@, start as int, end as int)
    }),
    decreases end - start, 0nat,
{
    if start == end {
        return (0u64, fuel_ex);
    }
    let ghost m0 = mem@;
    let ghost r0 = regs@;
    let op = prog[start];
    match op {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as usize;
            let e_end = t_end + else_len as usize;
            let cond = regs[cond_reg as usize];
            let (lo, hi) = if cond != 0i64 { (t_start, t_end) } else { (t_end, e_end) };
            let (s_br, ex1) = exec_slice(prog, regions, mem, regs, lo, hi, work_limit, fuel_ex);
            let ghost m1 = mem@;
            let ghost r1 = regs@;
            let (s_rest, ex2) = exec_slice(prog, regions, mem, regs, e_end, end, work_limit, ex1);
            proof {
                lemma_if_exec_frames(
                    prog@, regions@, start as int, t_start as int, t_end as int, e_end as int, end as int,
                    lo as int, hi as int, m0, m1, mem@, r0, r1, regs@,
                );
            }
            (1u64 + s_br + s_rest, ex2)
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as usize;
            let (loop_steps, ex) = exec_repeat_body(
                prog, regions, mem, regs, b_start, b_end, cond_reg, fuel, work_limit, fuel_ex,
            );
            let ghost m1 = mem@;
            let ghost r1 = regs@;
            let (s_rest, ex_fin) = exec_slice(prog, regions, mem, regs, b_end, end, work_limit, ex);
            proof {
                lemma_repeat_exec_frames(
                    prog@, regions@, start as int, b_start as int, b_end as int, end as int,
                    m0, m1, mem@, r0, r1, regs@,
                );
            }
            (loop_steps + s_rest, ex_fin)
        }
        _ => {
            let s1 = exec_single_op(op, regions, mem, regs, fuel_ex);
            let ghost m1 = mem@;
            let ghost r1 = regs@;
            let (s2, ex2) = exec_slice(prog, regions, mem, regs, start + 1, end, work_limit, fuel_ex);
            proof {
                lemma_leaf_exec_frames(op, prog@, regions@, start as int, end as int, m0, m1, mem@, r0, r1, regs@);
            }
            (s1 + s2, ex2)
        }
    }
}

/// Gate-8 100% total entry point: validates & certifies `prog`, executes deterministically on
/// `(regions, mem, regs)`, and proves:
///   1. Exact admission/rejection (`res.ok <==> spec_cert_reject(...).is_none()`, `res.reject == spec_cert_reject(...)`)
///   2. Whole-program semantic refinement (`final(mem, regs, fuel_exhausted) == spec_run_prog(prog, regions, st0)`)
///   3. Zero panics / zero UB / total termination (all loops bounded by certified `work_bound`)
///   4. Exact Whole-Arena Frame (`spec_arena_frame`), Declared-Region Frame (`spec_unmasked_preserved`),
///      and Register Frame (`spec_regs_frame`)
///   5. Exact Independent Execution Charge (`res.steps == spec_run_prog_steps(...) <= cert.work_bound`)
///      and Model Parallel Span (`cert.model_parallel_span <= cert.work_bound`)
///   6. Zero state mutation and all-zero certificate on rejection (`!res.ok`)
pub fn exec_prog_v1(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
) -> (res: ExecResult)
    ensures
        final(mem).len() == old(mem).len(),
        res.ok <==> spec_cert_reject(prog@, regions@, old(mem).len() as int).is_none(),
        res.reject == spec_cert_reject(prog@, regions@, old(mem).len() as int),
        res.ok ==> ({
            let st0 = V1State { mem: old(mem)@, regs: old(regs)@, fuel_exhausted: false };
            let fin = spec_run_prog(prog@, regions@, st0);
            &&& final(mem)@ =~= fin.mem
            &&& final(regs)@ =~= fin.regs
            &&& res.fuel_exhausted == fin.fuel_exhausted
            &&& res.steps as nat == spec_run_prog_steps(prog@, regions@, st0)
            &&& res.steps <= res.cert.work_bound
            &&& res.cert.model_parallel_span <= res.cert.work_bound
            &&& res.cert.work_bound as nat == spec_slice_work(prog@, regions@, 0, prog.len() as int)
            &&& res.cert.model_parallel_span as nat == spec_slice_span(prog@, regions@, 0, prog.len() as int)
            &&& res.cert.writes_mask == spec_slice_writes(prog@, 0, prog.len() as int)
            &&& res.cert.reads_mask == spec_slice_reads(prog@, 0, prog.len() as int)
            &&& res.cert.reg_writes_mask == spec_slice_reg_writes(prog@, 0, prog.len() as int)
            &&& res.cert.reg_reads_mask == spec_slice_reg_reads(prog@, 0, prog.len() as int)
            &&& spec_arena_frame(regions@, old(mem)@, final(mem)@, res.cert.writes_mask)
            &&& spec_unmasked_preserved(regions@, old(mem)@, final(mem)@, res.cert.writes_mask)
            &&& spec_regs_frame(old(regs)@, final(regs)@, res.cert.reg_writes_mask)
        }),
        !res.ok ==> {
            &&& final(mem)@ == old(mem)@
            &&& final(regs)@ == old(regs)@
            &&& !res.fuel_exhausted
            &&& res.steps == 0u64
            &&& res.cert.reads_mask == 0u16
            &&& res.cert.writes_mask == 0u16
            &&& res.cert.reg_reads_mask == 0u32
            &&& res.cert.reg_writes_mask == 0u32
            &&& res.cert.work_bound == 0u64
            &&& res.cert.model_parallel_span == 0u64
        },
{
    match certify_prog_v1_checked(prog, regions, mem.len()) {
        Err(rej) => ExecResult {
            ok: false,
            reject: Some(rej),
            fuel_exhausted: false,
            steps: 0u64,
            cert: ProgCert {
                reads_mask: 0u16,
                writes_mask: 0u16,
                reg_reads_mask: 0u32,
                reg_writes_mask: 0u32,
                work_bound: 0u64,
                model_parallel_span: 0u64,
            },
        },
        Ok(cert) => {
            let (steps, fuel_exhausted) = exec_slice(prog, regions, mem, regs, 0, prog.len(), cert.work_bound, false);
            ExecResult {
                ok: true,
                reject: None,
                fuel_exhausted,
                steps,
                cert,
            }
        }
    }
}

} // verus! (interp)
} // mod interp

pub use self::reads_ni::*;
pub use self::interp::*;
} // mod sort_sem

pub use self::sort_sem::*;
} // mod base

pub use self::base::*;
