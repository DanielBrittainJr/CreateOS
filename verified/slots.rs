//! CreateOS v2 — M2b Formally Verified Smoke-Block Slot Admitter (`slots.rs`).
//!
//! Temporary M2b admission gate (replaced by general AVX2 `validator.rs` in M4a/M4b).
//! Formally proves (bidirectional `<==>`) that `admit_smoke_block` returns `true` iff:
//!   - `code.len() == SMOKE_BLOCK_SIZE` (34 bytes)
//!   - `count <= MAX_SMOKE_COUNT` (512 qwords = 4096 bytes = 1 single 4 KiB column page)
//!   - EVERY byte `code[j]` equals `smoke_block_byte_spec(j)` for all `0 <= j < 34`.
//!
//! Win64/efiapi signature: `extern "efiapi" fn(col_ptr: *mut u64, count: u64) -> u64`
//!   rcx = col_ptr (4 KiB page-aligned owner column buffer, count <= 512)
//!   rdx = count
//!   writes col[i] = 42 + 7 * i for i in 0..count, returns sum in rax.
//!
//! 100% Verus-proved `#![no_std]` pure Rust:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO floats
//!   - 100% Gate 8 total public API (ZERO `requires` on any `pub` exec fn)

#![no_std]

use vstd::prelude::*;

verus! {

pub const SMOKE_BLOCK_SIZE: usize = 34;
pub const MAX_SMOKE_COUNT: u64 = 512; // 512 * 8B = 4096B (fits inside single 4 KiB column page)

pub open spec fn smoke_block_byte_spec(idx: int) -> u8 {
    if idx == 0 { 0x31u8 }
    else if idx == 1 { 0xc0u8 }
    else if idx == 2 { 0x4du8 }
    else if idx == 3 { 0x31u8 }
    else if idx == 4 { 0xc0u8 }
    else if idx == 5 { 0x49u8 }
    else if idx == 6 { 0xc7u8 }
    else if idx == 7 { 0xc1u8 }
    else if idx == 8 { 0x2au8 }
    else if idx == 9 { 0x00u8 }
    else if idx == 10 { 0x00u8 }
    else if idx == 11 { 0x00u8 }
    else if idx == 12 { 0x49u8 }
    else if idx == 13 { 0x39u8 }
    else if idx == 14 { 0xd0u8 }
    else if idx == 15 { 0x73u8 }
    else if idx == 16 { 0x10u8 }
    else if idx == 17 { 0x4eu8 }
    else if idx == 18 { 0x89u8 }
    else if idx == 19 { 0x0cu8 }
    else if idx == 20 { 0xc1u8 }
    else if idx == 21 { 0x4cu8 }
    else if idx == 22 { 0x01u8 }
    else if idx == 23 { 0xc8u8 }
    else if idx == 24 { 0x49u8 }
    else if idx == 25 { 0x83u8 }
    else if idx == 26 { 0xc1u8 }
    else if idx == 27 { 0x07u8 }
    else if idx == 28 { 0x49u8 }
    else if idx == 29 { 0xffu8 }
    else if idx == 30 { 0xc0u8 }
    else if idx == 31 { 0xebu8 }
    else if idx == 32 { 0xebu8 }
    else { 0xc3u8 }
}

/// Exact x86-64 machine code for the M2b smoke block (Win64 ABI: rcx=ptr, rdx=count -> rax=sum).
/// Total (0 `requires`): returns `None` iff `idx >= SMOKE_BLOCK_SIZE`.
pub fn smoke_block_byte(idx: usize) -> (res: Option<u8>)
    ensures
        match res {
            Some(b) => idx < SMOKE_BLOCK_SIZE && b == smoke_block_byte_spec(idx as int),
            None => idx >= SMOKE_BLOCK_SIZE,
        }
{
    if idx >= SMOKE_BLOCK_SIZE {
        return None;
    }
    let b = match idx {
        0 => 0x31, 1 => 0xc0,
        2 => 0x4d, 3 => 0x31, 4 => 0xc0,
        5 => 0x49, 6 => 0xc7, 7 => 0xc1, 8 => 0x2a, 9 => 0x00, 10 => 0x00, 11 => 0x00,
        12 => 0x49, 13 => 0x39, 14 => 0xd0,
        15 => 0x73, 16 => 0x10,
        17 => 0x4e, 18 => 0x89, 19 => 0x0c, 20 => 0xc1,
        21 => 0x4c, 22 => 0x01, 23 => 0xc8,
        24 => 0x49, 25 => 0x83, 26 => 0xc1, 27 => 0x07,
        28 => 0x49, 29 => 0xff, 30 => 0xc0,
        31 => 0xeb, 32 => 0xeb,
        _ => 0xc3,
    };
    Some(b)
}

/// Checks whether a candidate block byte slice matches every byte of the admitted M2b smoke slot
/// and that `count` stays strictly within one 4 KiB column page (`count <= 512`).
pub fn admit_smoke_block(code: &[u8], count: u64) -> (ok: bool)
    ensures
        ok <==> (
            code.len() == SMOKE_BLOCK_SIZE
            && count <= MAX_SMOKE_COUNT
            && forall|j: int| 0 <= j < SMOKE_BLOCK_SIZE ==> code@[j] == smoke_block_byte_spec(j)
        ),
        ok ==> (count as int) * 8 <= 4096,
{
    if code.len() != SMOKE_BLOCK_SIZE || count > MAX_SMOKE_COUNT {
        return false;
    }
    let mut i: usize = 0;
    while i < SMOKE_BLOCK_SIZE
        invariant
            0 <= i <= SMOKE_BLOCK_SIZE,
            code.len() == SMOKE_BLOCK_SIZE,
            count <= MAX_SMOKE_COUNT,
            forall|j: int| 0 <= j < i ==> code@[j] == smoke_block_byte_spec(j),
        decreases SMOKE_BLOCK_SIZE - i,
    {
        match smoke_block_byte(i) {
            Some(expected) => {
                if code[i] != expected {
                    return false;
                }
            }
            None => return false,
        }
        i = i.wrapping_add(1);
    }
    true
}

/// Closed-form expected sum of `42 + 7*i` for `i in 0..count`:
/// `sum = 42 * count + 7 * count * (count - 1) / 2`.
/// Total (0 `requires`): returns `None` iff `count > MAX_SMOKE_COUNT`.
pub fn expected_smoke_checksum(count: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(sum) => {
                &&& count <= MAX_SMOKE_COUNT
                &&& (count == 0 ==> sum == 0)
                &&& (count > 0 ==> (sum as int) == 42 * (count as int) + 7 * (((count as int) * ((count as int) - 1)) / 2))
                &&& (count == 64 ==> sum == 16800)
                &&& (count == 512 ==> sum == 937216)
            }
            None => count > MAX_SMOKE_COUNT,
        }
{
    if count > MAX_SMOKE_COUNT {
        return None;
    }
    if count == 0 {
        return Some(0);
    }
    assert((count as int) * ((count - 1u64) as int) <= 512 * 511) by (nonlinear_arith)
        requires 1 <= count <= 512;
    let linear = count.wrapping_mul(42u64);
    let prod = count.wrapping_mul(count.wrapping_sub(1u64));
    let tri = prod / 2u64;
    Some(linear.wrapping_add(tri.wrapping_mul(7u64)))
}

} // verus!
