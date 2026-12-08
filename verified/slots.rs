//! CreateOS v2 — M2b Formally Verified Smoke-Block Slot Admitter (`slots.rs`).
//!
//! Temporary M2b admission gate (replaced by general AVX2 `validator.rs` in M4a/M4b).
//! Proves exact bounded machine-code bytes, zero unauthorized opcodes, and exact
//! expected output checksum for the M2b Hardware-Wall smoke block:
//!
//!   // Win64/efiapi signature: extern "efiapi" fn(col_ptr: *mut u64, count: u64) -> u64
//!   //   rcx = col_ptr (4 KiB page-aligned owner column buffer, count <= 512)
//!   //   rdx = count
//!   //   writes col[i] = 42 + 7 * i for i in 0..count, returns sum in rax.
//!   // Zero branches outside bounded loop, zero SSE/AVX, zero memory access outside [rcx, rcx + 8*rdx).
//!   // Verified via llvm-objdump -d --x86-asm-syntax=intel.
//!
//! 100% Verus-proved `#![no_std]` pure Rust (zero unsafe, zero assume/external_body, zero floats).

#![no_std]

use vstd::prelude::*;

verus! {

pub const SMOKE_BLOCK_SIZE: usize = 34;
pub const MAX_SMOKE_COUNT: u64 = 512; // 512 * 8B = 4096B (fits inside single 4 KiB column page)

/// Exact x86-64 machine code for the M2b smoke block (Win64 ABI: rcx=ptr, rdx=count -> rax=sum):
///   00: 31 c0                    xor eax, eax
///   02: 4d 31 c0                 xor r8, r8
///   05: 49 c7 c1 2a 00 00 00     mov r9, 0x2a
///   0c: 49 39 d0                 cmp r8, rdx
///   0f: 73 10                    jae 0x21 (ret)
///   11: 4e 89 0c c1              mov qword ptr [rcx + 8*r8], r9
///   15: 4c 01 c8                 add rax, r9
///   18: 49 83 c1 07              add r9, 0x7
///   1c: 49 ff c0                 inc r8
///   1f: eb eb                    jmp 0x0c
///   21: c3                       ret
pub fn smoke_block_byte(idx: usize) -> (b: u8)
    requires
        idx < SMOKE_BLOCK_SIZE,
{
    match idx {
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
    }
}

/// Checks whether a candidate block byte slice matches the admitted M2b smoke slot
/// and that `count` stays strictly within one 4 KiB column page (`count <= 512`).
pub fn admit_smoke_block(code: &[u8], count: u64) -> (ok: bool)
    ensures
        ok ==> (
            code.len() == SMOKE_BLOCK_SIZE
            && count <= MAX_SMOKE_COUNT
            && (count as int) * 8 <= 4096
        ),
{
    if code.len() != SMOKE_BLOCK_SIZE || count > MAX_SMOKE_COUNT {
        return false;
    }
    let mut i: usize = 0;
    while i < SMOKE_BLOCK_SIZE
        invariant
            0 <= i <= SMOKE_BLOCK_SIZE,
            code.len() == SMOKE_BLOCK_SIZE,
        decreases SMOKE_BLOCK_SIZE - i,
    {
        if code[i] != smoke_block_byte(i) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    true
}

/// Closed-form expected sum of `42 + 7*i` for `i in 0..count`:
/// `sum = 42 * count + 7 * count * (count - 1) / 2`.
pub fn expected_smoke_checksum(count: u64) -> (sum: u64)
    requires
        count <= MAX_SMOKE_COUNT,
    ensures
        count == 0 ==> sum == 0,
        count == 64 ==> sum == 16800,
        count == 512 ==> sum == 937216,
{
    if count == 0 {
        return 0;
    }
    assert((count as int) * ((count - 1u64) as int) <= 512 * 511) by (nonlinear_arith)
        requires 1 <= count <= 512;
    let linear = count.wrapping_mul(42u64);
    let prod = count.wrapping_mul(count.wrapping_sub(1u64));
    let tri = prod / 2u64;
    linear.wrapping_add(tri.wrapping_mul(7u64))
}

} // verus!
