//! CreateOS v2 — Step 7 / Step 8A Formally Verified Narrow Ring-3 IR v1 x86-64 Code Generator
//! (`verified/block_emit_v1.rs`).
//!
//! Compiles a verified straight-line data-parallel subset of `block_ir_v1::OpV1` directly to
//! deterministic x86-64 Ring-3 machine bytes targeting CreateOS's Win64 / KPTI Ring-3 ABI:
//!   - `RCX` = user virtual address of read-only `AttemptCtxV1` (`region_ptrs: [u64; 16]` at
//!             bytes `0..128`, `scalar_out_ptr: u64` at byte `128`)
//!   - `RDX` = checked row count `nrows` (all active regions share uniform length `nrows`)
//!   - Single dispatch with `sub rsp, 304`. The 19*16-byte frame preserves Win64 entry
//!     RSP ≡ 8 (mod 16). There are no nested calls or aligned 16-byte SSE operations.
//!     Slots `0..32` hold scalar IR registers at `[rsp + r*8]`. Slots `32..38` are private scratch
//!     used by `Q16MulWide` to spill/restore `RCX` and 32-bit limbs), zero callee-saved register
//!     clobbers (uses only volatile `RAX, RCX, R8, R9, R10, R11`), `add rsp, 304`, and exactly one
//!     final `ud2` (`0x0F 0x0B`) at the exact final 2 bytes.
//!
//! Supported Ring-3 v1 subset (`spec_prog_v1_subset_ok`):
//!   - `SetConst { dst, val }` + `Fill { dst, val_reg }` broadcast
//!   - `MapUn { dst, src, op }` for `Copy | Neg | BitNot | LogNot`
//!   - `MapBin { dst, a, b, op }` for `Add | Sub | Mul | And | Or | Xor | Eq | LtS | LtU | Q16MulWide`
//!     (`Q16MulWide` compiles to an exact 4-limb 128-bit floor-downward product using only
//!     existing `validator.rs` scalar ALU/shift/imul opcodes — zero `validator.rs` changes!)
//!   - `MapSelect { dst, cond, t, f }` (branchless `cmovne`, in-place aliasing allowed)
//!   - `Reduce { dst_reg, src, op: RedOp::Add }` + checked scalar output port (`[rcx + 128]`)
//!
//! Guarantees formally proved in Verus (100% `#![no_std]`, zero `unsafe`, zero `assume`,
//! zero `admit`, zero `external_body`, zero `rlimit`, 100% Gate 8 total `pub` API):
//!   1. **Zero TCB Expansion (`emit_v1_ring3`):** every emitted byte stream is admitted by
//!      `validator::validate_block` (`spec_stream_valid`, `spec_stream_branches_aligned`,
//!      `!uses_avx2`, final 2 bytes `0x0F 0x0B`, exact `digest` & `sha256`).
//!   2. **Read-Only Input Confinement:** statically rejects any program whose `writes_mask`
//!      intersects `ro_input_mask`, and proves emitted execution leaves every region outside
//!      `writes_mask` bit-identical.
//!   3. **Byte-Level Abstract x86-64 Refinement (`lemma_emit_v1_exec_refines_ir_v1`) & Multi-Chunk
//!      Composition (`lemma_emit_v1_multi_chunk_refines_ir_v1`, `lemma_emit_v1_two_chunk_refines_ir_v1`):**
//!      executing the exact emitted bytes on the byte-decoded x86-64 state machine (`V1X86State`,
//!      with explicit tagged `rcx: Val64` checked on `[rcx + disp32]`, tagged `stack: Seq<Val64>`,
//!      symbolic region/port pointers `Val64::RegionPtr`/`ScalarOutPtr`/`CtxPtr`, and explicit
//!      `flags_valid: bool` liveness discipline) from ANY arbitrary volatile GPRs, flags, and
//!      304-byte stack frame terminates cleanly at `ud2`, restores `RSP` and `RCX == CtxPtr`,
//!      preserves `RDX`, matches `block_ir_v1::spec_run_prog` bit-for-bit on every memory cell
//!      (including exact 128-bit floor-downward `Q16MulWide`), writes the exact `export_scalar_reg`
//!      value to `scalar_out`, and composes cleanly across any sequence of verified chunks.
//!   4. **Emitter Completeness, Universal Validator Admission & Exact Byte/Insn Accounting:**
//!      proves exact per-op and whole-program byte and instruction counts (`spec_prog_byte_count <= 4096`
//!      and `spec_prog_insn_count <= 512` enforced explicitly with `EmitV1Err::ProgramTooLarge`),
//!      proves `emit_prog_bytes_exec` never overflows, exposes exact equality against
//!      `block_ir_v1::spec_slice_{reads,writes,reg_reads,reg_writes}`, proves
//!      `lemma_emit_v1_universally_admitted` directly against `validator`'s open specifications,
//!      and combines it with `validator::validate_block`'s proved completeness to guarantee
//!      `emit_v1_ring3(...).is_ok() <==> spec_prog_v1_subset_ok(...)` (retaining runtime validation
//!      while formally proving neither `BufferOverflow` nor `ValidatorRejected` can occur).
//!   - Trusted Hardware / Harness Boundary: concrete virtual-address layout of `AttemptCtxV1`,
//!     hardware MMU RO/RW/RX page permissions, and the Win64/KPTI trampoline ABI (scalar-only
//!     body, zero nested calls, zero XMM/SEH unwind) are enforced outside this pure-Rust crate
//!     by the host harness (`blockc/src/main.rs`) and bare-metal kernel HAL.

#![no_std]

extern crate block_ir_v1;
extern crate sha256;
extern crate validator;

mod emit_core {
use block_ir_v1::{
    op_reads_mask, op_reg_reads_mask, op_reg_writes_mask, op_writes_mask, reg_bit,
    spec_op_reads_mask, spec_op_reg_reads_mask, spec_op_reg_writes_mask, spec_op_writes_mask,
    spec_reg_bit, spec_slice_reads, spec_slice_reg_reads, spec_slice_reg_writes, spec_slice_writes,
    BinOpV1, OpV1, RedOp, UnOpV1, MAX_REGIONS, MAX_REGS,
};
use validator::{MAX_BLOCK_BYTES, MAX_BLOCK_INSNS};
use vstd::prelude::*;

verus! {

// ============================================================================
// Constants & Types
// ============================================================================

/// Per-chunk op cap. Separate byte and instruction checks enforce <= 4096 bytes and <= 512 instructions.
pub const MAX_V1_EMIT_OPS: usize = 32;

/// Maximum emitted code bytes (one 4 KiB `U_RX` page).
pub const MAX_V1_EMIT_BYTES: usize = MAX_BLOCK_BYTES;

/// Byte offset of `scalar_out_ptr` inside read-only `AttemptCtxV1` (`[rcx + 128]`).
pub const ATTEMPT_CTX_SCALAR_OUT_OFF: u32 = 128u32;

/// Stack frame slots: `0..32` hold IR scalar registers `r0..r31`; `32..38` hold private `Q16MulWide` scratch.
pub const V1_STACK_SLOTS: usize = 38;

/// V1_FRAME_BYTES = 304 = 19*16 preserves Win64 entry RSP ≡ 8 (mod 16).
/// No nested calls or aligned 16-byte SSE operations are emitted.
pub const V1_FRAME_BYTES: u32 = 304u32;

/// Private stack scratch offsets for `Q16MulWide` (slots `32..37`, disjoint from IR scalar regs `0..31`).
pub const SCRATCH_RCX_OFF: u32 = 256u32;
pub const SCRATCH_A0_OFF: u32 = 264u32;
pub const SCRATCH_A1_OFF: u32 = 272u32;
pub const SCRATCH_B0_OFF: u32 = 280u32;
pub const SCRATCH_B1_OFF: u32 = 288u32;
pub const SCRATCH_ACC_OFF: u32 = 296u32;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EmitV1Err {
    EmptyProgram,
    TooManyOps,
    ProgramTooLarge,
    UnsupportedOp,
    InvalidIndex,
    UninitializedScalarReg,
    WritesReadOnlyRegion,
    InvalidScalarExport,
    BufferOverflow,
    ValidatorRejected,
}

fn slice_prefix(buf: &[u8; MAX_V1_EMIT_BYTES], len: usize) -> (s: &[u8])
    requires len <= MAX_V1_EMIT_BYTES,
    ensures s@ =~= buf@.subrange(0, len as int),
{
    vstd::slice::slice_subrange(buf.as_slice(), 0, len)
}

fn slice_prefix_dyn(buf: &[u8], len: usize) -> (s: &[u8])
    requires len <= buf.len(),
    ensures s@ =~= buf@.subrange(0, len as int),
{
    vstd::slice::slice_subrange(buf, 0, len)
}

// ============================================================================
// Section 1: Narrow Ring-3 IR v1 Subset Predicate
// ============================================================================

pub open spec fn spec_unop_v1_supported(op: UnOpV1) -> bool {
    matches!(op, UnOpV1::Copy | UnOpV1::Neg | UnOpV1::BitNot | UnOpV1::LogNot)
}

pub open spec fn spec_binop_v1_supported(op: BinOpV1) -> bool {
    matches!(
        op,
        BinOpV1::Add
            | BinOpV1::Sub
            | BinOpV1::Mul
            | BinOpV1::And
            | BinOpV1::Or
            | BinOpV1::Xor
            | BinOpV1::Eq
            | BinOpV1::LtS
            | BinOpV1::LtU
            | BinOpV1::Q16MulWide
    )
}

pub open spec fn spec_op_v1_supported(op: OpV1) -> bool {
    match op {
        OpV1::SetConst { dst, .. } => (dst as int) < MAX_REGS,
        OpV1::Fill { dst, val_reg } => (dst as int) < MAX_REGIONS && (val_reg as int) < MAX_REGS,
        OpV1::MapUn { dst, src, op: uop } =>
            (dst as int) < MAX_REGIONS && (src as int) < MAX_REGIONS && spec_unop_v1_supported(uop),
        OpV1::MapBin { dst, a, b, op: bop } =>
            (dst as int) < MAX_REGIONS && (a as int) < MAX_REGIONS && (b as int) < MAX_REGIONS
                && spec_binop_v1_supported(bop),
        OpV1::MapSelect { dst, cond, t, f } =>
            (dst as int) < MAX_REGIONS && (cond as int) < MAX_REGIONS
                && (t as int) < MAX_REGIONS && (f as int) < MAX_REGIONS,
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } =>
            (dst_reg as int) < MAX_REGS && (src as int) < MAX_REGIONS,
        _ => false,
    }
}

/// Bitmask of scalar registers guaranteed initialized after executing `prog[0..k)`.
pub open spec fn spec_init_regs_after(prog: Seq<OpV1>, k: int) -> u32
    decreases k,
{
    if k <= 0 || k > prog.len() {
        0u32
    } else {
        spec_init_regs_after(prog, k - 1) | spec_op_reg_writes_mask(prog[k - 1])
    }
}

pub open spec fn spec_op_regs_initialized(op: OpV1, init_mask: u32) -> bool {
    (spec_op_reg_reads_mask(op) & (!init_mask)) == 0u32
}

pub open spec fn spec_op_byte_count(op: OpV1) -> nat {
    match op {
        OpV1::SetConst { .. } => 18nat,
        OpV1::Fill { .. } => 39nat,
        OpV1::MapUn { op: uop, .. } => match uop {
            UnOpV1::Copy => 42nat,
            UnOpV1::Neg => 51nat,
            UnOpV1::BitNot => 55nat,
            UnOpV1::LogNot => 62nat,
            _ => 0nat,
        },
        OpV1::MapBin { op: bop, .. } => match bop {
            BinOpV1::Add | BinOpV1::Sub | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => 53nat,
            BinOpV1::Mul => 54nat,
            BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => 67nat,
            BinOpV1::Q16MulWide => 217nat,
            _ => 0nat,
        },
        OpV1::MapSelect { .. } => 72nat,
        OpV1::Reduce { op: RedOp::Add, .. } => 42nat,
        _ => 0nat,
    }
}

pub open spec fn spec_ops_prefix_byte_count(prog: Seq<OpV1>, k: int) -> nat
    decreases k,
{
    if k <= 0 || k > prog.len() {
        0nat
    } else {
        spec_ops_prefix_byte_count(prog, k - 1) + spec_op_byte_count(prog[k - 1])
    }
}

pub open spec fn spec_prog_byte_count(prog: Seq<OpV1>, has_scalar_export: bool) -> nat {
    7nat + spec_ops_prefix_byte_count(prog, prog.len() as int) + (if has_scalar_export { 18nat } else { 0nat }) + 9nat
}

pub open spec fn spec_op_insn_count(op: OpV1) -> nat {
    match op {
        OpV1::SetConst { .. } => 2nat,
        OpV1::Fill { .. } => 8nat,
        OpV1::MapUn { op: uop, .. } => match uop {
            UnOpV1::Copy => 9nat,
            UnOpV1::Neg => 12nat,
            UnOpV1::BitNot => 11nat,
            UnOpV1::LogNot => 13nat,
            _ => 0nat,
        },
        OpV1::MapBin { op: bop, .. } => match bop {
            BinOpV1::Add | BinOpV1::Sub | BinOpV1::Mul | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => 11nat,
            BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => 13nat,
            BinOpV1::Q16MulWide => 38nat,
            _ => 0nat,
        },
        OpV1::MapSelect { .. } => 15nat,
        OpV1::Reduce { op: RedOp::Add, .. } => 9nat,
        _ => 0nat,
    }
}

pub open spec fn spec_ops_prefix_insn_count(prog: Seq<OpV1>, k: int) -> nat
    decreases k,
{
    if k <= 0 || k > prog.len() {
        0nat
    } else {
        spec_ops_prefix_insn_count(prog, k - 1) + spec_op_insn_count(prog[k - 1])
    }
}

pub open spec fn spec_prog_insn_count(prog: Seq<OpV1>, has_scalar_export: bool) -> nat {
    1nat + spec_ops_prefix_insn_count(prog, prog.len() as int) + (if has_scalar_export { 3nat } else { 0nat }) + 2nat
}

pub open spec fn spec_prog_v1_subset_ok(
    prog: Seq<OpV1>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
) -> bool {
    &&& 1 <= prog.len() <= MAX_V1_EMIT_OPS
    &&& forall|i: int| 0 <= i < prog.len() ==> {
        &&& spec_op_v1_supported(#[trigger] prog[i])
        &&& (spec_op_writes_mask(prog[i]) & ro_input_mask) == 0u16
        &&& spec_op_regs_initialized(prog[i], spec_init_regs_after(prog, i))
    }
    &&& (has_scalar_export ==> (
        (export_scalar_reg as int) < MAX_REGS
        && (spec_init_regs_after(prog, prog.len() as int) & spec_reg_bit(export_scalar_reg)) != 0u32
    ))
    &&& spec_prog_byte_count(prog, has_scalar_export) <= MAX_V1_EMIT_BYTES as nat
    &&& spec_prog_insn_count(prog, has_scalar_export) <= MAX_BLOCK_INSNS as nat
}

fn op_byte_count(op: OpV1) -> (v: usize)
    requires spec_op_v1_supported(op),
    ensures v as nat == spec_op_byte_count(op),
{
    match op {
        OpV1::SetConst { .. } => 18usize,
        OpV1::Fill { .. } => 39usize,
        OpV1::MapUn { op: uop, .. } => match uop {
            UnOpV1::Copy => 42usize,
            UnOpV1::Neg => 51usize,
            UnOpV1::BitNot => 55usize,
            UnOpV1::LogNot => 62usize,
            _ => 0usize,
        },
        OpV1::MapBin { op: bop, .. } => match bop {
            BinOpV1::Add | BinOpV1::Sub | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => 53usize,
            BinOpV1::Mul => 54usize,
            BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => 67usize,
            BinOpV1::Q16MulWide => 217usize,
            _ => 0usize,
        },
        OpV1::MapSelect { .. } => 72usize,
        OpV1::Reduce { op: RedOp::Add, .. } => 42usize,
        _ => 0usize,
    }
}

fn op_insn_count(op: OpV1) -> (v: usize)
    requires spec_op_v1_supported(op),
    ensures v as nat == spec_op_insn_count(op),
{
    match op {
        OpV1::SetConst { .. } => 2usize,
        OpV1::Fill { .. } => 8usize,
        OpV1::MapUn { op: uop, .. } => match uop {
            UnOpV1::Copy => 9usize,
            UnOpV1::Neg => 12usize,
            UnOpV1::BitNot => 11usize,
            UnOpV1::LogNot => 13usize,
            _ => 0usize,
        },
        OpV1::MapBin { op: bop, .. } => match bop {
            BinOpV1::Add | BinOpV1::Sub | BinOpV1::Mul | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => 11usize,
            BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => 13usize,
            BinOpV1::Q16MulWide => 38usize,
            _ => 0usize,
        },
        OpV1::MapSelect { .. } => 15usize,
        OpV1::Reduce { op: RedOp::Add, .. } => 9usize,
        _ => 0usize,
    }
}

fn check_op_v1_supported(op: OpV1) -> (res: Result<(), EmitV1Err>)
    ensures
        res.is_ok() <==> spec_op_v1_supported(op),
        match res {
            Ok(()) => true,
            Err(e) => e != EmitV1Err::BufferOverflow && e != EmitV1Err::ValidatorRejected,
        },
{
    match op {
        OpV1::SetConst { dst, .. } =>
            if (dst as usize) < MAX_REGS { Ok(()) } else { Err(EmitV1Err::InvalidIndex) },
        OpV1::Fill { dst, val_reg } =>
            if (dst as usize) < MAX_REGIONS && (val_reg as usize) < MAX_REGS {
                Ok(())
            } else {
                Err(EmitV1Err::InvalidIndex)
            },
        OpV1::MapUn { dst, src, op: uop } => {
            if (dst as usize) >= MAX_REGIONS || (src as usize) >= MAX_REGIONS {
                Err(EmitV1Err::InvalidIndex)
            } else {
                match uop {
                    UnOpV1::Copy | UnOpV1::Neg | UnOpV1::BitNot | UnOpV1::LogNot => Ok(()),
                    _ => Err(EmitV1Err::UnsupportedOp),
                }
            }
        }
        OpV1::MapBin { dst, a, b, op: bop } => {
            if (dst as usize) >= MAX_REGIONS || (a as usize) >= MAX_REGIONS || (b as usize) >= MAX_REGIONS {
                Err(EmitV1Err::InvalidIndex)
            } else {
                match bop {
                    BinOpV1::Add
                    | BinOpV1::Sub
                    | BinOpV1::Mul
                    | BinOpV1::And
                    | BinOpV1::Or
                    | BinOpV1::Xor
                    | BinOpV1::Eq
                    | BinOpV1::LtS
                    | BinOpV1::LtU
                    | BinOpV1::Q16MulWide => Ok(()),
                    _ => Err(EmitV1Err::UnsupportedOp),
                }
            }
        }
        OpV1::MapSelect { dst, cond, t, f } => {
            if (dst as usize) < MAX_REGIONS
                && (cond as usize) < MAX_REGIONS
                && (t as usize) < MAX_REGIONS
                && (f as usize) < MAX_REGIONS
            {
                Ok(())
            } else {
                Err(EmitV1Err::InvalidIndex)
            }
        }
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } => {
            if (dst_reg as usize) < MAX_REGS && (src as usize) < MAX_REGIONS {
                Ok(())
            } else {
                Err(EmitV1Err::InvalidIndex)
            }
        }
        _ => Err(EmitV1Err::UnsupportedOp),
    }
}

// ============================================================================
// Section 2: Exact Mathematical Byte Specification (1-to-1 with Exec Emitter)
// ============================================================================

pub open spec fn spec_le32(v: u32) -> Seq<u8> {
    seq![
        (v & 0xFFu32) as u8,
        ((v >> 8u32) & 0xFFu32) as u8,
        ((v >> 16u32) & 0xFFu32) as u8,
        ((v >> 24u32) & 0xFFu32) as u8,
    ]
}

pub open spec fn spec_le64(v: u64) -> Seq<u8> {
    seq![
        (v & 0xFFu64) as u8,
        ((v >> 8u64) & 0xFFu64) as u8,
        ((v >> 16u64) & 0xFFu64) as u8,
        ((v >> 24u64) & 0xFFu64) as u8,
        ((v >> 32u64) & 0xFFu64) as u8,
        ((v >> 40u64) & 0xFFu64) as u8,
        ((v >> 48u64) & 0xFFu64) as u8,
        ((v >> 56u64) & 0xFFu64) as u8,
    ]
}

/// Prologue: `sub rsp, 304` (7 bytes).
pub open spec fn spec_emit_prologue() -> Seq<u8> {
    seq![0x48u8, 0x81u8, 0xECu8] + spec_le32(V1_FRAME_BYTES)
}

/// Epilogue: `add rsp, 304; ud2` (9 bytes).
pub open spec fn spec_emit_epilogue() -> Seq<u8> {
    seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES) + seq![0x0Fu8, 0x0Bu8]
}

/// `mov rax, imm64` (10 bytes).
pub open spec fn spec_emit_mov_rax_imm64(val: i64) -> Seq<u8> {
    seq![0x48u8, 0xB8u8] + spec_le64(val as u64)
}

/// `mov [rsp + r*8], rax` (8 bytes).
pub open spec fn spec_emit_store_reg(r: u8) -> Seq<u8> {
    seq![0x48u8, 0x89u8, 0x84u8, 0x24u8] + spec_le32(((r as int) * 8) as u32)
}

/// `mov rax, [rsp + r*8]` (8 bytes).
pub open spec fn spec_emit_load_reg(r: u8) -> Seq<u8> {
    seq![0x48u8, 0x8Bu8, 0x84u8, 0x24u8] + spec_le32(((r as int) * 8) as u32)
}

/// `mov r9/r10/r11, [rcx + disp32]` (7 bytes; modrm: r9=0x89, r10=0x91, r11=0x99).
pub open spec fn spec_emit_load_ctx_ptr(modrm: u8, disp32: u32) -> Seq<u8> {
    seq![0x4Cu8, 0x8Bu8, modrm] + spec_le32(disp32)
}

/// Loop wrapper around `body` (9-byte header + `body` + 8-byte latch):
///   `cmp r8, rdx; jae +(body.len + 8); <body>; inc r8; jmp -(body.len + 17)`
pub open spec fn spec_emit_row_loop(body: Seq<u8>) -> Seq<u8> {
    let skip_fwd: u32 = (body.len() + 8) as u32;
    let back_rel: u32 = (0u32).wrapping_sub((body.len() + 17) as u32);
    seq![0x49u8, 0x39u8, 0xD0u8, 0x0Fu8, 0x83u8]
        + spec_le32(skip_fwd)
        + body
        + seq![0x49u8, 0xFFu8, 0xC0u8, 0xE9u8]
        + spec_le32(back_rel)
}

#[verifier::opaque]
pub open spec fn spec_emit_unop_alu(uop: UnOpV1) -> Seq<u8> {
    match uop {
        UnOpV1::Copy => Seq::empty(),
        // xor r11, r11; sub r11, rax; mov rax, r11
        UnOpV1::Neg => seq![0x4Du8, 0x31u8, 0xDBu8, 0x49u8, 0x29u8, 0xC3u8, 0x4Cu8, 0x89u8, 0xD8u8],
        // mov r11, -1; xor rax, r11
        UnOpV1::BitNot => seq![0x49u8, 0xBBu8] + spec_le64(0xFFFF_FFFF_FFFF_FFFFu64) + seq![0x4Cu8, 0x31u8, 0xD8u8],
        // xor r11, r11; cmp rax, r11; mov rax, 0; sete al
        UnOpV1::LogNot => seq![0x4Du8, 0x31u8, 0xDBu8, 0x4Cu8, 0x39u8, 0xD8u8]
            + spec_emit_mov_rax_imm64(0i64)
            + seq![0x40u8, 0x0Fu8, 0x94u8, 0xC0u8],
        _ => Seq::empty(),
    }
}

#[verifier::opaque]
pub open spec fn spec_emit_binop_mem_r11(bop: BinOpV1) -> Seq<u8> {
    match bop {
        BinOpV1::Add => seq![0x4Bu8, 0x03u8, 0x04u8, 0xC3u8],
        BinOpV1::Sub => seq![0x4Bu8, 0x2Bu8, 0x04u8, 0xC3u8],
        BinOpV1::Mul => seq![0x4Bu8, 0x0Fu8, 0xAFu8, 0x04u8, 0xC3u8],
        BinOpV1::And => seq![0x4Bu8, 0x23u8, 0x04u8, 0xC3u8],
        BinOpV1::Or  => seq![0x4Bu8, 0x0Bu8, 0x04u8, 0xC3u8],
        BinOpV1::Xor => seq![0x4Bu8, 0x33u8, 0x04u8, 0xC3u8],
        BinOpV1::Eq  => seq![0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8]
            + spec_emit_mov_rax_imm64(0i64)
            + seq![0x40u8, 0x0Fu8, 0x94u8, 0xC0u8],
        BinOpV1::LtS => seq![0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8]
            + spec_emit_mov_rax_imm64(0i64)
            + seq![0x40u8, 0x0Fu8, 0x9Cu8, 0xC0u8],
        BinOpV1::LtU => seq![0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8]
            + spec_emit_mov_rax_imm64(0i64)
            + seq![0x40u8, 0x0Fu8, 0x92u8, 0xC0u8],
        _ => Seq::empty(),
    }
}

/// `mov/add [rsp + disp32], rax/rcx` or `mov/add rax/rcx, [rsp + disp32]` (8 bytes).
pub open spec fn spec_emit_stack_disp32(op: u8, modrm: u8, disp32: u32) -> Seq<u8> {
    seq![0x48u8, op, modrm, 0x24u8] + spec_le32(disp32)
}

/// `imul rax/rcx, [rsp + disp32]` (9 bytes; modrm: rax=0x84, rcx=0x8C).
pub open spec fn spec_emit_imul_stack(modrm: u8, disp32: u32) -> Seq<u8> {
    seq![0x48u8, 0x0Fu8, 0xAFu8, modrm, 0x24u8] + spec_le32(disp32)
}

/// `Q16MulWide` loop body part 1 (7 insns, 35 B): load `a`, split into `a0` (`s1`) and `a1` (`s2`).
#[verifier::opaque]
pub open spec fn spec_q16_part1() -> Seq<u8> {
    seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] // mov rax, [r10 + r8*8]
        + seq![0x48u8, 0x89u8, 0xC1u8] // mov rcx, rax
        + seq![0x48u8, 0xC1u8, 0xE1u8, 32u8] // shl rcx, 32
        + seq![0x48u8, 0xC1u8, 0xE9u8, 32u8] // shr rcx, 32
        + spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_A0_OFF) // mov [rsp+264], rcx
        + seq![0x48u8, 0xC1u8, 0xF8u8, 32u8] // sar rax, 32
        + spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_A1_OFF) // mov [rsp+272], rax
}

/// `Q16MulWide` loop body part 2 (7 insns, 35 B): load `b`, split into `b0` (`s3`) and `b1` (`s4`).
#[verifier::opaque]
pub open spec fn spec_q16_part2() -> Seq<u8> {
    seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC3u8] // mov rax, [r11 + r8*8]
        + seq![0x48u8, 0x89u8, 0xC1u8] // mov rcx, rax
        + seq![0x48u8, 0xC1u8, 0xE1u8, 32u8] // shl rcx, 32
        + seq![0x48u8, 0xC1u8, 0xE9u8, 32u8] // shr rcx, 32
        + spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_B0_OFF) // mov [rsp+280], rcx
        + seq![0x48u8, 0xC1u8, 0xF8u8, 32u8] // sar rax, 32
        + spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_B1_OFF) // mov [rsp+288], rax
}

/// `Q16MulWide` loop body part 3 (6 insns, 37 B): `s5 = ((a1 * b1) << 48) + ((a0 * b0) >>u 16)`.
#[verifier::opaque]
pub open spec fn spec_q16_part3() -> Seq<u8> {
    spec_emit_imul_stack(0x8Cu8, SCRATCH_A0_OFF) // imul rcx, [rsp+264]
        + seq![0x48u8, 0xC1u8, 0xE9u8, 16u8] // shr rcx, 16
        + spec_emit_imul_stack(0x84u8, SCRATCH_A1_OFF) // imul rax, [rsp+272]
        + seq![0x48u8, 0xC1u8, 0xE0u8, 48u8] // shl rax, 48
        + seq![0x48u8, 0x01u8, 0xC8u8] // add rax, rcx
        + spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_ACC_OFF) // mov [rsp+296], rax
}

/// `Q16MulWide` loop body part 4 (8 insns, 53 B): `((a0 * b1 + a1 * b0) << 16) + s5` -> `[r9 + r8*8]`.
#[verifier::opaque]
pub open spec fn spec_q16_part4() -> Seq<u8> {
    spec_emit_stack_disp32(0x8Bu8, 0x84u8, SCRATCH_A0_OFF) // mov rax, [rsp+264]
        + spec_emit_imul_stack(0x84u8, SCRATCH_B1_OFF) // imul rax, [rsp+288]
        + spec_emit_stack_disp32(0x8Bu8, 0x8Cu8, SCRATCH_A1_OFF) // mov rcx, [rsp+272]
        + spec_emit_imul_stack(0x8Cu8, SCRATCH_B0_OFF) // imul rcx, [rsp+280]
        + seq![0x48u8, 0x01u8, 0xC8u8] // add rax, rcx
        + seq![0x48u8, 0xC1u8, 0xE0u8, 16u8] // shl rax, 16
        + spec_emit_stack_disp32(0x03u8, 0x84u8, SCRATCH_ACC_OFF) // add rax, [rsp+296]
        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8] // mov [r9 + r8*8], rax
}

/// Full `Q16MulWide` loop body (28 insns, 160 B).
#[verifier::opaque]
pub open spec fn spec_emit_q16_mul_wide_body() -> Seq<u8> {
    spec_q16_part1() + spec_q16_part2() + spec_q16_part3() + spec_q16_part4()
}

/// Exact byte lengths of the opaque `Q16MulWide` sub-sequences.
pub proof fn lemma_q16_body_len()
    ensures
        spec_q16_part1().len() == 35,
        spec_q16_part2().len() == 35,
        spec_q16_part3().len() == 37,
        spec_q16_part4().len() == 53,
        spec_emit_q16_mul_wide_body().len() == 160,
{
    reveal(spec_q16_part1);
    reveal(spec_q16_part2);
    reveal(spec_q16_part3);
    reveal(spec_q16_part4);
    reveal(spec_emit_q16_mul_wide_body);
}

#[verifier::opaque]
pub open spec fn spec_emit_op(op: OpV1) -> Seq<u8> {
    match op {
        OpV1::SetConst { dst, val } =>
            spec_emit_mov_rax_imm64(val) + spec_emit_store_reg(dst),
        OpV1::Fill { dst, val_reg } =>
            spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32)
                + spec_emit_load_reg(val_reg)
                + seq![0x4Du8, 0x31u8, 0xC0u8] // xor r8, r8
                + spec_emit_row_loop(seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]), // mov [r9 + r8*8], rax
        OpV1::MapUn { dst, src, op: uop } =>
            spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32)
                + spec_emit_load_ctx_ptr(0x91u8, ((src as int) * 8) as u32)
                + seq![0x4Du8, 0x31u8, 0xC0u8] // xor r8, r8
                + spec_emit_row_loop(
                    seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] // mov rax, [r10 + r8*8]
                        + spec_emit_unop_alu(uop)
                        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8], // mov [r9 + r8*8], rax
                ),
        OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide } =>
            spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_RCX_OFF) // mov [rsp+256], rcx
                + spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32)
                + spec_emit_load_ctx_ptr(0x91u8, ((a as int) * 8) as u32)
                + spec_emit_load_ctx_ptr(0x99u8, ((b as int) * 8) as u32)
                + seq![0x4Du8, 0x31u8, 0xC0u8] // xor r8, r8
                + spec_emit_row_loop(spec_emit_q16_mul_wide_body())
                + spec_emit_stack_disp32(0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF), // mov rcx, [rsp+256]
        OpV1::MapBin { dst, a, b, op: bop } =>
            spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32)
                + spec_emit_load_ctx_ptr(0x91u8, ((a as int) * 8) as u32)
                + spec_emit_load_ctx_ptr(0x99u8, ((b as int) * 8) as u32)
                + seq![0x4Du8, 0x31u8, 0xC0u8] // xor r8, r8
                + spec_emit_row_loop(
                    seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] // mov rax, [r10 + r8*8]
                        + spec_emit_binop_mem_r11(bop)
                        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8], // mov [r9 + r8*8], rax
                ),
        OpV1::MapSelect { dst, cond, t, f } =>
            spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32)
                + seq![0x4Du8, 0x31u8, 0xC0u8] // xor r8, r8
                + spec_emit_row_loop(
                    spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
                        + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8] // mov r11, [r10 + r8*8]
                        + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
                        + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] // mov rax, [r10 + r8*8]
                        + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
                        + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8] // mov r10, [r10 + r8*8]
                        + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8] // cmp r11, 0
                        + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8] // cmovne rax, r10
                        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8], // mov [r9 + r8*8], rax
                ),
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } =>
            spec_emit_load_ctx_ptr(0x91u8, ((src as int) * 8) as u32)
                + seq![0x48u8, 0x31u8, 0xC0u8] // xor rax, rax
                + seq![0x4Du8, 0x31u8, 0xC0u8] // xor r8, r8
                + spec_emit_row_loop(seq![0x4Bu8, 0x03u8, 0x04u8, 0xC2u8]) // add rax, [r10 + r8*8]
                + spec_emit_store_reg(dst_reg),
        _ => Seq::empty(),
    }
}

pub open spec fn spec_emit_ops_prefix(prog: Seq<OpV1>, k: int) -> Seq<u8>
    decreases k,
{
    if k <= 0 || k > prog.len() {
        Seq::empty()
    } else {
        spec_emit_ops_prefix(prog, k - 1) + spec_emit_op(prog[k - 1])
    }
}

pub open spec fn spec_emit_scalar_export(has_export: bool, export_reg: u8) -> Seq<u8> {
    if has_export {
        // mov r10, [rcx + 128]; mov rax, [rsp + export_reg*8]; mov [r10], rax
        spec_emit_load_ctx_ptr(0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF)
            + spec_emit_load_reg(export_reg)
            + seq![0x49u8, 0x89u8, 0x02u8]
    } else {
        Seq::empty()
    }
}

/// Complete mathematical byte stream emitted for a narrow Ring-3 IR v1 program.
pub open spec fn spec_emit_prog_v1(
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
) -> Seq<u8> {
    spec_emit_prologue()
        + spec_emit_ops_prefix(prog, prog.len() as int)
        + spec_emit_scalar_export(has_scalar_export, export_scalar_reg)
        + spec_emit_epilogue()
}

pub const MAX_V1_OP_BYTES: usize = 217;
pub const MAX_V1_PROG_BOUND_BYTES: usize = MAX_V1_EMIT_BYTES;

pub proof fn lemma_unop_len(uop: UnOpV1)
    requires spec_unop_v1_supported(uop),
    ensures
        42 + spec_emit_unop_alu(uop).len() == spec_op_byte_count(OpV1::MapUn { dst: 0, src: 0, op: uop }),
        spec_emit_unop_alu(uop).len() <= 20,
{
    reveal(spec_emit_unop_alu);
}

pub proof fn lemma_binop_len(bop: BinOpV1)
    requires spec_binop_v1_supported(bop), !matches!(bop, BinOpV1::Q16MulWide),
    ensures
        49 + spec_emit_binop_mem_r11(bop).len() == spec_op_byte_count(OpV1::MapBin { dst: 0, a: 0, b: 0, op: bop }),
        spec_emit_binop_mem_r11(bop).len() <= 18,
{
    reveal(spec_emit_binop_mem_r11);
}

proof fn lemma_len_set_const(dst: u8, val: i64)
    ensures ({
        let op = OpV1::SetConst { dst, val };
        spec_emit_op(op).len() == spec_op_byte_count(op) && spec_emit_op(op).len() <= MAX_V1_OP_BYTES
    }),
{
    reveal(spec_emit_op);
}

proof fn lemma_len_fill(dst: u8, val_reg: u8)
    ensures ({
        let op = OpV1::Fill { dst, val_reg };
        spec_emit_op(op).len() == spec_op_byte_count(op) && spec_emit_op(op).len() <= MAX_V1_OP_BYTES
    }),
{
    reveal(spec_emit_op);
}

proof fn lemma_len_map_un(dst: u8, src: u8, uop: UnOpV1)
    requires spec_unop_v1_supported(uop),
    ensures ({
        let op = OpV1::MapUn { dst, src, op: uop };
        spec_emit_op(op).len() == spec_op_byte_count(op) && spec_emit_op(op).len() <= MAX_V1_OP_BYTES
    }),
{
    reveal(spec_emit_op);
    lemma_unop_len(uop);
}

proof fn lemma_len_map_bin(dst: u8, a: u8, b: u8, bop: BinOpV1)
    requires spec_binop_v1_supported(bop),
    ensures ({
        let op = OpV1::MapBin { dst, a, b, op: bop };
        spec_emit_op(op).len() == spec_op_byte_count(op) && spec_emit_op(op).len() <= MAX_V1_OP_BYTES
    }),
{
    reveal(spec_emit_op);
    if matches!(bop, BinOpV1::Q16MulWide) {
        lemma_q16_body_len();
    } else {
        lemma_binop_len(bop);
    }
}

proof fn lemma_len_map_select(dst: u8, cond: u8, t: u8, f: u8)
    ensures ({
        let op = OpV1::MapSelect { dst, cond, t, f };
        spec_emit_op(op).len() == spec_op_byte_count(op) && spec_emit_op(op).len() <= MAX_V1_OP_BYTES
    }),
{
    reveal(spec_emit_op);
}

proof fn lemma_len_reduce_add(dst_reg: u8, src: u8)
    ensures ({
        let op = OpV1::Reduce { dst_reg, src, op: RedOp::Add };
        spec_emit_op(op).len() == spec_op_byte_count(op) && spec_emit_op(op).len() <= MAX_V1_OP_BYTES
    }),
{
    reveal(spec_emit_op);
}

/// Exact emitted byte length for every supported op (`<= MAX_V1_OP_BYTES = 217`, tight on `Q16MulWide`).
pub proof fn lemma_emit_op_len_bound(op: OpV1)
    requires spec_op_v1_supported(op),
    ensures
        spec_emit_op(op).len() == spec_op_byte_count(op) as int,
        spec_emit_op(op).len() <= MAX_V1_OP_BYTES as int,
{
    match op {
        OpV1::SetConst { dst, val } => { lemma_len_set_const(dst, val); }
        OpV1::Fill { dst, val_reg } => { lemma_len_fill(dst, val_reg); }
        OpV1::MapUn { dst, src, op: uop } => { lemma_len_map_un(dst, src, uop); }
        OpV1::MapBin { dst, a, b, op: bop } => { lemma_len_map_bin(dst, a, b, bop); }
        OpV1::MapSelect { dst, cond, t, f } => { lemma_len_map_select(dst, cond, t, f); }
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } => { lemma_len_reduce_add(dst_reg, src); }
        _ => {}
    }
}

/// Exact whole-program byte length (`spec_emit_prog_v1.len() == spec_prog_byte_count`).
pub proof fn lemma_emit_prog_len_bound(
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
)
    requires
        1 <= prog.len() <= MAX_V1_EMIT_OPS,
        forall|k: int| 0 <= k < prog.len() ==> spec_op_v1_supported(#[trigger] prog[k]),
        spec_prog_byte_count(prog, has_scalar_export) <= MAX_V1_EMIT_BYTES as nat,
    ensures
        spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg).len()
            == spec_prog_byte_count(prog, has_scalar_export) as int,
        spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg).len()
            <= MAX_V1_PROG_BOUND_BYTES as int,
        MAX_V1_PROG_BOUND_BYTES <= MAX_V1_EMIT_BYTES,
{
    lemma_emit_ops_prefix_len_bound(prog, prog.len() as int);
}

proof fn lemma_emit_ops_prefix_len_bound(prog: Seq<OpV1>, k: int)
    requires
        0 <= k <= prog.len(),
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
    ensures
        spec_emit_ops_prefix(prog, k).len() == spec_ops_prefix_byte_count(prog, k) as int,
    decreases k,
{
    if k > 0 {
        lemma_emit_ops_prefix_len_bound(prog, k - 1);
        lemma_emit_op_len_bound(prog[k - 1]);
    }
}

proof fn lemma_ops_prefix_byte_count_mono(prog: Seq<OpV1>, j: int, n: int)
    requires 0 <= j <= n <= prog.len(),
    ensures spec_ops_prefix_byte_count(prog, j) <= spec_ops_prefix_byte_count(prog, n),
    decreases n - j,
{
    if j < n {
        lemma_ops_prefix_byte_count_mono(prog, j, n - 1);
    }
}

proof fn lemma_slice_masks_snoc_range(prog: Seq<OpV1>, start: int, end: int)
    requires 0 <= start <= end < prog.len(),
    ensures
        spec_slice_reads(prog, start, end + 1)
            == (spec_slice_reads(prog, start, end) | spec_op_reads_mask(prog[end])),
        spec_slice_writes(prog, start, end + 1)
            == (spec_slice_writes(prog, start, end) | spec_op_writes_mask(prog[end])),
        spec_slice_reg_reads(prog, start, end + 1)
            == (spec_slice_reg_reads(prog, start, end) | spec_op_reg_reads_mask(prog[end])),
        spec_slice_reg_writes(prog, start, end + 1)
            == (spec_slice_reg_writes(prog, start, end) | spec_op_reg_writes_mask(prog[end])),
    decreases end - start,
{
    if start == end {
        assert(spec_slice_reads(prog, end + 1, end + 1) == 0u16);
        assert(spec_slice_writes(prog, end + 1, end + 1) == 0u16);
        assert(spec_slice_reg_reads(prog, end + 1, end + 1) == 0u32);
        assert(spec_slice_reg_writes(prog, end + 1, end + 1) == 0u32);
        assert(spec_slice_reads(prog, end, end) == 0u16);
        assert(spec_slice_writes(prog, end, end) == 0u16);
        assert(spec_slice_reg_reads(prog, end, end) == 0u32);
        assert(spec_slice_reg_writes(prog, end, end) == 0u32);
        let r = spec_op_reads_mask(prog[end]);
        let w = spec_op_writes_mask(prog[end]);
        let rr = spec_op_reg_reads_mask(prog[end]);
        let rw = spec_op_reg_writes_mask(prog[end]);
        assert((r | 0u16) == (0u16 | r)) by (bit_vector);
        assert((w | 0u16) == (0u16 | w)) by (bit_vector);
        assert((rr | 0u32) == (0u32 | rr)) by (bit_vector);
        assert((rw | 0u32) == (0u32 | rw)) by (bit_vector);
    } else {
        lemma_slice_masks_snoc_range(prog, start + 1, end);
        let a1 = spec_op_reads_mask(prog[start]);
        let b1 = spec_slice_reads(prog, start + 1, end);
        let c1 = spec_op_reads_mask(prog[end]);
        assert((a1 | (b1 | c1)) == ((a1 | b1) | c1)) by (bit_vector);
        let a2 = spec_op_writes_mask(prog[start]);
        let b2 = spec_slice_writes(prog, start + 1, end);
        let c2 = spec_op_writes_mask(prog[end]);
        assert((a2 | (b2 | c2)) == ((a2 | b2) | c2)) by (bit_vector);
        let a3 = spec_op_reg_reads_mask(prog[start]);
        let b3 = spec_slice_reg_reads(prog, start + 1, end);
        let c3 = spec_op_reg_reads_mask(prog[end]);
        assert((a3 | (b3 | c3)) == ((a3 | b3) | c3)) by (bit_vector);
        let a4 = spec_op_reg_writes_mask(prog[start]);
        let b4 = spec_slice_reg_writes(prog, start + 1, end);
        let c4 = spec_op_reg_writes_mask(prog[end]);
        assert((a4 | (b4 | c4)) == ((a4 | b4) | c4)) by (bit_vector);
    }
}

} // verus! (emit_core specs & lemmas)

// ============================================================================
// Section 3: Exec Byte Emitter Helpers (Proved Bit-Exact to `spec_emit_prog_v1`)
// ============================================================================
pub mod bytes {
use super::*;
use block_ir_v1::{BinOpV1, OpV1, RedOp, UnOpV1, MAX_REGIONS, MAX_REGS};
use vstd::prelude::*;

verus! {

spec fn view_bytes(buf: Seq<u8>, len: usize) -> Seq<u8> {
    buf.subrange(0, len as int)
}

fn push_byte(buf: &mut [u8], len: &mut usize, b: u8) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) < old(buf).len(),
        ok ==> *final(len) == *old(len) + 1
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)).push(b),
        !ok ==> final(buf)@ =~= old(buf)@ && *final(len) == *old(len),
{
    if *len >= buf.len() {
        return false;
    }
    let pos = *len;
    buf[pos] = b;
    *len = pos + 1;
    true
}

fn push_slice(buf: &mut [u8], len: &mut usize, s: &[u8]) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + s.len() <= old(buf).len(),
        ok ==> *final(len) == *old(len) + s.len()
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + s@,
{
    if s.len() > buf.len() - *len {
        return false;
    }
    let ghost orig = view_bytes(buf@, *len);
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s.len(),
            buf.len() == old(buf).len(),
            *len <= buf.len(),
            *len + (s.len() - i) <= buf.len(),
            *len == *old(len) + i,
            view_bytes(buf@, *len) =~= orig + s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        let pushed = push_byte(buf, len, s[i]);
        proof {
            assert(pushed);
            assert(s@.subrange(0, i as int + 1) =~= s@.subrange(0, i as int).push(s@[i as int]));
        }
        i = i + 1;
    }
    proof {
        assert(s@.subrange(0, s.len() as int) =~= s@);
    }
    true
}

fn push_le32(buf: &mut [u8], len: &mut usize, v: u32) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 4 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 4
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_le32(v),
{
    let b0 = (v & 0xFFu32) as u8;
    let b1 = ((v >> 8u32) & 0xFFu32) as u8;
    let b2 = ((v >> 16u32) & 0xFFu32) as u8;
    let b3 = ((v >> 24u32) & 0xFFu32) as u8;
    let arr: [u8; 4] = [b0, b1, b2, b3];
    push_slice(buf, len, &arr)
}

fn push_le64(buf: &mut [u8], len: &mut usize, v: u64) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 8 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 8
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_le64(v),
{
    let arr: [u8; 8] = [
        (v & 0xFFu64) as u8,
        ((v >> 8u64) & 0xFFu64) as u8,
        ((v >> 16u64) & 0xFFu64) as u8,
        ((v >> 24u64) & 0xFFu64) as u8,
        ((v >> 32u64) & 0xFFu64) as u8,
        ((v >> 40u64) & 0xFFu64) as u8,
        ((v >> 48u64) & 0xFFu64) as u8,
        ((v >> 56u64) & 0xFFu64) as u8,
    ];
    push_slice(buf, len, &arr)
}

fn emit_mov_rax_imm64(buf: &mut [u8], len: &mut usize, val: i64) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 10 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 10
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_mov_rax_imm64(val),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x48u8, 0xB8u8]) { return false; }
    if !push_le64(buf, len, val as u64) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_mov_rax_imm64(val)); }
    true
}

fn emit_store_reg(buf: &mut [u8], len: &mut usize, r: u8) -> (ok: bool)
    requires *old(len) <= old(buf).len(), (r as int) < MAX_REGS,
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 8 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 8
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_store_reg(r),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x48u8, 0x89u8, 0x84u8, 0x24u8]) { return false; }
    if !push_le32(buf, len, (r as u32) * 8u32) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_store_reg(r)); }
    true
}

fn emit_load_reg(buf: &mut [u8], len: &mut usize, r: u8) -> (ok: bool)
    requires *old(len) <= old(buf).len(), (r as int) < MAX_REGS,
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 8 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 8
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_load_reg(r),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x48u8, 0x8Bu8, 0x84u8, 0x24u8]) { return false; }
    if !push_le32(buf, len, (r as u32) * 8u32) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_load_reg(r)); }
    true
}

fn emit_load_ctx_ptr(buf: &mut [u8], len: &mut usize, modrm: u8, disp32: u32) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 7 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 7
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_load_ctx_ptr(modrm, disp32),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x4Cu8, 0x8Bu8, modrm]) { return false; }
    if !push_le32(buf, len, disp32) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_load_ctx_ptr(modrm, disp32)); }
    true
}

fn emit_row_loop_from_slice(buf: &mut [u8], len: &mut usize, body: &[u8]) -> (ok: bool)
    requires *old(len) <= old(buf).len(), body.len() <= 256,
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + body.len() + 17 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + body.len() + 17
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_row_loop(body@),
{
    let ghost orig = view_bytes(buf@, *len);
    let skip_fwd: u32 = (body.len() as u32) + 8u32;
    let back_rel: u32 = (0u32).wrapping_sub((body.len() as u32) + 17u32);
    if !push_slice(buf, len, &[0x49u8, 0x39u8, 0xD0u8, 0x0Fu8, 0x83u8]) { return false; }
    if !push_le32(buf, len, skip_fwd) { return false; }
    if !push_slice(buf, len, body) { return false; }
    if !push_slice(buf, len, &[0x49u8, 0xFFu8, 0xC0u8, 0xE9u8]) { return false; }
    if !push_le32(buf, len, back_rel) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_row_loop(body@)); }
    true
}

fn emit_stack_disp32(buf: &mut [u8], len: &mut usize, op: u8, modrm: u8, disp32: u32) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 8 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 8
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_stack_disp32(op, modrm, disp32),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x48u8, op, modrm, 0x24u8]) { return false; }
    if !push_le32(buf, len, disp32) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_stack_disp32(op, modrm, disp32)); }
    true
}

fn emit_imul_stack(buf: &mut [u8], len: &mut usize, modrm: u8, disp32: u32) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        ok <==> *old(len) + 9 <= old(buf).len(),
        ok ==> *final(len) == *old(len) + 9
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_imul_stack(modrm, disp32),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x48u8, 0x0Fu8, 0xAFu8, modrm, 0x24u8]) { return false; }
    if !push_le32(buf, len, disp32) { return false; }
    proof { assert(view_bytes(buf@, *len) =~= orig + spec_emit_imul_stack(modrm, disp32)); }
    true
}

fn emit_q16_part1(buf: &mut [u8], len: &mut usize) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + 35 <= old(buf).len() ==> ok,
        ok ==> *final(len) == *old(len) + 35
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_q16_part1(),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0x89u8, 0xC1u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE1u8, 32u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE9u8, 32u8]) { return false; }
    if !emit_stack_disp32(buf, len, 0x89u8, 0x8Cu8, SCRATCH_A0_OFF) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xF8u8, 32u8]) { return false; }
    if !emit_stack_disp32(buf, len, 0x89u8, 0x84u8, SCRATCH_A1_OFF) { return false; }
    proof {
        reveal(spec_q16_part1);
        assert(view_bytes(buf@, *len) =~= orig + spec_q16_part1());
    }
    true
}

fn emit_q16_part2(buf: &mut [u8], len: &mut usize) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + 35 <= old(buf).len() ==> ok,
        ok ==> *final(len) == *old(len) + 35
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_q16_part2(),
{
    let ghost orig = view_bytes(buf@, *len);
    if !push_slice(buf, len, &[0x4Bu8, 0x8Bu8, 0x04u8, 0xC3u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0x89u8, 0xC1u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE1u8, 32u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE9u8, 32u8]) { return false; }
    if !emit_stack_disp32(buf, len, 0x89u8, 0x8Cu8, SCRATCH_B0_OFF) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xF8u8, 32u8]) { return false; }
    if !emit_stack_disp32(buf, len, 0x89u8, 0x84u8, SCRATCH_B1_OFF) { return false; }
    proof {
        reveal(spec_q16_part2);
        assert(view_bytes(buf@, *len) =~= orig + spec_q16_part2());
    }
    true
}

fn emit_q16_part3(buf: &mut [u8], len: &mut usize) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + 37 <= old(buf).len() ==> ok,
        ok ==> *final(len) == *old(len) + 37
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_q16_part3(),
{
    let ghost orig = view_bytes(buf@, *len);
    if !emit_imul_stack(buf, len, 0x8Cu8, SCRATCH_A0_OFF) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE9u8, 16u8]) { return false; }
    if !emit_imul_stack(buf, len, 0x84u8, SCRATCH_A1_OFF) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE0u8, 48u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0x01u8, 0xC8u8]) { return false; }
    if !emit_stack_disp32(buf, len, 0x89u8, 0x84u8, SCRATCH_ACC_OFF) { return false; }
    proof {
        reveal(spec_q16_part3);
        assert(view_bytes(buf@, *len) =~= orig + spec_q16_part3());
    }
    true
}

fn emit_q16_part4(buf: &mut [u8], len: &mut usize) -> (ok: bool)
    requires *old(len) <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + 53 <= old(buf).len() ==> ok,
        ok ==> *final(len) == *old(len) + 53
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_q16_part4(),
{
    let ghost orig = view_bytes(buf@, *len);
    if !emit_stack_disp32(buf, len, 0x8Bu8, 0x84u8, SCRATCH_A0_OFF) { return false; }
    if !emit_imul_stack(buf, len, 0x84u8, SCRATCH_B1_OFF) { return false; }
    if !emit_stack_disp32(buf, len, 0x8Bu8, 0x8Cu8, SCRATCH_A1_OFF) { return false; }
    if !emit_imul_stack(buf, len, 0x8Cu8, SCRATCH_B0_OFF) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0x01u8, 0xC8u8]) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0xC1u8, 0xE0u8, 16u8]) { return false; }
    if !emit_stack_disp32(buf, len, 0x03u8, 0x84u8, SCRATCH_ACC_OFF) { return false; }
    if !push_slice(buf, len, &[0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]) { return false; }
    proof {
        reveal(spec_q16_part4);
        assert(view_bytes(buf@, *len) =~= orig + spec_q16_part4());
    }
    true
}

fn emit_op_q16_mul_wide(buf: &mut [u8], len: &mut usize, dst: u8, a: u8, b: u8) -> (ok: bool)
    requires
        *old(len) <= old(buf).len(),
        (dst as int) < MAX_REGIONS,
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + 217 <= old(buf).len() ==> ok,
        ok ==> *final(len) == *old(len) + 217
            && view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len))
                + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }),
{
    let ghost orig = view_bytes(buf@, *len);
    if !emit_stack_disp32(buf, len, 0x89u8, 0x8Cu8, SCRATCH_RCX_OFF) { return false; }
    if !emit_load_ctx_ptr(buf, len, 0x89u8, (dst as u32) * 8u32) { return false; }
    if !emit_load_ctx_ptr(buf, len, 0x91u8, (a as u32) * 8u32) { return false; }
    if !emit_load_ctx_ptr(buf, len, 0x99u8, (b as u32) * 8u32) { return false; }
    if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xC0u8]) { return false; }
    let mut bbuf: [u8; 256] = [0u8; 256];
    let mut blen: usize = 0;
    if !emit_q16_part1(&mut bbuf, &mut blen) { return false; }
    if !emit_q16_part2(&mut bbuf, &mut blen) { return false; }
    if !emit_q16_part3(&mut bbuf, &mut blen) { return false; }
    if !emit_q16_part4(&mut bbuf, &mut blen) { return false; }
    proof {
        reveal(spec_emit_q16_mul_wide_body);
        assert(view_bytes(bbuf@, blen) =~= spec_emit_q16_mul_wide_body());
        assert(blen == 160);
    }
    let body_slice = slice_prefix_dyn(&bbuf, blen);
    if !emit_row_loop_from_slice(buf, len, body_slice) { return false; }
    if !emit_stack_disp32(buf, len, 0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }));
    }
    true
}

fn emit_unop_alu(buf: &mut [u8], len: &mut usize, uop: UnOpV1) -> (ok: bool)
    requires
        *old(len) == 4,
        old(buf).len() >= 256,
        spec_unop_v1_supported(uop),
    ensures
        final(buf).len() == old(buf).len(),
        ok,
        *final(len) == *old(len) + spec_emit_unop_alu(uop).len(),
        view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_unop_alu(uop),
{
    proof { reveal(spec_emit_unop_alu); }
    match uop {
        UnOpV1::Copy => {}
        UnOpV1::Neg => {
            if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xDBu8, 0x49u8, 0x29u8, 0xC3u8, 0x4Cu8, 0x89u8, 0xD8u8]) { return false; }
        }
        UnOpV1::BitNot => {
            if !push_slice(buf, len, &[0x49u8, 0xBBu8]) { return false; }
            if !push_le64(buf, len, 0xFFFF_FFFF_FFFF_FFFFu64) { return false; }
            if !push_slice(buf, len, &[0x4Cu8, 0x31u8, 0xD8u8]) { return false; }
        }
        UnOpV1::LogNot => {
            if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xDBu8, 0x4Cu8, 0x39u8, 0xD8u8]) { return false; }
            if !emit_mov_rax_imm64(buf, len, 0i64) { return false; }
            if !push_slice(buf, len, &[0x40u8, 0x0Fu8, 0x94u8, 0xC0u8]) { return false; }
        }
        _ => { return false; }
    }
    true
}

fn emit_op_map_un(buf: &mut [u8], len: &mut usize, dst: u8, src: u8, uop: UnOpV1) -> (ok: bool)
    requires *old(len) <= old(buf).len(), (dst as int) < MAX_REGIONS, (src as int) < MAX_REGIONS, spec_unop_v1_supported(uop),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + spec_op_byte_count(OpV1::MapUn { dst, src, op: uop }) <= old(buf).len() ==> ok,
        ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(OpV1::MapUn { dst, src, op: uop })
            && *final(len) == *old(len) + spec_op_byte_count(OpV1::MapUn { dst, src, op: uop }),
{
    let ghost orig = view_bytes(buf@, *len);
    if !emit_load_ctx_ptr(buf, len, 0x89u8, (dst as u32) * 8u32) { return false; }
    if !emit_load_ctx_ptr(buf, len, 0x91u8, (src as u32) * 8u32) { return false; }
    if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xC0u8]) { return false; }
    let mut bbuf: [u8; 256] = [0u8; 256];
    let mut blen: usize = 0;
    if !push_slice(&mut bbuf, &mut blen, &[0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]) { return false; }
    proof { lemma_unop_len(uop); }
    if !emit_unop_alu(&mut bbuf, &mut blen, uop) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]) { return false; }
    proof {
        assert(view_bytes(bbuf@, blen) =~=
            seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_unop_alu(uop)
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]);
    }
    let body_slice = slice_prefix_dyn(&bbuf, blen);
    if !emit_row_loop_from_slice(buf, len, body_slice) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(OpV1::MapUn { dst, src, op: uop }));
    }
    true
}

fn emit_binop_alu(buf: &mut [u8], len: &mut usize, bop: BinOpV1) -> (ok: bool)
    requires
        *old(len) == 4,
        old(buf).len() >= 256,
        spec_binop_v1_supported(bop),
        !matches!(bop, BinOpV1::Q16MulWide),
    ensures
        final(buf).len() == old(buf).len(),
        ok,
        *final(len) == *old(len) + spec_emit_binop_mem_r11(bop).len(),
        view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_binop_mem_r11(bop),
{
    proof { reveal(spec_emit_binop_mem_r11); }
    match bop {
        BinOpV1::Add => { if !push_slice(buf, len, &[0x4Bu8, 0x03u8, 0x04u8, 0xC3u8]) { return false; } }
        BinOpV1::Sub => { if !push_slice(buf, len, &[0x4Bu8, 0x2Bu8, 0x04u8, 0xC3u8]) { return false; } }
        BinOpV1::Mul => { if !push_slice(buf, len, &[0x4Bu8, 0x0Fu8, 0xAFu8, 0x04u8, 0xC3u8]) { return false; } }
        BinOpV1::And => { if !push_slice(buf, len, &[0x4Bu8, 0x23u8, 0x04u8, 0xC3u8]) { return false; } }
        BinOpV1::Or  => { if !push_slice(buf, len, &[0x4Bu8, 0x0Bu8, 0x04u8, 0xC3u8]) { return false; } }
        BinOpV1::Xor => { if !push_slice(buf, len, &[0x4Bu8, 0x33u8, 0x04u8, 0xC3u8]) { return false; } }
        BinOpV1::Eq  => {
            if !push_slice(buf, len, &[0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8]) { return false; }
            if !emit_mov_rax_imm64(buf, len, 0i64) { return false; }
            if !push_slice(buf, len, &[0x40u8, 0x0Fu8, 0x94u8, 0xC0u8]) { return false; }
        }
        BinOpV1::LtS => {
            if !push_slice(buf, len, &[0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8]) { return false; }
            if !emit_mov_rax_imm64(buf, len, 0i64) { return false; }
            if !push_slice(buf, len, &[0x40u8, 0x0Fu8, 0x9Cu8, 0xC0u8]) { return false; }
        }
        BinOpV1::LtU => {
            if !push_slice(buf, len, &[0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8]) { return false; }
            if !emit_mov_rax_imm64(buf, len, 0i64) { return false; }
            if !push_slice(buf, len, &[0x40u8, 0x0Fu8, 0x92u8, 0xC0u8]) { return false; }
        }
        _ => { return false; }
    }
    true
}

fn emit_op_map_bin(buf: &mut [u8], len: &mut usize, dst: u8, a: u8, b: u8, bop: BinOpV1) -> (ok: bool)
    requires
        *old(len) <= old(buf).len(),
        (dst as int) < MAX_REGIONS,
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        spec_binop_v1_supported(bop),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + spec_op_byte_count(OpV1::MapBin { dst, a, b, op: bop }) <= old(buf).len() ==> ok,
        ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop })
            && *final(len) == *old(len) + spec_op_byte_count(OpV1::MapBin { dst, a, b, op: bop }),
{
    if matches!(bop, BinOpV1::Q16MulWide) {
        return emit_op_q16_mul_wide(buf, len, dst, a, b);
    }
    let ghost orig = view_bytes(buf@, *len);
    if !emit_load_ctx_ptr(buf, len, 0x89u8, (dst as u32) * 8u32) { return false; }
    if !emit_load_ctx_ptr(buf, len, 0x91u8, (a as u32) * 8u32) { return false; }
    if !emit_load_ctx_ptr(buf, len, 0x99u8, (b as u32) * 8u32) { return false; }
    if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xC0u8]) { return false; }
    let mut bbuf: [u8; 256] = [0u8; 256];
    let mut blen: usize = 0;
    if !push_slice(&mut bbuf, &mut blen, &[0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]) { return false; }
    proof { lemma_binop_len(bop); }
    if !emit_binop_alu(&mut bbuf, &mut blen, bop) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]) { return false; }
    proof {
        assert(view_bytes(bbuf@, blen) =~=
            seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_binop_mem_r11(bop)
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]);
    }
    let body_slice = slice_prefix_dyn(&bbuf, blen);
    if !emit_row_loop_from_slice(buf, len, body_slice) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }));
    }
    true
}

fn emit_op_map_select(buf: &mut [u8], len: &mut usize, dst: u8, cond: u8, t: u8, f: u8) -> (ok: bool)
    requires
        *old(len) <= old(buf).len(),
        (dst as int) < MAX_REGIONS,
        (cond as int) < MAX_REGIONS,
        (t as int) < MAX_REGIONS,
        (f as int) < MAX_REGIONS,
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + 72 <= old(buf).len() ==> ok,
        ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(OpV1::MapSelect { dst, cond, t, f })
            && *final(len) == *old(len) + 72,
{
    let ghost orig = view_bytes(buf@, *len);
    if !emit_load_ctx_ptr(buf, len, 0x89u8, (dst as u32) * 8u32) { return false; }
    if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xC0u8]) { return false; }
    let mut bbuf: [u8; 256] = [0u8; 256];
    let mut blen: usize = 0;
    if !emit_load_ctx_ptr(&mut bbuf, &mut blen, 0x91u8, (cond as u32) * 8u32) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]) { return false; }
    if !emit_load_ctx_ptr(&mut bbuf, &mut blen, 0x91u8, (f as u32) * 8u32) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]) { return false; }
    if !emit_load_ctx_ptr(&mut bbuf, &mut blen, 0x91u8, (t as u32) * 8u32) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x49u8, 0x83u8, 0xFBu8, 0x00u8]) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]) { return false; }
    if !push_slice(&mut bbuf, &mut blen, &[0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]) { return false; }
    proof {
        assert(view_bytes(bbuf@, blen) =~=
            spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
                + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
                + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
                + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]);
    }
    let body_slice = slice_prefix_dyn(&bbuf, blen);
    if !emit_row_loop_from_slice(buf, len, body_slice) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(OpV1::MapSelect { dst, cond, t, f }));
    }
    true
}

fn emit_op_set_const(buf: &mut [u8], len: &mut usize, dst: u8, val: i64) -> (ok: bool)
    requires *old(len) <= old(buf).len(), spec_op_v1_supported(OpV1::SetConst { dst, val }),
    ensures ({
        let op = OpV1::SetConst { dst, val };
        &&& final(buf).len() == old(buf).len()
        &&& *final(len) <= final(buf).len()
        &&& *old(len) + spec_op_byte_count(op) <= old(buf).len() ==> ok
        &&& ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(op)
            && *final(len) == *old(len) + spec_op_byte_count(op)
    }),
{
    let ghost op = OpV1::SetConst { dst, val };
    let ghost orig = view_bytes(buf@, *len);
    if !emit_mov_rax_imm64(buf, len, val) { return false; }
    if !emit_store_reg(buf, len, dst) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(op));
    }
    true
}

fn emit_op_fill(buf: &mut [u8], len: &mut usize, dst: u8, val_reg: u8) -> (ok: bool)
    requires *old(len) <= old(buf).len(), spec_op_v1_supported(OpV1::Fill { dst, val_reg }),
    ensures ({
        let op = OpV1::Fill { dst, val_reg };
        &&& final(buf).len() == old(buf).len()
        &&& *final(len) <= final(buf).len()
        &&& *old(len) + spec_op_byte_count(op) <= old(buf).len() ==> ok
        &&& ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(op)
            && *final(len) == *old(len) + spec_op_byte_count(op)
    }),
{
    let ghost op = OpV1::Fill { dst, val_reg };
    let ghost orig = view_bytes(buf@, *len);
    if !emit_load_ctx_ptr(buf, len, 0x89u8, (dst as u32) * 8u32) { return false; }
    if !emit_load_reg(buf, len, val_reg) { return false; }
    if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xC0u8]) { return false; }
    let body: [u8; 4] = [0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    if !emit_row_loop_from_slice(buf, len, &body) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(op));
    }
    true
}

fn emit_op_reduce_add(buf: &mut [u8], len: &mut usize, dst_reg: u8, src: u8) -> (ok: bool)
    requires *old(len) <= old(buf).len(), spec_op_v1_supported(OpV1::Reduce { dst_reg, src, op: RedOp::Add }),
    ensures ({
        let op = OpV1::Reduce { dst_reg, src, op: RedOp::Add };
        &&& final(buf).len() == old(buf).len()
        &&& *final(len) <= final(buf).len()
        &&& *old(len) + spec_op_byte_count(op) <= old(buf).len() ==> ok
        &&& ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(op)
            && *final(len) == *old(len) + spec_op_byte_count(op)
    }),
{
    let ghost op = OpV1::Reduce { dst_reg, src, op: RedOp::Add };
    let ghost orig = view_bytes(buf@, *len);
    if !emit_load_ctx_ptr(buf, len, 0x91u8, (src as u32) * 8u32) { return false; }
    if !push_slice(buf, len, &[0x48u8, 0x31u8, 0xC0u8]) { return false; }
    if !push_slice(buf, len, &[0x4Du8, 0x31u8, 0xC0u8]) { return false; }
    let body: [u8; 4] = [0x4Bu8, 0x03u8, 0x04u8, 0xC2u8];
    if !emit_row_loop_from_slice(buf, len, &body) { return false; }
    if !emit_store_reg(buf, len, dst_reg) { return false; }
    proof {
        reveal(spec_emit_op);
        assert(view_bytes(buf@, *len) =~= orig + spec_emit_op(op));
    }
    true
}

fn emit_single_op_exec(buf: &mut [u8], len: &mut usize, op: OpV1) -> (ok: bool)
    requires *old(len) <= old(buf).len(), spec_op_v1_supported(op),
    ensures
        final(buf).len() == old(buf).len(),
        *final(len) <= final(buf).len(),
        *old(len) + spec_op_byte_count(op) <= old(buf).len() ==> ok,
        ok ==> view_bytes(final(buf)@, *final(len)) =~= view_bytes(old(buf)@, *old(len)) + spec_emit_op(op)
            && *final(len) == *old(len) + spec_op_byte_count(op),
{
    match op {
        OpV1::SetConst { dst, val } => emit_op_set_const(buf, len, dst, val),
        OpV1::Fill { dst, val_reg } => emit_op_fill(buf, len, dst, val_reg),
        OpV1::MapUn { dst, src, op: uop } => emit_op_map_un(buf, len, dst, src, uop),
        OpV1::MapBin { dst, a, b, op: bop } => emit_op_map_bin(buf, len, dst, a, b, bop),
        OpV1::MapSelect { dst, cond, t, f } => emit_op_map_select(buf, len, dst, cond, t, f),
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } => emit_op_reduce_add(buf, len, dst_reg, src),
        _ => false,
    }
}

fn emit_prog_bytes_into(
    prog: &[OpV1],
    has_scalar_export: bool,
    export_scalar_reg: u8,
    out_buf: &mut [u8; MAX_V1_EMIT_BYTES],
) -> (res: Result<usize, EmitV1Err>)
    requires
        1 <= prog.len() <= MAX_V1_EMIT_OPS,
        forall|k: int| 0 <= k < prog.len() ==> spec_op_v1_supported(#[trigger] prog@[k]),
        has_scalar_export ==> (export_scalar_reg as int) < MAX_REGS,
        spec_prog_byte_count(prog@, has_scalar_export) <= MAX_V1_EMIT_BYTES as nat,
    ensures
        res.is_ok(),
        match res {
            Ok(out_len) => {
                &&& out_len as nat == spec_prog_byte_count(prog@, has_scalar_export)
                &&& out_len <= MAX_V1_PROG_BOUND_BYTES
                &&& out_len <= MAX_V1_EMIT_BYTES
                &&& final(out_buf)@.subrange(0, out_len as int) =~= spec_emit_prog_v1(prog@, has_scalar_export, export_scalar_reg)
            }
            Err(_) => false,
        },
{
    let mut len: usize = 0;
    // Prologue: sub rsp, 304
    if !push_slice(out_buf, &mut len, &[0x48u8, 0x81u8, 0xECu8]) { return Err(EmitV1Err::BufferOverflow); }
    if !push_le32(out_buf, &mut len, V1_FRAME_BYTES) { return Err(EmitV1Err::BufferOverflow); }
    proof { assert(view_bytes(out_buf@, len) =~= spec_emit_prologue()); }

    let mut j: usize = 0;
    while j < prog.len()
        invariant
            0 <= j <= prog.len() <= MAX_V1_EMIT_OPS,
            spec_prog_byte_count(prog@, has_scalar_export) <= MAX_V1_EMIT_BYTES as nat,
            len as nat == 7nat + spec_ops_prefix_byte_count(prog@, j as int),
            len <= MAX_V1_EMIT_BYTES,
            forall|k: int| 0 <= k < prog.len() ==> spec_op_v1_supported(#[trigger] prog@[k]),
            view_bytes(out_buf@, len) =~= spec_emit_prologue() + spec_emit_ops_prefix(prog@, j as int),
        decreases prog.len() - j,
    {
        let ghost prev_ops = spec_emit_ops_prefix(prog@, j as int);
        proof {
            lemma_ops_prefix_byte_count_mono(prog@, j as int + 1, prog.len() as int);
        }
        if !emit_single_op_exec(out_buf, &mut len, prog[j]) {
            return Err(EmitV1Err::BufferOverflow);
        }
        proof {
            assert(spec_emit_ops_prefix(prog@, j as int + 1) =~= prev_ops + spec_emit_op(prog@[j as int]));
            assert(view_bytes(out_buf@, len) =~= spec_emit_prologue() + spec_emit_ops_prefix(prog@, j as int + 1));
        }
        j = j + 1;
    }

    if has_scalar_export {
        if !emit_load_ctx_ptr(out_buf, &mut len, 0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF) {
            return Err(EmitV1Err::BufferOverflow);
        }
        if !emit_load_reg(out_buf, &mut len, export_scalar_reg) {
            return Err(EmitV1Err::BufferOverflow);
        }
        if !push_slice(out_buf, &mut len, &[0x49u8, 0x89u8, 0x02u8]) {
            return Err(EmitV1Err::BufferOverflow);
        }
    }
    proof {
        assert(view_bytes(out_buf@, len) =~=
            spec_emit_prologue()
                + spec_emit_ops_prefix(prog@, prog.len() as int)
                + spec_emit_scalar_export(has_scalar_export, export_scalar_reg));
    }

    // Epilogue: add rsp, 304; ud2
    if !push_slice(out_buf, &mut len, &[0x48u8, 0x81u8, 0xC4u8]) { return Err(EmitV1Err::BufferOverflow); }
    if !push_le32(out_buf, &mut len, V1_FRAME_BYTES) { return Err(EmitV1Err::BufferOverflow); }
    if !push_slice(out_buf, &mut len, &[0x0Fu8, 0x0Bu8]) { return Err(EmitV1Err::BufferOverflow); }
    proof {
        assert(view_bytes(out_buf@, len) =~= spec_emit_prog_v1(prog@, has_scalar_export, export_scalar_reg));
    }
    Ok(len)
}

} // verus! (emit_core::bytes)

pub mod api {
use super::*;
use super::super::*;
use block_ir_v1::{
    op_reads_mask, op_reg_reads_mask, op_reg_writes_mask, op_writes_mask, reg_bit,
    spec_op_writes_mask, spec_slice_reads, spec_slice_reg_reads, spec_slice_reg_writes,
    spec_slice_writes, OpV1, MAX_REGS,
};
use sha256::{spec_sha256, Sha256Digest};
use validator::{
    spec_block_digest, spec_stream_branches_aligned, spec_stream_uses_avx2, spec_stream_valid,
    validate_block, MAX_BLOCK_INSNS,
};
use vstd::prelude::*;

verus! {

/// Emitted Ring-3 x86-64 code block produced by `emit_v1_ring3`.
pub struct EmittedV1Block {
    bytes: [u8; MAX_V1_EMIT_BYTES],
    len: usize,
    insn_count: usize,
    digest: u64,
    sha256: Sha256Digest,
    reads_mask: u16,
    writes_mask: u16,
    reg_reads_mask: u32,
    reg_writes_mask: u32,
    has_scalar_export: bool,
    export_scalar_reg: u8,
}

impl EmittedV1Block {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& 2 <= self.len <= MAX_V1_EMIT_BYTES
        &&& spec_stream_valid(self.bytes@.subrange(0, self.len as int), 0, MAX_BLOCK_INSNS as int)
        &&& spec_stream_branches_aligned(self.bytes@.subrange(0, self.len as int), 0)
        &&& !spec_stream_uses_avx2(self.bytes@.subrange(0, self.len as int), 0)
        &&& self.bytes@[self.len as int - 2] == 0x0Fu8
        &&& self.bytes@[self.len as int - 1] == 0x0Bu8
        &&& self.digest == spec_block_digest(self.bytes@.subrange(0, self.len as int))
        &&& self.sha256.words@ == spec_sha256(self.bytes@.subrange(0, self.len as int))
        &&& (self.has_scalar_export ==> (self.export_scalar_reg as int) < MAX_REGS)
    }

    pub closed spec fn spec_bytes(self) -> Seq<u8> {
        self.bytes@.subrange(0, self.len as int)
    }

    pub closed spec fn spec_len(self) -> usize { self.len }
    pub closed spec fn spec_insn_count(self) -> usize { self.insn_count }
    pub closed spec fn spec_digest(self) -> u64 { self.digest }
    pub closed spec fn spec_sha256(self) -> Sha256Digest { self.sha256 }
    pub closed spec fn spec_reads_mask(self) -> u16 { self.reads_mask }
    pub closed spec fn spec_writes_mask(self) -> u16 { self.writes_mask }
    pub closed spec fn spec_reg_reads_mask(self) -> u32 { self.reg_reads_mask }
    pub closed spec fn spec_reg_writes_mask(self) -> u32 { self.reg_writes_mask }
    pub closed spec fn spec_has_scalar_export(self) -> bool { self.has_scalar_export }
    pub closed spec fn spec_export_scalar_reg(self) -> u8 { self.export_scalar_reg }

    pub fn as_bytes(&self) -> (s: &[u8])
        ensures
            s@ =~= self.spec_bytes(),
            s.len() == self.spec_len(),
            s.len() >= 2,
            s@[s.len() - 2] == 0x0Fu8 && s@[s.len() - 1] == 0x0Bu8,
            spec_stream_valid(s@, 0, MAX_BLOCK_INSNS as int),
            spec_stream_branches_aligned(s@, 0),
            !spec_stream_uses_avx2(s@, 0),
    {
        proof { use_type_invariant(self); }
        slice_prefix(&self.bytes, self.len)
    }

    pub fn len(&self) -> (v: usize) ensures v == self.spec_len() { self.len }
    pub fn insn_count(&self) -> (v: usize) ensures v == self.spec_insn_count() { self.insn_count }
    pub fn digest(&self) -> (v: u64) ensures v == self.spec_digest() { self.digest }
    pub fn sha256(&self) -> (v: Sha256Digest) ensures v == self.spec_sha256() { self.sha256 }
    pub fn reads_mask(&self) -> (v: u16) ensures v == self.spec_reads_mask() { self.reads_mask }
    pub fn writes_mask(&self) -> (v: u16) ensures v == self.spec_writes_mask() { self.writes_mask }
    pub fn reg_reads_mask(&self) -> (v: u32) ensures v == self.spec_reg_reads_mask() { self.reg_reads_mask }
    pub fn reg_writes_mask(&self) -> (v: u32) ensures v == self.spec_reg_writes_mask() { self.reg_writes_mask }
    pub fn has_scalar_export(&self) -> (v: bool) ensures v == self.spec_has_scalar_export() { self.has_scalar_export }
    pub fn export_scalar_reg(&self) -> (v: u8) ensures v == self.spec_export_scalar_reg() { self.export_scalar_reg }
}

/// Compact metadata returned by zero-stack `emit_v1_ring3_into` (`< 96 B` on stack;
/// emitted bytes are written directly into caller-supplied static/BSS `[u8; MAX_V1_EMIT_BYTES]`).
#[derive(Copy, Clone)]
pub struct EmittedV1Meta {
    pub len: usize,
    pub insn_count: usize,
    pub digest: u64,
    pub sha256: Sha256Digest,
    pub reads_mask: u16,
    pub writes_mask: u16,
    pub reg_reads_mask: u32,
    pub reg_writes_mask: u32,
    pub has_scalar_export: bool,
    pub export_scalar_reg: u8,
}

/// Gate 8 total zero-stack public Ring-3 IR v1 compiler (`0` `requires`).
/// Writes verified, `validator::validate_block`-admitted x86-64 machine bytes directly into
/// caller-owned `out_buf` (avoiding any `4 KiB` stack allocation in bare-metal kernel contexts)
/// and proves the exact same completeness, mask, refinement, and admission guarantees as
/// `emit_v1_ring3`.
pub fn emit_v1_ring3_into(
    prog: &[OpV1],
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    out_buf: &mut [u8; MAX_V1_EMIT_BYTES],
) -> (res: Result<EmittedV1Meta, EmitV1Err>)
    ensures
        res.is_ok() <==> spec_prog_v1_subset_ok(prog@, ro_input_mask, has_scalar_export, export_scalar_reg),
        match res {
            Ok(meta) => {
                let b = final(out_buf)@.subrange(0, meta.len as int);
                &&& spec_prog_v1_subset_ok(prog@, ro_input_mask, has_scalar_export, export_scalar_reg)
                &&& 2 <= meta.len <= MAX_V1_PROG_BOUND_BYTES
                &&& meta.len <= MAX_V1_EMIT_BYTES
                &&& b =~= spec_emit_prog_v1(prog@, has_scalar_export, export_scalar_reg)
                &&& meta.len as nat == spec_prog_byte_count(prog@, has_scalar_export)
                &&& meta.reads_mask == spec_slice_reads(prog@, 0, prog.len() as int)
                &&& meta.writes_mask == spec_slice_writes(prog@, 0, prog.len() as int)
                &&& meta.reg_reads_mask == spec_slice_reg_reads(prog@, 0, prog.len() as int)
                &&& meta.reg_writes_mask == spec_slice_reg_writes(prog@, 0, prog.len() as int)
                &&& (meta.writes_mask & ro_input_mask) == 0u16
                &&& meta.has_scalar_export == has_scalar_export
                &&& meta.export_scalar_reg == export_scalar_reg
                &&& (meta.has_scalar_export ==> (meta.export_scalar_reg as int) < MAX_REGS)
                &&& spec_stream_valid(b, 0, MAX_BLOCK_INSNS as int)
                &&& spec_stream_branches_aligned(b, 0)
                &&& !spec_stream_uses_avx2(b, 0)
                &&& b[meta.len as int - 2] == 0x0Fu8
                &&& b[meta.len as int - 1] == 0x0Bu8
                &&& meta.digest == spec_block_digest(b)
                &&& meta.sha256.words@ == spec_sha256(b)
            }
            Err(e) => {
                &&& !spec_prog_v1_subset_ok(prog@, ro_input_mask, has_scalar_export, export_scalar_reg)
                &&& e != EmitV1Err::BufferOverflow
                &&& e != EmitV1Err::ValidatorRejected
                &&& final(out_buf)@ =~= old(out_buf)@
            }
        },
{
    if prog.len() == 0 {
        return Err(EmitV1Err::EmptyProgram);
    }
    if prog.len() > MAX_V1_EMIT_OPS {
        return Err(EmitV1Err::TooManyOps);
    }

    let mut reads_mask: u16 = 0;
    let mut writes_mask: u16 = 0;
    let mut reg_reads_mask: u32 = 0;
    let mut reg_writes_mask: u32 = 0;
    let mut total_bytes: usize = 16usize + if has_scalar_export { 18usize } else { 0usize };
    let mut total_insns: usize = 3usize + if has_scalar_export { 3usize } else { 0usize };
    proof {
        assert((0u16 & ro_input_mask) == 0u16) by (bit_vector);
    }
    let mut i: usize = 0;
    while i < prog.len()
        invariant
            0 <= i <= prog.len() <= MAX_V1_EMIT_OPS,
            reads_mask == spec_slice_reads(prog@, 0, i as int),
            writes_mask == spec_slice_writes(prog@, 0, i as int),
            reg_reads_mask == spec_slice_reg_reads(prog@, 0, i as int),
            reg_writes_mask == spec_slice_reg_writes(prog@, 0, i as int),
            reg_writes_mask == spec_init_regs_after(prog@, i as int),
            total_bytes as nat == 16nat + (if has_scalar_export { 18nat } else { 0nat })
                + spec_ops_prefix_byte_count(prog@, i as int),
            total_bytes <= 34 + i * MAX_V1_OP_BYTES,
            total_insns as nat == 3nat + (if has_scalar_export { 3nat } else { 0nat })
                + spec_ops_prefix_insn_count(prog@, i as int),
            total_insns <= 6 + i * 38,
            (writes_mask & ro_input_mask) == 0u16,
            forall|k: int| 0 <= k < i as int ==> {
                &&& spec_op_v1_supported(#[trigger] prog@[k])
                &&& (spec_op_writes_mask(prog@[k]) & ro_input_mask) == 0u16
                &&& spec_op_regs_initialized(prog@[k], spec_init_regs_after(prog@, k))
            },
        decreases prog.len() - i,
    {
        let op = prog[i];
        check_op_v1_supported(op)?;
        let ow = op_writes_mask(op);
        if (ow & ro_input_mask) != 0u16 {
            return Err(EmitV1Err::WritesReadOnlyRegion);
        }
        let orr = op_reg_reads_mask(op);
        if (orr & (!reg_writes_mask)) != 0u32 {
            return Err(EmitV1Err::UninitializedScalarReg);
        }
        let orw = op_reg_writes_mask(op);
        let orm = op_reads_mask(op);
        let ob = op_byte_count(op);
        let oi = op_insn_count(op);
        proof {
            lemma_slice_masks_snoc_range(prog@, 0, i as int);
            assert(((writes_mask | ow) & ro_input_mask) == 0u16) by (bit_vector)
                requires (writes_mask & ro_input_mask) == 0u16, (ow & ro_input_mask) == 0u16;
            assert(ob <= MAX_V1_OP_BYTES);
            assert(oi <= 38);
        }
        reads_mask = reads_mask | orm;
        writes_mask = writes_mask | ow;
        reg_reads_mask = reg_reads_mask | orr;
        reg_writes_mask = reg_writes_mask | orw;
        total_bytes = total_bytes + ob;
        total_insns = total_insns + oi;
        i = i + 1;
    }

    if has_scalar_export {
        if (export_scalar_reg as usize) >= MAX_REGS {
            return Err(EmitV1Err::InvalidScalarExport);
        }
        if (reg_writes_mask & reg_bit(export_scalar_reg)) == 0u32 {
            return Err(EmitV1Err::InvalidScalarExport);
        }
    }
    if total_bytes > MAX_V1_EMIT_BYTES || total_insns > MAX_BLOCK_INSNS {
        return Err(EmitV1Err::ProgramTooLarge);
    }

    let out_len = emit_prog_bytes_into(prog, has_scalar_export, export_scalar_reg, out_buf)?;
    let code_slice = slice_prefix(out_buf, out_len);
    proof {
        crate::val_admit::lemma_emit_v1_universally_admitted(
            prog@,
            ro_input_mask,
            has_scalar_export,
            export_scalar_reg,
        );
        assert(code_slice@ == spec_emit_prog_v1(prog@, has_scalar_export, export_scalar_reg));
    }
    let rep = match validate_block(code_slice, MAX_BLOCK_INSNS) {
        Ok(r) => r,
        Err(_) => return Err(EmitV1Err::ValidatorRejected),
    };
    if rep.uses_avx2 {
        return Err(EmitV1Err::ValidatorRejected);
    }

    Ok(EmittedV1Meta {
        len: out_len,
        insn_count: rep.insn_count,
        digest: rep.digest,
        sha256: rep.sha256,
        reads_mask,
        writes_mask,
        reg_reads_mask,
        reg_writes_mask,
        has_scalar_export,
        export_scalar_reg,
    })
}

/// Gate 8 total public Ring-3 IR v1 compiler (`0` `requires`).
/// Validates the narrow subset (including exact 4-limb `Q16MulWide`), RO-input confinement,
/// scalar register initialization, and exact 4 KiB / 512-instruction page budgets,
/// emits exact deterministic x86-64 bytes, proves exact IR mask equality, verifies runtime
/// `validator::validate_block` acceptance, and proves full executable completeness:
/// `res.is_ok() <==> spec_prog_v1_subset_ok(...)` (retaining runtime validation while
/// formally proving neither `BufferOverflow` nor `ValidatorRejected` can occur).
pub fn emit_v1_ring3(
    prog: &[OpV1],
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
) -> (res: Result<EmittedV1Block, EmitV1Err>)
    ensures
        res.is_ok() <==> spec_prog_v1_subset_ok(prog@, ro_input_mask, has_scalar_export, export_scalar_reg),
        match res {
            Ok(eb) => {
                &&& spec_prog_v1_subset_ok(prog@, ro_input_mask, has_scalar_export, export_scalar_reg)
                &&& eb.spec_bytes() =~= spec_emit_prog_v1(prog@, has_scalar_export, export_scalar_reg)
                &&& eb.spec_len() as nat == spec_prog_byte_count(prog@, has_scalar_export)
                &&& eb.spec_len() <= MAX_V1_PROG_BOUND_BYTES
                &&& eb.spec_reads_mask() == spec_slice_reads(prog@, 0, prog.len() as int)
                &&& eb.spec_writes_mask() == spec_slice_writes(prog@, 0, prog.len() as int)
                &&& eb.spec_reg_reads_mask() == spec_slice_reg_reads(prog@, 0, prog.len() as int)
                &&& eb.spec_reg_writes_mask() == spec_slice_reg_writes(prog@, 0, prog.len() as int)
                &&& (eb.spec_writes_mask() & ro_input_mask) == 0u16
                &&& eb.spec_has_scalar_export() == has_scalar_export
                &&& eb.spec_export_scalar_reg() == export_scalar_reg
                &&& spec_stream_valid(eb.spec_bytes(), 0, MAX_BLOCK_INSNS as int)
                &&& spec_stream_branches_aligned(eb.spec_bytes(), 0)
                &&& !spec_stream_uses_avx2(eb.spec_bytes(), 0)
            }
            Err(e) => {
                &&& !spec_prog_v1_subset_ok(prog@, ro_input_mask, has_scalar_export, export_scalar_reg)
                &&& e != EmitV1Err::BufferOverflow
                &&& e != EmitV1Err::ValidatorRejected
            }
        },
{
    let mut bytes = [0u8; MAX_V1_EMIT_BYTES];
    let meta = emit_v1_ring3_into(prog, ro_input_mask, has_scalar_export, export_scalar_reg, &mut bytes)?;
    Ok(EmittedV1Block {
        bytes,
        len: meta.len,
        insn_count: meta.insn_count,
        digest: meta.digest,
        sha256: meta.sha256,
        reads_mask: meta.reads_mask,
        writes_mask: meta.writes_mask,
        reg_reads_mask: meta.reg_reads_mask,
        reg_writes_mask: meta.reg_writes_mask,
        has_scalar_export: meta.has_scalar_export,
        export_scalar_reg: meta.export_scalar_reg,
    })
}

} // verus! (emit_core::bytes::api)
} // mod api
} // mod bytes

pub use self::bytes::api::{emit_v1_ring3, emit_v1_ring3_into, EmittedV1Block, EmittedV1Meta};
} // mod emit_core

// ============================================================================
// Section 4a: Concrete Byte-Level x86-64 State Machine & Single-Insn Lemmas
// ============================================================================
mod refine_core {
use crate::emit_core::{
    spec_binop_v1_supported, spec_emit_binop_mem_r11, spec_emit_epilogue, spec_emit_imul_stack,
    spec_emit_load_ctx_ptr, spec_emit_load_reg, spec_emit_mov_rax_imm64, spec_emit_op,
    spec_emit_ops_prefix, spec_emit_prog_v1, spec_emit_prologue, spec_emit_row_loop,
    spec_emit_scalar_export, spec_emit_stack_disp32, spec_emit_store_reg, spec_emit_unop_alu,
    spec_init_regs_after, spec_le32, spec_le64, spec_op_regs_initialized, spec_op_v1_supported,
    spec_prog_v1_subset_ok, spec_unop_v1_supported, ATTEMPT_CTX_SCALAR_OUT_OFF, V1_FRAME_BYTES,
    V1_STACK_SLOTS,
};
use block_ir_v1::{
    spec_eval_bin, spec_eval_un, spec_fold, spec_op_reg_reads_mask, spec_op_reg_writes_mask,
    spec_op_writes_mask, spec_reg_bit, spec_region_bit, spec_region_seq,
    spec_regions_disjoint_pair, spec_regions_wf, spec_run_prog, spec_run_slice,
    spec_select_i64, spec_step_op, BinOpV1, OpV1, RedOp, RegionDesc, UnOpV1, V1State,
    MAX_REGIONS, MAX_REGION_LEN, MAX_REGS,
};
use vstd::prelude::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Val64 {
    Int(i64),
    RegionPtr(u8),
    ScalarOutPtr,
    CtxPtr,
}

pub struct V1X86State {
    pub ip: int,
    pub rsp_depth: int,
    pub rax: Val64,
    pub rcx: Val64,
    pub rdx: usize,
    pub r8: usize,
    pub r9: Val64,
    pub r10: Val64,
    pub r11: Val64,
    /// True iff `(zf, cf, slt)` reflect a live `cmp` result with no intervening flag-clobbering ALU op.
    /// Every arithmetic/bitwise ALU instruction sets `flags_valid: false`; `jae`/`setcc`/`cmovne` fault (`None`) if `!flags_valid`.
    pub flags_valid: bool,
    pub zf: bool,
    pub cf: bool,
    pub slt: bool,
    pub stack: Seq<Val64>,
    pub mem: Seq<i64>,
    pub scalar_out: i64,
    pub halted_ud2: bool,
}

pub open spec fn spec_decode_le32_at(b: Seq<u8>, pos: int) -> u32 {
    (b[pos] as u32)
        | ((b[pos + 1] as u32) << 8u32)
        | ((b[pos + 2] as u32) << 16u32)
        | ((b[pos + 3] as u32) << 24u32)
}

pub open spec fn spec_decode_le64_at(b: Seq<u8>, pos: int) -> u64 {
    (b[pos] as u64)
        | ((b[pos + 1] as u64) << 8u64)
        | ((b[pos + 2] as u64) << 16u64)
        | ((b[pos + 3] as u64) << 24u64)
        | ((b[pos + 4] as u64) << 32u64)
        | ((b[pos + 5] as u64) << 40u64)
        | ((b[pos + 6] as u64) << 48u64)
        | ((b[pos + 7] as u64) << 56u64)
}

pub open spec fn spec_rel32_signed(u: u32) -> int {
    if u < 0x8000_0000u32 { u as int } else { (u as int) - 0x1_0000_0000int }
}

proof fn lemma_le32_roundtrip(v: u32, b: Seq<u8>, pos: int)
    requires
        0 <= pos,
        pos + 4 <= b.len(),
        b.subrange(pos, pos + 4) =~= spec_le32(v),
    ensures
        spec_decode_le32_at(b, pos) == v,
{
    let b0 = b[pos];
    let b1 = b[pos + 1];
    let b2 = b[pos + 2];
    let b3 = b[pos + 3];
    assert(b0 == (v & 0xFFu32) as u8);
    assert(b1 == ((v >> 8u32) & 0xFFu32) as u8);
    assert(b2 == ((v >> 16u32) & 0xFFu32) as u8);
    assert(b3 == ((v >> 24u32) & 0xFFu32) as u8);
    assert(
        ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == v
    ) by (bit_vector)
        requires
            b0 == (v & 0xFFu32) as u8,
            b1 == ((v >> 8u32) & 0xFFu32) as u8,
            b2 == ((v >> 16u32) & 0xFFu32) as u8,
            b3 == ((v >> 24u32) & 0xFFu32) as u8;
}

proof fn lemma_le64_roundtrip(v: u64, b: Seq<u8>, pos: int)
    requires
        0 <= pos,
        pos + 8 <= b.len(),
        b.subrange(pos, pos + 8) =~= spec_le64(v),
    ensures
        spec_decode_le64_at(b, pos) == v,
{
    let b0 = b[pos];
    let b1 = b[pos + 1];
    let b2 = b[pos + 2];
    let b3 = b[pos + 3];
    let b4 = b[pos + 4];
    let b5 = b[pos + 5];
    let b6 = b[pos + 6];
    let b7 = b[pos + 7];
    assert(b0 == (v & 0xFFu64) as u8);
    assert(b1 == ((v >> 8u64) & 0xFFu64) as u8);
    assert(b2 == ((v >> 16u64) & 0xFFu64) as u8);
    assert(b3 == ((v >> 24u64) & 0xFFu64) as u8);
    assert(b4 == ((v >> 32u64) & 0xFFu64) as u8);
    assert(b5 == ((v >> 40u64) & 0xFFu64) as u8);
    assert(b6 == ((v >> 48u64) & 0xFFu64) as u8);
    assert(b7 == ((v >> 56u64) & 0xFFu64) as u8);
    assert(
        ((b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)) == v
    ) by (bit_vector)
        requires
            b0 == (v & 0xFFu64) as u8,
            b1 == ((v >> 8u64) & 0xFFu64) as u8,
            b2 == ((v >> 16u64) & 0xFFu64) as u8,
            b3 == ((v >> 24u64) & 0xFFu64) as u8,
            b4 == ((v >> 32u64) & 0xFFu64) as u8,
            b5 == ((v >> 40u64) & 0xFFu64) as u8,
            b6 == ((v >> 48u64) & 0xFFu64) as u8,
            b7 == ((v >> 56u64) & 0xFFu64) as u8;
}

/// Concrete single-instruction x86-64 byte semantics for the emitted Ring-3 instruction set.
#[verifier::opaque]
pub open spec fn spec_v1_x86_step(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
) -> Option<V1X86State> {
    let ip = st.ip;
    if st.halted_ud2 || ip < 0 || ip >= bytes.len() {
        None
    } else if ip + 2 <= bytes.len() && bytes[ip] == 0x0Fu8 && bytes[ip + 1] == 0x0Bu8 {
        // ud2
        Some(V1X86State { halted_ud2: true, ..st })
    } else if ip + 7 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x81u8 && bytes[ip + 2] == 0xECu8 {
        // sub rsp, imm32 (clobbers EFLAGS)
        let imm = spec_decode_le32_at(bytes, ip + 3) as int;
        Some(V1X86State { ip: ip + 7, rsp_depth: st.rsp_depth + imm, flags_valid: false, ..st })
    } else if ip + 7 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x81u8 && bytes[ip + 2] == 0xC4u8 {
        // add rsp, imm32 (clobbers EFLAGS)
        let imm = spec_decode_le32_at(bytes, ip + 3) as int;
        Some(V1X86State { ip: ip + 7, rsp_depth: st.rsp_depth - imm, flags_valid: false, ..st })
    } else if ip + 10 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0xB8u8 {
        // mov rax, imm64 (preserves flags!)
        let imm = spec_decode_le64_at(bytes, ip + 2) as i64;
        Some(V1X86State { ip: ip + 10, rax: Val64::Int(imm), ..st })
    } else if ip + 10 <= bytes.len() && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0xBBu8 {
        // mov r11, imm64 (preserves flags!)
        let imm = spec_decode_le64_at(bytes, ip + 2) as i64;
        Some(V1X86State { ip: ip + 10, r11: Val64::Int(imm), ..st })
    } else if ip + 8 <= bytes.len()
        && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x89u8 && bytes[ip + 2] == 0x84u8 && bytes[ip + 3] == 0x24u8
    {
        // mov [rsp + disp32], rax
        let disp = spec_decode_le32_at(bytes, ip + 4) as int;
        if st.rsp_depth == V1_FRAME_BYTES as int && disp % 8 == 0 && 0 <= disp / 8 < st.stack.len() {
            Some(V1X86State { ip: ip + 8, stack: st.stack.update(disp / 8, st.rax), ..st })
        } else {
            None
        }
    } else if ip + 8 <= bytes.len()
        && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x8Bu8 && bytes[ip + 2] == 0x84u8 && bytes[ip + 3] == 0x24u8
    {
        // mov rax, [rsp + disp32]
        let disp = spec_decode_le32_at(bytes, ip + 4) as int;
        if st.rsp_depth == V1_FRAME_BYTES as int && disp % 8 == 0 && 0 <= disp / 8 < st.stack.len() {
            Some(V1X86State { ip: ip + 8, rax: st.stack[disp / 8], ..st })
        } else {
            None
        }
    } else if ip + 8 <= bytes.len()
        && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x89u8 && bytes[ip + 2] == 0x8Cu8 && bytes[ip + 3] == 0x24u8
    {
        // mov [rsp + disp32], rcx
        let disp = spec_decode_le32_at(bytes, ip + 4) as int;
        if st.rsp_depth == V1_FRAME_BYTES as int && disp % 8 == 0 && 0 <= disp / 8 < st.stack.len() {
            Some(V1X86State { ip: ip + 8, stack: st.stack.update(disp / 8, st.rcx), ..st })
        } else {
            None
        }
    } else if ip + 8 <= bytes.len()
        && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x8Bu8 && bytes[ip + 2] == 0x8Cu8 && bytes[ip + 3] == 0x24u8
    {
        // mov rcx, [rsp + disp32]
        let disp = spec_decode_le32_at(bytes, ip + 4) as int;
        if st.rsp_depth == V1_FRAME_BYTES as int && disp % 8 == 0 && 0 <= disp / 8 < st.stack.len() {
            Some(V1X86State { ip: ip + 8, rcx: st.stack[disp / 8], ..st })
        } else {
            None
        }
    } else if ip + 8 <= bytes.len()
        && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x03u8 && bytes[ip + 2] == 0x84u8 && bytes[ip + 3] == 0x24u8
    {
        // add rax, [rsp + disp32] (clobbers EFLAGS)
        let disp = spec_decode_le32_at(bytes, ip + 4) as int;
        if st.rsp_depth == V1_FRAME_BYTES as int && disp % 8 == 0 && 0 <= disp / 8 < st.stack.len() {
            match (st.rax, st.stack[disp / 8]) {
                (Val64::Int(va), Val64::Int(vs)) =>
                    Some(V1X86State { ip: ip + 8, rax: Val64::Int(va.wrapping_add(vs)), flags_valid: false, ..st }),
                _ => None,
            }
        } else {
            None
        }
    } else if ip + 9 <= bytes.len()
        && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x0Fu8 && bytes[ip + 2] == 0xAFu8
        && (bytes[ip + 3] == 0x84u8 || bytes[ip + 3] == 0x8Cu8) && bytes[ip + 4] == 0x24u8
    {
        // imul rax/rcx, [rsp + disp32] (clobbers EFLAGS)
        let modrm = bytes[ip + 3];
        let disp = spec_decode_le32_at(bytes, ip + 5) as int;
        if st.rsp_depth == V1_FRAME_BYTES as int && disp % 8 == 0 && 0 <= disp / 8 < st.stack.len() {
            if modrm == 0x84u8 {
                match (st.rax, st.stack[disp / 8]) {
                    (Val64::Int(va), Val64::Int(vs)) =>
                        Some(V1X86State { ip: ip + 9, rax: Val64::Int(va.wrapping_mul(vs)), flags_valid: false, ..st }),
                    _ => None,
                }
            } else {
                match (st.rcx, st.stack[disp / 8]) {
                    (Val64::Int(vc), Val64::Int(vs)) =>
                        Some(V1X86State { ip: ip + 9, rcx: Val64::Int(vc.wrapping_mul(vs)), flags_valid: false, ..st }),
                    _ => None,
                }
            }
        } else {
            None
        }
    } else if ip + 7 <= bytes.len() && bytes[ip] == 0x4Cu8 && bytes[ip + 1] == 0x8Bu8
        && (bytes[ip + 2] == 0x89u8 || bytes[ip + 2] == 0x91u8 || bytes[ip + 2] == 0x99u8)
    {
        // mov r9/r10/r11, [rcx + disp32] (strictly requires rcx == CtxPtr!)
        let modrm = bytes[ip + 2];
        let disp = spec_decode_le32_at(bytes, ip + 3);
        let ptr_opt: Option<Val64> = if st.rcx != Val64::CtxPtr {
            None
        } else if disp == ATTEMPT_CTX_SCALAR_OUT_OFF {
            Some(Val64::ScalarOutPtr)
        } else if (disp as int) % 8 == 0 && (disp as int) / 8 < MAX_REGIONS {
            Some(Val64::RegionPtr(((disp as int) / 8) as u8))
        } else {
            None
        };
        match ptr_opt {
            Some(pv) => if modrm == 0x89u8 {
                Some(V1X86State { ip: ip + 7, r9: pv, ..st })
            } else if modrm == 0x91u8 {
                Some(V1X86State { ip: ip + 7, r10: pv, ..st })
            } else {
                Some(V1X86State { ip: ip + 7, r11: pv, ..st })
            },
            None => None,
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0x89u8 && bytes[ip + 2] == 0x02u8 {
        // mov [r10], rax (checked scalar output port)
        match (st.r10, st.rax) {
            (Val64::ScalarOutPtr, Val64::Int(v)) =>
                Some(V1X86State { ip: ip + 3, scalar_out: v, ..st }),
            _ => None,
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x4Du8 && bytes[ip + 1] == 0x31u8 && bytes[ip + 2] == 0xC0u8 {
        // xor r8, r8 (clobbers EFLAGS)
        Some(V1X86State { ip: ip + 3, r8: 0usize, flags_valid: false, ..st })
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x31u8 && bytes[ip + 2] == 0xC0u8 {
        // xor rax, rax (clobbers EFLAGS)
        Some(V1X86State { ip: ip + 3, rax: Val64::Int(0i64), flags_valid: false, ..st })
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x4Du8 && bytes[ip + 1] == 0x31u8 && bytes[ip + 2] == 0xDBu8 {
        // xor r11, r11 (clobbers EFLAGS)
        Some(V1X86State { ip: ip + 3, r11: Val64::Int(0i64), flags_valid: false, ..st })
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0x39u8 && bytes[ip + 2] == 0xD0u8 {
        // cmp r8, rdx (defines exact comparison flags)
        Some(V1X86State {
            ip: ip + 3,
            flags_valid: true,
            cf: (st.r8 as u64) < (st.rdx as u64),
            zf: st.r8 == st.rdx,
            slt: (st.r8 as i64) < (st.rdx as i64),
            ..st
        })
    } else if ip + 6 <= bytes.len() && bytes[ip] == 0x0Fu8 && bytes[ip + 1] == 0x83u8 {
        // jae rel32 (requires live valid comparison flags!)
        if st.flags_valid {
            let rel = spec_rel32_signed(spec_decode_le32_at(bytes, ip + 2));
            let next_ip = if !st.cf { ip + 6 + rel } else { ip + 6 };
            Some(V1X86State { ip: next_ip, ..st })
        } else {
            None
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0xFFu8 && bytes[ip + 2] == 0xC0u8 {
        // inc r8 (clobbers EFLAGS)
        Some(V1X86State { ip: ip + 3, r8: (st.r8 + 1) as usize, flags_valid: false, ..st })
    } else if ip + 5 <= bytes.len() && bytes[ip] == 0xE9u8 {
        // jmp rel32
        let rel = spec_rel32_signed(spec_decode_le32_at(bytes, ip + 1));
        Some(V1X86State { ip: ip + 5 + rel, ..st })
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x4Bu8 && bytes[ip + 1] == 0x89u8 && bytes[ip + 2] == 0x04u8 && bytes[ip + 3] == 0xC1u8
    {
        // mov [r9 + r8*8], rax
        match (st.r9, st.rax) {
            (Val64::RegionPtr(r), Val64::Int(v))
                if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
                Some(V1X86State {
                    ip: ip + 4,
                    mem: st.mem.update(regions[r as int].offset as int + st.r8 as int, v),
                    ..st
                }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x4Bu8 && bytes[ip + 1] == 0x8Bu8 && bytes[ip + 2] == 0x04u8 && bytes[ip + 3] == 0xC2u8
    {
        // mov rax, [r10 + r8*8]
        match st.r10 {
            Val64::RegionPtr(r) if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
                Some(V1X86State {
                    ip: ip + 4,
                    rax: Val64::Int(st.mem[regions[r as int].offset as int + st.r8 as int]),
                    ..st
                }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x4Fu8 && bytes[ip + 1] == 0x8Bu8 && bytes[ip + 2] == 0x1Cu8 && bytes[ip + 3] == 0xC2u8
    {
        // mov r11, [r10 + r8*8]
        match st.r10 {
            Val64::RegionPtr(r) if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
                Some(V1X86State {
                    ip: ip + 4,
                    r11: Val64::Int(st.mem[regions[r as int].offset as int + st.r8 as int]),
                    ..st
                }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x4Fu8 && bytes[ip + 1] == 0x8Bu8 && bytes[ip + 2] == 0x14u8 && bytes[ip + 3] == 0xC2u8
    {
        // mov r10, [r10 + r8*8]
        match st.r10 {
            Val64::RegionPtr(r) if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
                Some(V1X86State {
                    ip: ip + 4,
                    r10: Val64::Int(st.mem[regions[r as int].offset as int + st.r8 as int]),
                    ..st
                }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x4Bu8 && bytes[ip + 1] == 0x03u8 && bytes[ip + 2] == 0x04u8 && bytes[ip + 3] == 0xC2u8
    {
        // add rax, [r10 + r8*8] (clobbers EFLAGS)
        match (st.rax, st.r10) {
            (Val64::Int(va), Val64::RegionPtr(r))
                if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
                Some(V1X86State {
                    ip: ip + 4,
                    rax: Val64::Int(va.wrapping_add(st.mem[regions[r as int].offset as int + st.r8 as int])),
                    flags_valid: false,
                    ..st
                }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len() && bytes[ip] == 0x4Bu8 && bytes[ip + 2] == 0x04u8 && bytes[ip + 3] == 0xC3u8
        && (bytes[ip + 1] == 0x03u8 || bytes[ip + 1] == 0x2Bu8 || bytes[ip + 1] == 0x23u8
            || bytes[ip + 1] == 0x0Bu8 || bytes[ip + 1] == 0x33u8 || bytes[ip + 1] == 0x3Bu8)
    {
        // add/sub/and/or/xor/cmp rax, [r11 + r8*8]
        let opc = bytes[ip + 1];
        match (st.rax, st.r11) {
            (Val64::Int(va), Val64::RegionPtr(r))
                if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
            {
                let vb = st.mem[regions[r as int].offset as int + st.r8 as int];
                if opc == 0x03u8 {
                    Some(V1X86State { ip: ip + 4, rax: Val64::Int(va.wrapping_add(vb)), flags_valid: false, ..st })
                } else if opc == 0x2Bu8 {
                    Some(V1X86State { ip: ip + 4, rax: Val64::Int(va.wrapping_sub(vb)), flags_valid: false, ..st })
                } else if opc == 0x23u8 {
                    Some(V1X86State { ip: ip + 4, rax: Val64::Int(va & vb), flags_valid: false, ..st })
                } else if opc == 0x0Bu8 {
                    Some(V1X86State { ip: ip + 4, rax: Val64::Int(va | vb), flags_valid: false, ..st })
                } else if opc == 0x33u8 {
                    Some(V1X86State { ip: ip + 4, rax: Val64::Int(va ^ vb), flags_valid: false, ..st })
                } else {
                    Some(V1X86State {
                        ip: ip + 4,
                        flags_valid: true,
                        zf: va == vb,
                        cf: (va as u64) < (vb as u64),
                        slt: va < vb,
                        ..st
                    })
                }
            }
            _ => None,
        }
    } else if ip + 5 <= bytes.len()
        && bytes[ip] == 0x4Bu8 && bytes[ip + 1] == 0x0Fu8 && bytes[ip + 2] == 0xAFu8
        && bytes[ip + 3] == 0x04u8 && bytes[ip + 4] == 0xC3u8
    {
        // imul rax, [r11 + r8*8] (clobbers EFLAGS)
        match (st.rax, st.r11) {
            (Val64::Int(va), Val64::RegionPtr(r))
                if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
            {
                let vb = st.mem[regions[r as int].offset as int + st.r8 as int];
                Some(V1X86State { ip: ip + 5, rax: Val64::Int(va.wrapping_mul(vb)), flags_valid: false, ..st })
            }
            _ => None,
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0x29u8 && bytes[ip + 2] == 0xC3u8 {
        // sub r11, rax (clobbers EFLAGS)
        match (st.r11, st.rax) {
            (Val64::Int(v11), Val64::Int(va)) =>
                Some(V1X86State { ip: ip + 3, r11: Val64::Int(v11.wrapping_sub(va)), flags_valid: false, ..st }),
            _ => None,
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x4Cu8 && bytes[ip + 1] == 0x89u8 && bytes[ip + 2] == 0xD8u8 {
        // mov rax, r11 (preserves EFLAGS)
        Some(V1X86State { ip: ip + 3, rax: st.r11, ..st })
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x4Cu8 && bytes[ip + 1] == 0x31u8 && bytes[ip + 2] == 0xD8u8 {
        // xor rax, r11 (clobbers EFLAGS)
        match (st.rax, st.r11) {
            (Val64::Int(va), Val64::Int(v11)) =>
                Some(V1X86State { ip: ip + 3, rax: Val64::Int(va ^ v11), flags_valid: false, ..st }),
            _ => None,
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x4Cu8 && bytes[ip + 1] == 0x39u8 && bytes[ip + 2] == 0xD8u8 {
        // cmp rax, r11 (defines exact comparison flags)
        match (st.rax, st.r11) {
            (Val64::Int(va), Val64::Int(v11)) => Some(V1X86State {
                ip: ip + 3,
                flags_valid: true,
                zf: va == v11,
                cf: (va as u64) < (v11 as u64),
                slt: va < v11,
                ..st
            }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len() && bytes[ip] == 0x40u8 && bytes[ip + 1] == 0x0Fu8 && bytes[ip + 3] == 0xC0u8
        && (bytes[ip + 2] == 0x94u8 || bytes[ip + 2] == 0x9Cu8 || bytes[ip + 2] == 0x92u8)
    {
        // sete / setl / setb al (requires live valid comparison flags AND rax == 0!)
        let cc = bytes[ip + 2];
        let cond = if cc == 0x94u8 { st.zf } else if cc == 0x9Cu8 { st.slt } else { st.cf };
        match st.rax {
            Val64::Int(0i64) if st.flags_valid => Some(V1X86State {
                ip: ip + 4,
                rax: Val64::Int(if cond { 1i64 } else { 0i64 }),
                ..st
            }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0x83u8 && bytes[ip + 2] == 0xFBu8 && bytes[ip + 3] == 0x00u8
    {
        // cmp r11, 0 (defines exact comparison flags)
        match st.r11 {
            Val64::Int(v11) => Some(V1X86State {
                ip: ip + 4,
                flags_valid: true,
                zf: v11 == 0i64,
                cf: false,
                slt: v11 < 0i64,
                ..st
            }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x49u8 && bytes[ip + 1] == 0x0Fu8 && bytes[ip + 2] == 0x45u8 && bytes[ip + 3] == 0xC2u8
    {
        // cmovne rax, r10 (requires live valid comparison flags!)
        if st.flags_valid {
            Some(V1X86State {
                ip: ip + 4,
                rax: if !st.zf { st.r10 } else { st.rax },
                ..st
            })
        } else {
            None
        }
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x89u8 && bytes[ip + 2] == 0xC1u8 {
        // mov rcx, rax (preserves EFLAGS)
        Some(V1X86State { ip: ip + 3, rcx: st.rax, ..st })
    } else if ip + 3 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0x01u8 && bytes[ip + 2] == 0xC8u8 {
        // add rax, rcx (clobbers EFLAGS)
        match (st.rax, st.rcx) {
            (Val64::Int(va), Val64::Int(vc)) =>
                Some(V1X86State { ip: ip + 3, rax: Val64::Int(va.wrapping_add(vc)), flags_valid: false, ..st }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len()
        && bytes[ip] == 0x4Bu8 && bytes[ip + 1] == 0x8Bu8 && bytes[ip + 2] == 0x04u8 && bytes[ip + 3] == 0xC3u8
    {
        // mov rax, [r11 + r8*8]
        match st.r11 {
            Val64::RegionPtr(r) if (r as int) < regions.len() && (st.r8 as int) < regions[r as int].len as int =>
                Some(V1X86State {
                    ip: ip + 4,
                    rax: Val64::Int(st.mem[regions[r as int].offset as int + st.r8 as int]),
                    ..st
                }),
            _ => None,
        }
    } else if ip + 4 <= bytes.len() && bytes[ip] == 0x48u8 && bytes[ip + 1] == 0xC1u8
        && (bytes[ip + 2] == 0xE0u8 || bytes[ip + 2] == 0xE1u8 || bytes[ip + 2] == 0xE9u8 || bytes[ip + 2] == 0xF8u8)
        && bytes[ip + 3] < 64u8
    {
        // shl/shr/sar rax/rcx, imm8 (clobbers EFLAGS)
        let modrm = bytes[ip + 2];
        let imm = bytes[ip + 3];
        if modrm == 0xE0u8 {
            match st.rax {
                Val64::Int(v) => Some(V1X86State {
                    ip: ip + 4,
                    rax: Val64::Int(((v as u64) << (imm as u64)) as i64),
                    flags_valid: false,
                    ..st
                }),
                _ => None,
            }
        } else if modrm == 0xE1u8 {
            match st.rcx {
                Val64::Int(v) => Some(V1X86State {
                    ip: ip + 4,
                    rcx: Val64::Int(((v as u64) << (imm as u64)) as i64),
                    flags_valid: false,
                    ..st
                }),
                _ => None,
            }
        } else if modrm == 0xE9u8 {
            match st.rcx {
                Val64::Int(v) => Some(V1X86State {
                    ip: ip + 4,
                    rcx: Val64::Int(((v as u64) >> (imm as u64)) as i64),
                    flags_valid: false,
                    ..st
                }),
                _ => None,
            }
        } else {
            match st.rax {
                Val64::Int(v) => Some(V1X86State {
                    ip: ip + 4,
                    rax: Val64::Int(v >> (imm as i64)),
                    flags_valid: false,
                    ..st
                }),
                _ => None,
            }
        }
    } else {
        None
    }
}

/// Multi-step execution of `n` concrete x86-64 instructions.
pub open spec fn spec_v1_x86_run(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    n: nat,
) -> Option<V1X86State>
    decreases n,
{
    if n == 0 {
        Some(st)
    } else {
        match spec_v1_x86_step(bytes, regions, st) {
            Some(st1) => spec_v1_x86_run(bytes, regions, st1, (n - 1) as nat),
            None => None,
        }
    }
}

pub proof fn lemma_run_add(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st0: V1X86State,
    st1: V1X86State,
    st2: V1X86State,
    n1: nat,
    n2: nat,
)
    requires
        spec_v1_x86_run(bytes, regions, st0, n1) == Some(st1),
        spec_v1_x86_run(bytes, regions, st1, n2) == Some(st2),
    ensures
        spec_v1_x86_run(bytes, regions, st0, n1 + n2) == Some(st2),
    decreases n1,
{
    if n1 == 0 {
        assert(st0 == st1);
    } else {
        let next = spec_v1_x86_step(bytes, regions, st0).unwrap();
        lemma_run_add(bytes, regions, next, st1, st2, (n1 - 1) as nat, n2);
    }
}

/// Uniform-length region well-formedness for the narrow Ring-3 v1 subset:
/// every region `0..16` has exact length `nrows` and pairwise disjoint non-overlapping arena slices.
pub open spec fn spec_uniform_regions_wf(regions: Seq<RegionDesc>, mem_len: int, nrows: usize) -> bool {
    &&& spec_regions_wf(regions, mem_len)
    &&& (nrows as int) <= MAX_REGION_LEN
    &&& forall|r: int| 0 <= r < MAX_REGIONS ==> regions[r].len == nrows
}

/// Stack agreement with IR v1 scalar registers on every register bit set in `init_mask`.
pub open spec fn spec_stack_matches_regs(stack: Seq<Val64>, regs: Seq<i64>, init_mask: u32) -> bool {
    &&& stack.len() == V1_STACK_SLOTS
    &&& regs.len() == MAX_REGS
    &&& forall|r: int| 0 <= r < MAX_REGS && (init_mask & spec_reg_bit(r as u8)) != 0u32 ==>
        stack[r] == Val64::Int(regs[r])
}

pub proof fn lemma_reg_bit_self_v1(r: u8)
    requires (r as int) < MAX_REGS,
    ensures (spec_reg_bit(r) & spec_reg_bit(r)) != 0u32,
{
    let ru = r as u32;
    assert(((1u32 << ru) & (1u32 << ru)) != 0u32) by (bit_vector) requires ru < 32u32;
}

pub proof fn lemma_reg_bit_in_mask(r: u8, mask: u32)
    requires
        (r as int) < MAX_REGS,
        (spec_reg_bit(r) & (!mask)) == 0u32,
    ensures
        (mask & spec_reg_bit(r)) != 0u32,
{
    let b = spec_reg_bit(r);
    lemma_reg_bit_self_v1(r);
    assert((mask & b) != 0u32) by (bit_vector)
        requires (b & (!mask)) == 0u32, (b & b) != 0u32;
}

pub proof fn lemma_stack_update_matches(
    stack: Seq<Val64>,
    regs: Seq<i64>,
    init_mask: u32,
    dst: u8,
    val: i64,
)
    requires
        spec_stack_matches_regs(stack, regs, init_mask),
        (dst as int) < MAX_REGS,
    ensures
        spec_stack_matches_regs(
            stack.update(dst as int, Val64::Int(val)),
            regs.update(dst as int, val),
            init_mask | spec_reg_bit(dst),
        ),
{
    let new_mask = init_mask | spec_reg_bit(dst);
    let bdst = spec_reg_bit(dst);
    assert forall|r: int| 0 <= r < MAX_REGS && (new_mask & spec_reg_bit(r as u8)) != 0u32 implies
        stack.update(dst as int, Val64::Int(val))[r] == Val64::Int(regs.update(dst as int, val)[r])
    by {
        if r != dst as int {
            let br = spec_reg_bit(r as u8);
            let du = dst as u32;
            let ru = r as u32;
            assert(((1u32 << du) & (1u32 << ru)) == 0u32) by (bit_vector)
                requires du < 32u32, ru < 32u32, du != ru;
            assert((init_mask & br) != 0u32) by (bit_vector)
                requires new_mask == (init_mask | bdst), (new_mask & br) != 0u32, (bdst & br) == 0u32;
        }
    };
}

pub proof fn lemma_bitnot_xor_neg1(x: i64)
    ensures (x ^ (-1i64)) == !x,
{
    assert((x ^ (-1i64)) == !x) by (bit_vector);
}

pub proof fn lemma_neg_rel32_u32(n: u32)
    requires 1u32 <= n && n <= 256u32,
    ensures spec_rel32_signed((0u32).wrapping_sub(n)) == -(n as int),
{
    let back_u: u32 = (0u32).wrapping_sub(n);
    assert(back_u >= 0x8000_0000u32 && (back_u as u64) + (n as u64) == 0x1_0000_0000u64) by (bit_vector)
        requires back_u == (0u32).wrapping_sub(n), 1u32 <= n && n <= 256u32;
}

pub proof fn lemma_row_loop_hdr_latch_bytes(bytes: Seq<u8>, hdr_ip: int, body: Seq<u8>)
    requires
        0 <= hdr_ip,
        body.len() <= 200,
        hdr_ip + spec_emit_row_loop(body).len() <= bytes.len(),
        bytes.subrange(hdr_ip, hdr_ip + spec_emit_row_loop(body).len()) =~= spec_emit_row_loop(body),
    ensures ({
        let blen = body.len();
        let skip_u: u32 = (blen + 8) as u32;
        let back_u: u32 = (0u32).wrapping_sub((blen + 17) as u32);
        &&& spec_emit_row_loop(body).len() == blen + 17
        &&& bytes[hdr_ip] == 0x49u8
        &&& bytes[hdr_ip + 1] == 0x39u8
        &&& bytes[hdr_ip + 2] == 0xD0u8
        &&& bytes[hdr_ip + 3] == 0x0Fu8
        &&& bytes[hdr_ip + 4] == 0x83u8
        &&& spec_decode_le32_at(bytes, hdr_ip + 5) == skip_u
        &&& spec_rel32_signed(skip_u) == (blen + 8) as int
        &&& bytes.subrange(hdr_ip + 9, hdr_ip + 9 + blen) =~= body
        &&& bytes[hdr_ip + 9 + blen] == 0x49u8
        &&& bytes[hdr_ip + 10 + blen] == 0xFFu8
        &&& bytes[hdr_ip + 11 + blen] == 0xC0u8
        &&& bytes[hdr_ip + 12 + blen] == 0xE9u8
        &&& spec_decode_le32_at(bytes, hdr_ip + 13 + blen) == back_u
        &&& spec_rel32_signed(back_u) == -((blen + 17) as int)
    }),
{
    let lb = spec_emit_row_loop(body);
    let blen: int = body.len() as int;
    let skip_u: u32 = (blen + 8) as u32;
    let back_u: u32 = (0u32).wrapping_sub((blen + 17) as u32);
    assert(lb.len() == blen + 17);
    assert(bytes[hdr_ip] == lb[0]);
    assert(bytes[hdr_ip + 1] == lb[1]);
    assert(bytes[hdr_ip + 2] == lb[2]);
    assert(bytes[hdr_ip + 3] == lb[3]);
    assert(bytes[hdr_ip + 4] == lb[4]);
    assert(bytes.subrange(hdr_ip + 5, hdr_ip + 9) =~= lb.subrange(5, 9));
    assert(lb.subrange(5, 9) =~= spec_le32(skip_u));
    lemma_le32_roundtrip(skip_u, bytes, hdr_ip + 5);
    assert(bytes.subrange(hdr_ip + 9, hdr_ip + 9 + blen) =~= lb.subrange(9, 9 + blen));
    assert(lb.subrange(9, 9 + blen) =~= body);
    assert(bytes[hdr_ip + 9 + blen] == lb[9 + blen]);
    assert(bytes[hdr_ip + 10 + blen] == lb[10 + blen]);
    assert(bytes[hdr_ip + 11 + blen] == lb[11 + blen]);
    assert(bytes[hdr_ip + 12 + blen] == lb[12 + blen]);
    assert(bytes.subrange(hdr_ip + 13 + blen, hdr_ip + 17 + blen) =~= lb.subrange(13 + blen, 17 + blen));
    assert(lb.subrange(13 + blen, 17 + blen) =~= spec_le32(back_u));
    lemma_le32_roundtrip(back_u, bytes, hdr_ip + 13 + blen);
    lemma_neg_rel32_u32((blen + 17) as u32);
}

// --- Opaque-step single-instruction lemmas (at most ONE reveal(spec_v1_x86_step) per fn -> O(1) SMT!) ---

pub proof fn lemma_run_1(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, st1: V1X86State)
    requires spec_v1_x86_step(bytes, regions, st) == Some(st1),
    ensures spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
{
    assert(spec_v1_x86_run(bytes, regions, st1, 0nat) == Some(st1));
}

pub proof fn lemma_subrange_split(bytes: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>)
    requires
        0 <= pos,
        pos + a.len() + b.len() <= bytes.len(),
        bytes.subrange(pos, pos + a.len() + b.len()) =~= a + b,
    ensures
        bytes.subrange(pos, pos + a.len()) =~= a,
        bytes.subrange(pos + a.len(), pos + a.len() + b.len()) =~= b,
{
    let ab = a + b;
    assert forall|i: int| 0 <= i < a.len() implies bytes[pos + i] == a[i] by {
        assert(bytes.subrange(pos, pos + a.len() + b.len())[i] == ab[i]);
    };
    assert forall|j: int| 0 <= j < b.len() implies bytes[pos + a.len() + j] == b[j] by {
        assert(bytes.subrange(pos, pos + a.len() + b.len())[a.len() + j] == ab[a.len() + j]);
    };
}

pub proof fn lemma_subrange_split3(bytes: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        0 <= pos,
        pos + a.len() + b.len() + c.len() <= bytes.len(),
        bytes.subrange(pos, pos + a.len() + b.len() + c.len()) =~= a + b + c,
    ensures
        bytes.subrange(pos, pos + a.len()) =~= a,
        bytes.subrange(pos + a.len(), pos + a.len() + b.len()) =~= b,
        bytes.subrange(pos + a.len() + b.len(), pos + a.len() + b.len() + c.len()) =~= c,
{
    lemma_subrange_split(bytes, pos, a + b, c);
    lemma_subrange_split(bytes, pos, a, b);
}

pub proof fn lemma_subrange_split4(bytes: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        0 <= pos,
        pos + a.len() + b.len() + c.len() + d.len() <= bytes.len(),
        bytes.subrange(pos, pos + a.len() + b.len() + c.len() + d.len()) =~= a + b + c + d,
    ensures
        bytes.subrange(pos, pos + a.len()) =~= a,
        bytes.subrange(pos + a.len(), pos + a.len() + b.len()) =~= b,
        bytes.subrange(pos + a.len() + b.len(), pos + a.len() + b.len() + c.len()) =~= c,
        bytes.subrange(pos + a.len() + b.len() + c.len(), pos + a.len() + b.len() + c.len() + d.len()) =~= d,
{
    lemma_subrange_split(bytes, pos, a + b + c, d);
    lemma_subrange_split3(bytes, pos, a, b, c);
}

pub proof fn lemma_subrange_split5(
    bytes: Seq<u8>,
    pos: int,
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    d: Seq<u8>,
    e: Seq<u8>,
)
    requires
        0 <= pos,
        pos + a.len() + b.len() + c.len() + d.len() + e.len() <= bytes.len(),
        bytes.subrange(pos, pos + a.len() + b.len() + c.len() + d.len() + e.len()) =~= a + b + c + d + e,
    ensures
        bytes.subrange(pos, pos + a.len()) =~= a,
        bytes.subrange(pos + a.len(), pos + a.len() + b.len()) =~= b,
        bytes.subrange(pos + a.len() + b.len(), pos + a.len() + b.len() + c.len()) =~= c,
        bytes.subrange(pos + a.len() + b.len() + c.len(), pos + a.len() + b.len() + c.len() + d.len()) =~= d,
        bytes.subrange(
            pos + a.len() + b.len() + c.len() + d.len(),
            pos + a.len() + b.len() + c.len() + d.len() + e.len(),
        ) =~= e,
{
    lemma_subrange_split(bytes, pos, a + b + c + d, e);
    lemma_subrange_split4(bytes, pos, a, b, c, d);
}

pub proof fn lemma_step_ud2(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 2 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 2) =~= seq![0x0Fu8, 0x0Bu8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { halted_ud2: true, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_sub_rsp(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, imm: u32) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 7 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 7) =~= seq![0x48u8, 0x81u8, 0xECu8] + spec_le32(imm),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 7, rsp_depth: st.rsp_depth + imm as int, flags_valid: false, ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x81u8, 0xECu8], spec_le32(imm));
    lemma_le32_roundtrip(imm, bytes, st.ip + 3);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_add_rsp(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, imm: u32) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 7 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 7) =~= seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(imm),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 7, rsp_depth: st.rsp_depth - imm as int, flags_valid: false, ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x81u8, 0xC4u8], spec_le32(imm));
    lemma_le32_roundtrip(imm, bytes, st.ip + 3);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_mov_rax_imm64(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, val: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 10 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 10) =~= spec_emit_mov_rax_imm64(val),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 10, rax: Val64::Int(val), ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0xB8u8], spec_le64(val as u64));
    lemma_le64_roundtrip(val as u64, bytes, st.ip + 2);
    assert(((val as u64) as i64) == val) by (bit_vector);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_mov_r11_imm64(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, val: u64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 10 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 10) =~= seq![0x49u8, 0xBBu8] + spec_le64(val),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 10, r11: Val64::Int(val as i64), ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x49u8, 0xBBu8], spec_le64(val));
    lemma_le64_roundtrip(val, bytes, st.ip + 2);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_store_reg(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, r: u8, v: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        (r as int) < MAX_REGS,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        st.rax == Val64::Int(v),
        0 <= st.ip,
        st.ip + 8 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 8) =~= spec_emit_store_reg(r),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 8, stack: st.stack.update(r as int, Val64::Int(v)), ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x89u8, 0x84u8, 0x24u8], spec_le32(((r as int) * 8) as u32));
    lemma_le32_roundtrip(((r as int) * 8) as u32, bytes, st.ip + 4);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_load_reg(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, r: u8) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        (r as int) < MAX_REGS,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        0 <= st.ip,
        st.ip + 8 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 8) =~= spec_emit_load_reg(r),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 8, rax: st.stack[r as int], ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x8Bu8, 0x84u8, 0x24u8], spec_le32(((r as int) * 8) as u32));
    lemma_le32_roundtrip(((r as int) * 8) as u32, bytes, st.ip + 4);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_load_ctx_region(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    modrm: u8,
    reg_id: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.rcx == Val64::CtxPtr,
        modrm == 0x89u8 || modrm == 0x91u8 || modrm == 0x99u8,
        (reg_id as int) < MAX_REGIONS,
        0 <= st.ip,
        st.ip + 7 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 7) =~= spec_emit_load_ctx_ptr(modrm, ((reg_id as int) * 8) as u32),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == if modrm == 0x89u8 {
            V1X86State { ip: st.ip + 7, r9: Val64::RegionPtr(reg_id), ..st }
        } else if modrm == 0x91u8 {
            V1X86State { ip: st.ip + 7, r10: Val64::RegionPtr(reg_id), ..st }
        } else {
            V1X86State { ip: st.ip + 7, r11: Val64::RegionPtr(reg_id), ..st }
        },
{
    lemma_subrange_split(bytes, st.ip, seq![0x4Cu8, 0x8Bu8, modrm], spec_le32(((reg_id as int) * 8) as u32));
    lemma_le32_roundtrip(((reg_id as int) * 8) as u32, bytes, st.ip + 3);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_load_ctx_scalar_out(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.rcx == Val64::CtxPtr,
        0 <= st.ip,
        st.ip + 7 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 7) =~= spec_emit_load_ctx_ptr(0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 7, r10: Val64::ScalarOutPtr, ..st }),
{
    lemma_subrange_split(bytes, st.ip, seq![0x4Cu8, 0x8Bu8, 0x91u8], spec_le32(ATTEMPT_CTX_SCALAR_OUT_OFF));
    lemma_le32_roundtrip(ATTEMPT_CTX_SCALAR_OUT_OFF, bytes, st.ip + 3);
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_store_scalar_out(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, v: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.r10 == Val64::ScalarOutPtr,
        st.rax == Val64::Int(v),
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x49u8, 0x89u8, 0x02u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, scalar_out: v, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_xor_r8(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x4Du8, 0x31u8, 0xC0u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, r8: 0usize, flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_xor_rax(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x48u8, 0x31u8, 0xC0u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, rax: Val64::Int(0i64), flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_xor_r11(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x4Du8, 0x31u8, 0xDBu8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, r11: Val64::Int(0i64), flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_sub_r11_rax(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, v11: i64, va: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.r11 == Val64::Int(v11),
        st.rax == Val64::Int(va),
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x49u8, 0x29u8, 0xC3u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, r11: Val64::Int(v11.wrapping_sub(va)), flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_mov_rax_r11(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x4Cu8, 0x89u8, 0xD8u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, rax: st.r11, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_xor_rax_r11(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, va: i64, v11: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.rax == Val64::Int(va),
        st.r11 == Val64::Int(v11),
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x4Cu8, 0x31u8, 0xD8u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, rax: Val64::Int(va ^ v11), flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_cmp_rax_r11(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, va: i64, v11: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.rax == Val64::Int(va),
        st.r11 == Val64::Int(v11),
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x4Cu8, 0x39u8, 0xD8u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, flags_valid: true, zf: va == v11, cf: (va as u64) < (v11 as u64), slt: va < v11, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_setcc_al(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, cc: u8) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.flags_valid,
        st.rax == Val64::Int(0i64),
        cc == 0x94u8 || cc == 0x9Cu8 || cc == 0x92u8,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x40u8, 0x0Fu8, cc, 0xC0u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            rax: Val64::Int(if (if cc == 0x94u8 { st.zf } else if cc == 0x9Cu8 { st.slt } else { st.cf }) { 1i64 } else { 0i64 }),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_cmp_r8_rdx(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.r8 <= st.rdx,
        (st.rdx as int) <= MAX_REGION_LEN,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes[st.ip] == 0x49u8,
        bytes[st.ip + 1] == 0x39u8,
        bytes[st.ip + 2] == 0xD0u8,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 3,
            flags_valid: true,
            cf: (st.r8 as u64) < (st.rdx as u64),
            zf: st.r8 == st.rdx,
            slt: (st.r8 as i64) < (st.rdx as i64),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_jae(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, rel_u: u32) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.flags_valid,
        0 <= st.ip,
        st.ip + 6 <= bytes.len(),
        bytes[st.ip] == 0x0Fu8,
        bytes[st.ip + 1] == 0x83u8,
        spec_decode_le32_at(bytes, st.ip + 2) == rel_u,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: if !st.cf { st.ip + 6 + spec_rel32_signed(rel_u) } else { st.ip + 6 },
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_inc_r8(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.r8 < st.rdx,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes[st.ip] == 0x49u8,
        bytes[st.ip + 1] == 0xFFu8,
        bytes[st.ip + 2] == 0xC0u8,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, r8: (st.r8 + 1) as usize, flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_jmp(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, rel_u: u32) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 5 <= bytes.len(),
        bytes[st.ip] == 0xE9u8,
        spec_decode_le32_at(bytes, st.ip + 1) == rel_u,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 5 + spec_rel32_signed(rel_u), ..st }),
{
    reveal(spec_v1_x86_step);
    let st1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, st1);
    st1
}

pub proof fn lemma_step_loop_hdr(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    body: Seq<u8>,
    st: V1X86State,
) -> (st2: V1X86State)
    requires
        !st.halted_ud2,
        0 <= hdr_ip,
        body.len() <= 200,
        hdr_ip + spec_emit_row_loop(body).len() <= bytes.len(),
        bytes.subrange(hdr_ip, hdr_ip + spec_emit_row_loop(body).len()) =~= spec_emit_row_loop(body),
        st.ip == hdr_ip,
        st.r8 <= st.rdx,
        (st.rdx as int) <= MAX_REGION_LEN,
    ensures
        spec_v1_x86_run(bytes, regions, st, 2nat) == Some(st2),
        st2 == (V1X86State {
            ip: if st.r8 == st.rdx { hdr_ip + body.len() + 17 } else { hdr_ip + 9 },
            flags_valid: true,
            cf: (st.r8 as u64) < (st.rdx as u64),
            zf: st.r8 == st.rdx,
            slt: (st.r8 as i64) < (st.rdx as i64),
            ..st
        }),
{
    lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
    let skip_u: u32 = (body.len() + 8) as u32;
    let s1 = lemma_step_cmp_r8_rdx(bytes, regions, st);
    let s2 = lemma_step_jae(bytes, regions, s1, skip_u);
    lemma_run_add(bytes, regions, st, s1, s2, 1nat, 1nat);
    s2
}

pub proof fn lemma_step_loop_latch(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    body: Seq<u8>,
    st: V1X86State,
) -> (st2: V1X86State)
    requires
        !st.halted_ud2,
        0 <= hdr_ip,
        body.len() <= 200,
        hdr_ip + spec_emit_row_loop(body).len() <= bytes.len(),
        bytes.subrange(hdr_ip, hdr_ip + spec_emit_row_loop(body).len()) =~= spec_emit_row_loop(body),
        st.ip == hdr_ip + 9 + body.len(),
        st.r8 < st.rdx,
    ensures
        spec_v1_x86_run(bytes, regions, st, 2nat) == Some(st2),
        st2 == (V1X86State { ip: hdr_ip, r8: (st.r8 + 1) as usize, flags_valid: false, ..st }),
{
    lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
    let back_u: u32 = (0u32).wrapping_sub((body.len() + 17) as u32);
    let s1 = lemma_step_inc_r8(bytes, regions, st);
    let s2 = lemma_step_jmp(bytes, regions, s1, back_u);
    lemma_run_add(bytes, regions, st, s1, s2, 1nat, 1nat);
    s2
}

pub proof fn lemma_step_store_r9_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    dst: u8,
    v: i64,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8],
        st.r9 == Val64::RegionPtr(dst),
        st.rax == Val64::Int(v),
        (dst as int) < regions.len(),
        (st.r8 as int) < regions[dst as int].len as int,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            mem: st.mem.update(regions[dst as int].offset as int + st.r8 as int, v),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_load_r10_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    src: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8],
        st.r10 == Val64::RegionPtr(src),
        (src as int) < regions.len(),
        (st.r8 as int) < regions[src as int].len as int,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            rax: Val64::Int(st.mem[regions[src as int].offset as int + st.r8 as int]),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_load_r11_from_r10_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    src: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8],
        st.r10 == Val64::RegionPtr(src),
        (src as int) < regions.len(),
        (st.r8 as int) < regions[src as int].len as int,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            r11: Val64::Int(st.mem[regions[src as int].offset as int + st.r8 as int]),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_load_r10_from_r10_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    src: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8],
        st.r10 == Val64::RegionPtr(src),
        (src as int) < regions.len(),
        (st.r8 as int) < regions[src as int].len as int,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            r10: Val64::Int(st.mem[regions[src as int].offset as int + st.r8 as int]),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_cmp_r11_zero(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, v11: i64) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.r11 == Val64::Int(v11),
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 4, flags_valid: true, zf: v11 == 0i64, cf: false, slt: v11 < 0i64, ..st }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_cmovne_rax_r10(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.flags_valid,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 4, rax: if !st.zf { st.r10 } else { st.rax }, ..st }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_add_r10_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    src: u8,
    va: i64,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Bu8, 0x03u8, 0x04u8, 0xC2u8],
        st.rax == Val64::Int(va),
        st.r10 == Val64::RegionPtr(src),
        (src as int) < regions.len(),
        (st.r8 as int) < regions[src as int].len as int,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            rax: Val64::Int(va.wrapping_add(st.mem[regions[src as int].offset as int + st.r8 as int])),
            flags_valid: false,
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_binop_mem_1(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    bop: BinOpV1,
    va: i64,
    b: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        bop == BinOpV1::Add || bop == BinOpV1::Sub || bop == BinOpV1::Mul
            || bop == BinOpV1::And || bop == BinOpV1::Or || bop == BinOpV1::Xor,
        st.rax == Val64::Int(va),
        st.r11 == Val64::RegionPtr(b),
        (b as int) < regions.len(),
        (st.r8 as int) < regions[b as int].len as int,
        0 <= st.ip,
        st.ip + spec_emit_binop_mem_r11(bop).len() <= bytes.len(),
        bytes.subrange(st.ip, st.ip + spec_emit_binop_mem_r11(bop).len()) =~= spec_emit_binop_mem_r11(bop),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + spec_emit_binop_mem_r11(bop).len(),
            rax: Val64::Int(spec_eval_bin(bop, va, st.mem[regions[b as int].offset as int + st.r8 as int])),
            flags_valid: false,
            ..st
        }),
{
    reveal(spec_emit_binop_mem_r11);
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_cmp_r11_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    va: i64,
    b: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.rax == Val64::Int(va),
        st.r11 == Val64::RegionPtr(b),
        (b as int) < regions.len(),
        (st.r8 as int) < regions[b as int].len as int,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8],
    ensures ({
        let vb = st.mem[regions[b as int].offset as int + st.r8 as int];
        &&& spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1)
        &&& st1 == (V1X86State { ip: st.ip + 4, flags_valid: true, zf: va == vb, cf: (va as u64) < (vb as u64), slt: va < vb, ..st })
    }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

// --- New Single-Instruction Step Lemmas for Exact 4-Limb Q16MulWide ---

pub proof fn lemma_step_load_r11_r8(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    src: u8,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC3u8],
        st.r11 == Val64::RegionPtr(src),
        (src as int) < regions.len(),
        (st.r8 as int) < regions[src as int].len as int,
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 4,
            rax: Val64::Int(st.mem[regions[src as int].offset as int + st.r8 as int]),
            ..st
        }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_mov_rcx_rax(bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x48u8, 0x89u8, 0xC1u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, rcx: st.rax, ..st }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_add_rax_rcx(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, va: i64, vc: i64,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        st.rax == Val64::Int(va),
        st.rcx == Val64::Int(vc),
        0 <= st.ip,
        st.ip + 3 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 3) =~= seq![0x48u8, 0x01u8, 0xC8u8],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 3, rax: Val64::Int(va.wrapping_add(vc)), flags_valid: false, ..st }),
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_shift_imm(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, modrm: u8, imm: u8, v: i64,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        modrm == 0xE0u8 || modrm == 0xE1u8 || modrm == 0xE9u8 || modrm == 0xF8u8,
        imm < 64u8,
        (modrm == 0xE0u8 || modrm == 0xF8u8) ==> st.rax == Val64::Int(v),
        (modrm == 0xE1u8 || modrm == 0xE9u8) ==> st.rcx == Val64::Int(v),
        0 <= st.ip,
        st.ip + 4 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 4) =~= seq![0x48u8, 0xC1u8, modrm, imm],
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == if modrm == 0xE0u8 {
            V1X86State { ip: st.ip + 4, rax: Val64::Int(((v as u64) << (imm as u64)) as i64), flags_valid: false, ..st }
        } else if modrm == 0xE1u8 {
            V1X86State { ip: st.ip + 4, rcx: Val64::Int(((v as u64) << (imm as u64)) as i64), flags_valid: false, ..st }
        } else if modrm == 0xE9u8 {
            V1X86State { ip: st.ip + 4, rcx: Val64::Int(((v as u64) >> (imm as u64)) as i64), flags_valid: false, ..st }
        } else {
            V1X86State { ip: st.ip + 4, rax: Val64::Int(v >> (imm as i64)), flags_valid: false, ..st }
        },
{
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_store_stack_slot(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, modrm: u8, slot: usize,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        modrm == 0x84u8 || modrm == 0x8Cu8,
        slot < V1_STACK_SLOTS,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        0 <= st.ip,
        st.ip + 8 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 8) =~= spec_emit_stack_disp32(0x89u8, modrm, ((slot as int) * 8) as u32),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State {
            ip: st.ip + 8,
            stack: st.stack.update(slot as int, if modrm == 0x84u8 { st.rax } else { st.rcx }),
            ..st
        }),
{
    let disp: u32 = ((slot as int) * 8) as u32;
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x89u8, modrm, 0x24u8], spec_le32(disp));
    lemma_le32_roundtrip(disp, bytes, st.ip + 4);
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_load_stack_slot(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, modrm: u8, slot: usize,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        modrm == 0x84u8 || modrm == 0x8Cu8,
        slot < V1_STACK_SLOTS,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        0 <= st.ip,
        st.ip + 8 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 8) =~= spec_emit_stack_disp32(0x8Bu8, modrm, ((slot as int) * 8) as u32),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == if modrm == 0x84u8 {
            V1X86State { ip: st.ip + 8, rax: st.stack[slot as int], ..st }
        } else {
            V1X86State { ip: st.ip + 8, rcx: st.stack[slot as int], ..st }
        },
{
    let disp: u32 = ((slot as int) * 8) as u32;
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x8Bu8, modrm, 0x24u8], spec_le32(disp));
    lemma_le32_roundtrip(disp, bytes, st.ip + 4);
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_add_rax_stack_slot(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, slot: usize, va: i64, vs: i64,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        slot < V1_STACK_SLOTS,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        st.rax == Val64::Int(va),
        st.stack[slot as int] == Val64::Int(vs),
        0 <= st.ip,
        st.ip + 8 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 8) =~= spec_emit_stack_disp32(0x03u8, 0x84u8, ((slot as int) * 8) as u32),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == (V1X86State { ip: st.ip + 8, rax: Val64::Int(va.wrapping_add(vs)), flags_valid: false, ..st }),
{
    let disp: u32 = ((slot as int) * 8) as u32;
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x03u8, 0x84u8, 0x24u8], spec_le32(disp));
    lemma_le32_roundtrip(disp, bytes, st.ip + 4);
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

pub proof fn lemma_step_imul_stack_slot(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, modrm: u8, slot: usize, vr: i64, vs: i64,
) -> (st1: V1X86State)
    requires
        !st.halted_ud2,
        modrm == 0x84u8 || modrm == 0x8Cu8,
        slot < V1_STACK_SLOTS,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        (modrm == 0x84u8) ==> st.rax == Val64::Int(vr),
        (modrm == 0x8Cu8) ==> st.rcx == Val64::Int(vr),
        st.stack[slot as int] == Val64::Int(vs),
        0 <= st.ip,
        st.ip + 9 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 9) =~= spec_emit_imul_stack(modrm, ((slot as int) * 8) as u32),
    ensures
        spec_v1_x86_run(bytes, regions, st, 1nat) == Some(st1),
        st1 == if modrm == 0x84u8 {
            V1X86State { ip: st.ip + 9, rax: Val64::Int(vr.wrapping_mul(vs)), flags_valid: false, ..st }
        } else {
            V1X86State { ip: st.ip + 9, rcx: Val64::Int(vr.wrapping_mul(vs)), flags_valid: false, ..st }
        },
{
    let disp: u32 = ((slot as int) * 8) as u32;
    lemma_subrange_split(bytes, st.ip, seq![0x48u8, 0x0Fu8, 0xAFu8, modrm, 0x24u8], spec_le32(disp));
    lemma_le32_roundtrip(disp, bytes, st.ip + 5);
    reveal(spec_v1_x86_step);
    let s1 = spec_v1_x86_step(bytes, regions, st).unwrap();
    lemma_run_1(bytes, regions, st, s1);
    s1
}

} // verus! (refine_core)
} // mod refine_core

// ============================================================================
// Section 4b: Exact 4-Limb Q16MulWide Algebraic & Refinement Proofs
// (Isolated sibling module for parallel SMT verification)
// ============================================================================
mod refine_q16 {
use crate::emit_core::{
    lemma_q16_body_len, spec_emit_imul_stack, spec_emit_load_ctx_ptr, spec_emit_op,
    spec_emit_q16_mul_wide_body, spec_emit_row_loop, spec_emit_stack_disp32, spec_q16_part1,
    spec_q16_part2, spec_q16_part3, spec_q16_part4, SCRATCH_A0_OFF, SCRATCH_A1_OFF,
    SCRATCH_ACC_OFF, SCRATCH_B0_OFF, SCRATCH_B1_OFF, SCRATCH_RCX_OFF, V1_FRAME_BYTES,
    V1_STACK_SLOTS,
};
use crate::refine_core::{
    lemma_row_loop_hdr_latch_bytes, lemma_run_add, lemma_step_add_rax_rcx,
    lemma_step_add_rax_stack_slot, lemma_step_imul_stack_slot, lemma_step_load_ctx_region,
    lemma_step_load_r10_r8, lemma_step_load_r11_r8, lemma_step_load_stack_slot,
    lemma_step_loop_hdr, lemma_step_loop_latch, lemma_step_mov_rcx_rax, lemma_step_shift_imm,
    lemma_step_store_r9_r8, lemma_step_store_stack_slot, lemma_step_xor_r8, lemma_subrange_split,
    lemma_subrange_split3, lemma_subrange_split4, lemma_subrange_split5, spec_stack_matches_regs,
    spec_uniform_regions_wf, spec_v1_x86_run, V1X86State, Val64,
};
use block_ir_v1::{
    spec_eval_bin, spec_op_reg_writes_mask, spec_regions_disjoint_pair, spec_step_op,
    spec_wrap_i64, BinOpV1, OpV1, RegionDesc, V1State, MAX_REGIONS, MAX_REGS,
};
use vstd::prelude::*;

verus! {

proof fn lemma_i64_u64_cast(x: i64)
    ensures
        x >= 0i64 ==> (#[verifier::truncate] (x as u64)) as int == x as int,
        x < 0i64 ==> (#[verifier::truncate] (x as u64)) as int == (x as int) + 0x1_0000_0000_0000_0000int,
{
    let u: u64 = #[verifier::truncate] (x as u64);
    if x >= 0i64 {
        assert((u as i128) == (x as i128)) by (bit_vector)
            requires x >= 0i64, u == (x as u64);
    } else {
        assert((u as i128) == (x as i128) + 0x1_0000_0000_0000_0000i128) by (bit_vector)
            requires x < 0i64, u == (x as u64);
    }
}

proof fn lemma_u64_i64_cast(u: u64)
    ensures
        u < 0x8000_0000_0000_0000u64 ==> (#[verifier::truncate] (u as i64)) as int == u as int,
        u >= 0x8000_0000_0000_0000u64 ==> (#[verifier::truncate] (u as i64)) as int == (u as int) - 0x1_0000_0000_0000_0000int,
{
    let x: i64 = #[verifier::truncate] (u as i64);
    if u < 0x8000_0000_0000_0000u64 {
        assert((x as i128) == (u as i128)) by (bit_vector)
            requires u < 0x8000_0000_0000_0000u64, x == (u as i64);
    } else {
        assert((x as i128) == (u as i128) - 0x1_0000_0000_0000_0000i128) by (bit_vector)
            requires u >= 0x8000_0000_0000_0000u64, x == (u as i64);
    }
}

proof fn lemma_wrapping_mul_in_range(x: i64, y: i64)
    requires
        -0x8000_0000_0000_0000int <= (x as int) * (y as int),
        (x as int) * (y as int) < 0x8000_0000_0000_0000int,
    ensures
        x.wrapping_mul(y) as int == (x as int) * (y as int),
{
    let m: int = 0x1_0000_0000_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;
    let p: int = (x as int) * (y as int);
    let r: int = p % m;
    if p >= 0 {
        assert(r == p) by (nonlinear_arith) requires 0 <= p, p < half, m == 2 * half, r == p % m;
        assert(r < half);
    } else {
        assert(r == p + m) by (nonlinear_arith) requires -half <= p, p < 0, m == 2 * half, r == p % m;
        assert(r >= half);
    }
}

proof fn lemma_wrapping_add_mod64(x: i64, y: i64)
    ensures ((x.wrapping_add(y) as int) - ((x as int) + (y as int))) % 0x1_0000_0000_0000_0000int == 0,
{
    let m: int = 0x1_0000_0000_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;
    let s: int = (x as int) + (y as int);
    let r = x.wrapping_add(y);
    if s >= half {
        assert(r as int == s - m);
        assert((-1int * m) % m == 0) by (nonlinear_arith) requires m == 0x1_0000_0000_0000_0000int;
    } else if s < -half {
        assert(r as int == s + m);
        assert((1int * m) % m == 0) by (nonlinear_arith) requires m == 0x1_0000_0000_0000_0000int;
    } else {
        assert(r as int == s);
    }
}

proof fn lemma_mod_sum_zero(a: int, b: int, m: int)
    requires m > 0, a % m == 0, b % m == 0,
    ensures (a + b) % m == 0,
{
    let qa = a / m;
    let qb = b / m;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, m);
    assert(a + b == (qa + qb) * m) by (nonlinear_arith)
        requires a == m * qa, b == m * qb;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(qa + qb, m);
}

proof fn lemma_mod_mul_zero(a: int, c: int, m: int)
    requires m > 0, a % m == 0,
    ensures (a * c) % m == 0,
{
    let qa = a / m;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, m);
    assert(a * c == (qa * c) * m) by (nonlinear_arith)
        requires a == m * qa;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(qa * c, m);
}

proof fn lemma_bv_split_i64(x: i64)
    ensures ({
        let x0: i64 = #[verifier::truncate] ((((#[verifier::truncate] (x as u64)) << 32u64) >> 32u64) as i64);
        let x1: i64 = x >> 32i64;
        &&& 0 <= x0 as int
        &&& (x0 as int) < 0x1_0000_0000int
        &&& -0x8000_0000int <= x1 as int
        &&& (x1 as int) < 0x8000_0000int
        &&& x as int == (x1 as int) * 0x1_0000_0000int + (x0 as int)
    }),
{
    let u: u64 = #[verifier::truncate] (x as u64);
    let u0: u64 = (u << 32u64) >> 32u64;
    let q: u64 = u >> 32u64;
    let x1: i64 = x >> 32i64;
    lemma_i64_u64_cast(x);
    assert(
        u0 == u % 0x1_0000_0000u64
        && q == u / 0x1_0000_0000u64
        && u0 < 0x1_0000_0000u64
        && q < 0x1_0000_0000u64
        && -0x8000_0000i64 <= x1
        && x1 < 0x8000_0000i64
        && (x >= 0i64 ==> (u < 0x8000_0000_0000_0000u64 && q < 0x8000_0000u64 && x1 == q as i64))
        && (x < 0i64 ==> (u >= 0x8000_0000_0000_0000u64 && q >= 0x8000_0000u64 && x1 < 0i64
            && (x1 as u64) == (q | 0xFFFF_FFFF_0000_0000u64)))
    ) by (bit_vector)
        requires u == (x as u64), u0 == ((u << 32u64) >> 32u64), q == (u >> 32u64), x1 == (x >> 32i64);
    assert(u as int == (q as int) * 0x1_0000_0000int + (u0 as int));
    if x >= 0i64 {
        assert(u as int == x as int);
        assert(x1 as int == q as int);
    } else {
        let m64: int = 0x1_0000_0000_0000_0000int;
        let x1_u: u64 = #[verifier::truncate] (x1 as u64);
        lemma_i64_u64_cast(x1);
        assert((x1_u as i128) == (q as i128) + 0xFFFF_FFFF_0000_0000i128) by (bit_vector)
            requires x1_u == (q | 0xFFFF_FFFF_0000_0000u64), q < 0x1_0000_0000u64;
        assert(x1 as int == (q as int) - 0x1_0000_0000int);
        assert(x as int == (x1 as int) * 0x1_0000_0000int + (u0 as int)) by (nonlinear_arith)
            requires u as int == (x as int) + m64, u as int == (q as int) * 0x1_0000_0000int + (u0 as int),
                x1 as int == (q as int) - 0x1_0000_0000int, m64 == 0x1_0000_0000int * 0x1_0000_0000int;
    }
}

proof fn lemma_bv_shr16_div(u: u64)
    ensures ((u >> 16u64) as i64) as int == (u as int) / 65536int,
{
    let r: u64 = u >> 16u64;
    assert(r == u / 65536u64 && r < 0x1_0000_0000_0000u64) by (bit_vector) requires r == (u >> 16u64);
    assert((r as i64) as int == r as int);
}

proof fn lemma_bv_shl16_mod(v: i64)
    ensures ((#[verifier::truncate] (((#[verifier::truncate] (v as u64)) << 16u64) as i64)) as int - (v as int) * 65536int) % 0x1_0000_0000_0000_0000int == 0,
{
    let u: u64 = #[verifier::truncate] (v as u64);
    let lo: u64 = u & 0xFFFF_FFFF_FFFFu64;
    let sh: u64 = u << 16u64;
    let shi: i64 = #[verifier::truncate] (sh as i64);
    lemma_i64_u64_cast(v);
    lemma_u64_i64_cast(sh);
    assert(
        lo == u % 0x1_0000_0000_0000u64
        && lo < 0x1_0000_0000_0000u64
        && sh == (lo << 16u64)
        && sh / 65536u64 == lo
        && sh % 65536u64 == 0u64
    ) by (bit_vector)
        requires lo == (u & 0xFFFF_FFFF_FFFFu64), sh == (u << 16u64);
    let m64: int = 0x1_0000_0000_0000_0000int;
    let m48: int = 0x1_0000_0000_0000int;
    let q: int = (u as int) / m48;
    assert(u as int == q * m48 + (lo as int));
    assert(sh as int == (lo as int) * 65536int);
    assert((sh as int) - (u as int) * 65536int == -q * m64) by (nonlinear_arith)
        requires u as int == q * m48 + (lo as int), sh as int == (lo as int) * 65536int, m64 == m48 * 65536int;
    let k_s: int = if sh < 0x8000_0000_0000_0000u64 { 0 } else { -1 };
    let k_v: int = if v >= 0i64 { 0 } else { 1 };
    assert((shi as int) == (sh as int) + k_s * m64);
    assert((u as int) == (v as int) + k_v * m64);
    let k_tot: int = k_s - q + k_v * 65536int;
    assert((shi as int) - (v as int) * 65536int == k_tot * m64) by (nonlinear_arith)
        requires
            (shi as int) == (sh as int) + k_s * m64,
            (u as int) == (v as int) + k_v * m64,
            (sh as int) - (u as int) * 65536int == -q * m64,
            k_tot == k_s - q + k_v * 65536int;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k_tot, m64);
}

proof fn lemma_bv_shl48_mod(v: i64)
    ensures ((#[verifier::truncate] (((#[verifier::truncate] (v as u64)) << 48u64) as i64)) as int - (v as int) * 0x1_0000_0000_0000int) % 0x1_0000_0000_0000_0000int == 0,
{
    let u: u64 = #[verifier::truncate] (v as u64);
    let lo: u64 = u & 0xFFFFu64;
    let sh: u64 = u << 48u64;
    let shi: i64 = #[verifier::truncate] (sh as i64);
    lemma_i64_u64_cast(v);
    lemma_u64_i64_cast(sh);
    assert(
        lo == u % 65536u64
        && lo < 65536u64
        && sh == (lo << 48u64)
        && sh / 0x1_0000_0000_0000u64 == lo
        && sh % 0x1_0000_0000_0000u64 == 0u64
    ) by (bit_vector)
        requires lo == (u & 0xFFFFu64), sh == (u << 48u64);
    let m64: int = 0x1_0000_0000_0000_0000int;
    let m48: int = 0x1_0000_0000_0000int;
    let q: int = (u as int) / 65536int;
    assert(u as int == q * 65536int + (lo as int));
    assert(sh as int == (lo as int) * m48);
    assert((sh as int) - (u as int) * m48 == -q * m64) by (nonlinear_arith)
        requires u as int == q * 65536int + (lo as int), sh as int == (lo as int) * m48, m64 == m48 * 65536int;
    let k_s: int = if sh < 0x8000_0000_0000_0000u64 { 0 } else { -1 };
    let k_v: int = if v >= 0i64 { 0 } else { 1 };
    assert((shi as int) == (sh as int) + k_s * m64);
    assert((u as int) == (v as int) + k_v * m64);
    let k_tot: int = k_s - q + k_v * m48;
    assert((shi as int) - (v as int) * m48 == k_tot * m64) by (nonlinear_arith)
        requires
            (shi as int) == (sh as int) + k_s * m64,
            (u as int) == (v as int) + k_v * m64,
            (sh as int) - (u as int) * m48 == -q * m64,
            k_tot == k_s - q + k_v * m48;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k_tot, m64);
}

proof fn lemma_i64_eq_wrap_of_congruent(r: i64, x: int)
    requires ((r as int) - x) % 0x1_0000_0000_0000_0000int == 0,
    ensures r == spec_wrap_i64(x),
{
    let m: int = 0x1_0000_0000_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;
    let k: int = ((r as int) - x) / m;
    assert((r as int) - x == k * m) by (nonlinear_arith)
        requires ((r as int) - x) % m == 0, k == ((r as int) - x) / m, m == 0x1_0000_0000_0000_0000int;
    assert(x % m == (r as int) % m) by (nonlinear_arith)
        requires (r as int) - x == k * m, m == 0x1_0000_0000_0000_0000int;
    if r >= 0 {
        assert((r as int) % m == r as int);
    } else {
        assert((r as int) % m == (r as int) + m) by (nonlinear_arith)
            requires -half <= (r as int) < 0, m == 2 * half;
    }
}

/// Pure mathematical equivalence theorem: the 4-limb 64-bit scalar formula emitted by
/// `spec_emit_q16_mul_wide_body` computes `block_ir_v1::spec_eval_bin(BinOpV1::Q16MulWide, a, b)`
/// bit-for-bit across all `2^128` signed `(a, b): (i64, i64)` inputs (including negative floor
/// rounding and `i64::MIN` edge cases).
pub proof fn lemma_q16_mul_wide_limbs_exact(a: i64, b: i64)
    ensures ({
        let a0: i64 = (((a as u64) << 32u64) >> 32u64) as i64;
        let a1: i64 = a >> 32i64;
        let b0: i64 = (((b as u64) << 32u64) >> 32u64) as i64;
        let b1: i64 = b >> 32i64;
        let lo: i64 = ((b0.wrapping_mul(a0) as u64) >> 16u64) as i64;
        let hi: i64 = ((b1.wrapping_mul(a1) as u64) << 48u64) as i64;
        let s5: i64 = hi.wrapping_add(lo);
        let cross: i64 = ((a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0)) as u64) << 16u64) as i64;
        cross.wrapping_add(s5) == spec_eval_bin(BinOpV1::Q16MulWide, a, b)
    }),
{
    lemma_bv_split_i64(a);
    lemma_bv_split_i64(b);
    let a0: i64 = #[verifier::truncate] ((((#[verifier::truncate] (a as u64)) << 32u64) >> 32u64) as i64);
    let a1: i64 = a >> 32i64;
    let b0: i64 = #[verifier::truncate] ((((#[verifier::truncate] (b as u64)) << 32u64) >> 32u64) as i64);
    let b1: i64 = b >> 32i64;
    let m64: int = 0x1_0000_0000_0000_0000int;
    let m48: int = 0x1_0000_0000_0000int;
    let m32: int = 0x1_0000_0000int;
    let half: int = 0x8000_0000_0000_0000int;

    // 1. Exact unsigned `a0 * b0 < 2^64`, and exact signed `a1*b1`, `a0*b1`, `a1*b0` within `i64`.
    let p00_i: i64 = b0.wrapping_mul(a0);
    let p00_u: u64 = #[verifier::truncate] (p00_i as u64);
    lemma_i64_u64_cast(p00_i);
    assert(0 <= (b0 as int) * (a0 as int) && (b0 as int) * (a0 as int) < m64) by (nonlinear_arith)
        requires 0 <= (a0 as int), (a0 as int) < m32, 0 <= (b0 as int), (b0 as int) < m32, m64 == m32 * m32;
    let p00_exact: int = (b0 as int) * (a0 as int);
    assert(p00_exact % m64 == p00_exact) by (nonlinear_arith)
        requires 0 <= p00_exact, p00_exact < m64;
    if p00_exact < half {
        assert(p00_i as int == p00_exact);
        assert(p00_u as int == p00_exact);
    } else {
        assert(p00_i as int == p00_exact - m64);
        assert(p00_i < 0i64);
        assert(p00_u as int == p00_exact);
    }
    lemma_bv_shr16_div(p00_u);
    let lo: i64 = #[verifier::truncate] ((p00_u >> 16u64) as i64);
    assert(lo as int == ((a0 as int) * (b0 as int)) / 65536int);

    let p11: i64 = b1.wrapping_mul(a1);
    assert(-half <= (b1 as int) * (a1 as int) && (b1 as int) * (a1 as int) < half) by (nonlinear_arith)
        requires
            -0x8000_0000int <= (a1 as int), (a1 as int) < 0x8000_0000int,
            -0x8000_0000int <= (b1 as int), (b1 as int) < 0x8000_0000int,
            half == 0x8000_0000_0000_0000int;
    lemma_wrapping_mul_in_range(b1, a1);
    assert(p11 as int == (a1 as int) * (b1 as int));

    let c01: i64 = a0.wrapping_mul(b1);
    let c10: i64 = a1.wrapping_mul(b0);
    assert(-half <= (a0 as int) * (b1 as int) && (a0 as int) * (b1 as int) < half) by (nonlinear_arith)
        requires
            0 <= (a0 as int), (a0 as int) < m32,
            -0x8000_0000int <= (b1 as int), (b1 as int) < 0x8000_0000int,
            m32 == 0x1_0000_0000int, half == 0x8000_0000_0000_0000int;
    assert(-half <= (a1 as int) * (b0 as int) && (a1 as int) * (b0 as int) < half) by (nonlinear_arith)
        requires
            0 <= (b0 as int), (b0 as int) < m32,
            -0x8000_0000int <= (a1 as int), (a1 as int) < 0x8000_0000int,
            m32 == 0x1_0000_0000int, half == 0x8000_0000_0000_0000int;
    lemma_wrapping_mul_in_range(a0, b1);
    lemma_wrapping_mul_in_range(a1, b0);
    assert(c01 as int == (a0 as int) * (b1 as int));
    assert(c10 as int == (a1 as int) * (b0 as int));

    // 2. Exact mathematical floor decomposition:
    //    floor((a * b) / 2^16) == a1*b1*2^48 + (a0*b1 + a1*b0)*2^16 + floor((a0*b0) / 2^16).
    let exact_q: int = ((a as int) * (b as int)) / 65536int;
    let mid_sum: int = (a0 as int) * (b1 as int) + (a1 as int) * (b0 as int);
    let q00: int = ((a0 as int) * (b0 as int)) / 65536int;
    let r00: int = ((a0 as int) * (b0 as int)) % 65536int;
    let top_q: int = (a1 as int) * (b1 as int) * m48 + mid_sum * 65536int;
    assert((a as int) * (b as int) == top_q * 65536int + (a0 as int) * (b0 as int)) by (nonlinear_arith)
        requires
            a as int == (a1 as int) * m32 + (a0 as int),
            b as int == (b1 as int) * m32 + (b0 as int),
            mid_sum == (a0 as int) * (b1 as int) + (a1 as int) * (b0 as int),
            top_q == (a1 as int) * (b1 as int) * m48 + mid_sum * 65536int,
            m32 == 0x1_0000_0000int,
            m48 == 0x1_0000_0000_0000int;
    assert(exact_q == top_q + q00) by (nonlinear_arith)
        requires
            (a as int) * (b as int) == top_q * 65536int + (a0 as int) * (b0 as int),
            (a0 as int) * (b0 as int) == q00 * 65536int + r00,
            0 <= r00, r00 < 65536int,
            exact_q == ((a as int) * (b as int)) / 65536int;

    // 3. Modular congruence of shifts and wrapping additions modulo `2^64`.
    let hi: i64 = #[verifier::truncate] (((#[verifier::truncate] (p11 as u64)) << 48u64) as i64);
    let s5: i64 = hi.wrapping_add(lo);
    let csum: i64 = c01.wrapping_add(c10);
    let cross: i64 = #[verifier::truncate] (((#[verifier::truncate] (csum as u64)) << 16u64) as i64);
    let res: i64 = cross.wrapping_add(s5);
    lemma_bv_shl48_mod(p11);
    lemma_bv_shl16_mod(csum);
    lemma_wrapping_add_mod64(c01, c10);
    lemma_wrapping_add_mod64(hi, lo);
    lemma_wrapping_add_mod64(cross, s5);

    lemma_mod_mul_zero((csum as int) - mid_sum, 65536int, m64);
    lemma_mod_sum_zero((cross as int) - (csum as int) * 65536int, ((csum as int) - mid_sum) * 65536int, m64);
    assert(((cross as int) - (csum as int) * 65536int) + ((csum as int) - mid_sum) * 65536int
        == (cross as int) - mid_sum * 65536int);
    lemma_mod_sum_zero((s5 as int) - ((hi as int) + (lo as int)), (hi as int) - (p11 as int) * m48, m64);
    assert(((s5 as int) - ((hi as int) + (lo as int))) + ((hi as int) - (p11 as int) * m48)
        == (s5 as int) - ((p11 as int) * m48 + (lo as int)));
    lemma_mod_sum_zero(
        (res as int) - ((cross as int) + (s5 as int)),
        (cross as int) - mid_sum * 65536int,
        m64,
    );
    lemma_mod_sum_zero(
        ((res as int) - ((cross as int) + (s5 as int))) + ((cross as int) - mid_sum * 65536int),
        (s5 as int) - ((p11 as int) * m48 + (lo as int)),
        m64,
    );
    assert(
        (((res as int) - ((cross as int) + (s5 as int))) + ((cross as int) - mid_sum * 65536int))
            + ((s5 as int) - ((p11 as int) * m48 + (lo as int)))
            == (res as int) - exact_q
    );
    lemma_i64_eq_wrap_of_congruent(res, exact_q);
}

proof fn lemma_step_q16_part1(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, a: u8,
) -> (st_out: V1X86State)
    requires
        !st.halted_ud2,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        st.r10 == Val64::RegionPtr(a),
        (a as int) < regions.len(),
        (st.r8 as int) < regions[a as int].len as int,
        0 <= st.ip,
        st.ip + 35 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 35) =~= spec_q16_part1(),
    ensures ({
        let va = st.mem[regions[a as int].offset as int + st.r8 as int];
        let a0: i64 = (((va as u64) << 32u64) >> 32u64) as i64;
        let a1: i64 = va >> 32i64;
        &&& spec_v1_x86_run(bytes, regions, st, 7nat) == Some(st_out)
        &&& st_out.ip == st.ip + 35
        &&& !st_out.halted_ud2
        &&& st_out.rsp_depth == st.rsp_depth
        &&& st_out.rdx == st.rdx
        &&& st_out.r8 == st.r8
        &&& st_out.r9 == st.r9
        &&& st_out.r10 == st.r10
        &&& st_out.r11 == st.r11
        &&& st_out.mem == st.mem
        &&& st_out.scalar_out == st.scalar_out
        &&& st_out.stack == st.stack.update(33, Val64::Int(a0)).update(34, Val64::Int(a1))
    }),
{
    reveal(spec_q16_part1);
    let ip = st.ip;
    let va = st.mem[regions[a as int].offset as int + st.r8 as int];
    let p1 = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let p2 = seq![0x48u8, 0x89u8, 0xC1u8];
    let p3 = seq![0x48u8, 0xC1u8, 0xE1u8, 32u8];
    let p4 = seq![0x48u8, 0xC1u8, 0xE9u8, 32u8];
    let p5 = spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_A0_OFF);
    let p6 = seq![0x48u8, 0xC1u8, 0xF8u8, 32u8];
    let p7 = spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_A1_OFF);
    lemma_subrange_split3(bytes, ip, p1 + p2 + p3 + p4 + p5, p6, p7);
    lemma_subrange_split5(bytes, ip, p1, p2, p3, p4, p5);

    let s1 = lemma_step_load_r10_r8(bytes, regions, st, a);
    let s2 = lemma_step_mov_rcx_rax(bytes, regions, s1);
    let s3 = lemma_step_shift_imm(bytes, regions, s2, 0xE1u8, 32u8, va);
    let v_shl: i64 = ((va as u64) << 32u64) as i64;
    let s4 = lemma_step_shift_imm(bytes, regions, s3, 0xE9u8, 32u8, v_shl);
    assert(((v_shl as u64) >> 32u64) == (((va as u64) << 32u64) >> 32u64)) by (bit_vector)
        requires v_shl == ((va as u64) << 32u64) as i64;
    let s5 = lemma_step_store_stack_slot(bytes, regions, s4, 0x8Cu8, 33usize);
    let s6 = lemma_step_shift_imm(bytes, regions, s5, 0xF8u8, 32u8, va);
    let s7 = lemma_step_store_stack_slot(bytes, regions, s6, 0x84u8, 34usize);
    lemma_run_add(bytes, regions, st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, st, s2, s3, 2nat, 1nat);
    lemma_run_add(bytes, regions, st, s3, s4, 3nat, 1nat);
    lemma_run_add(bytes, regions, st, s4, s5, 4nat, 1nat);
    lemma_run_add(bytes, regions, st, s5, s6, 5nat, 1nat);
    lemma_run_add(bytes, regions, st, s6, s7, 6nat, 1nat);
    s7
}

proof fn lemma_step_q16_part2(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, b: u8,
) -> (st_out: V1X86State)
    requires
        !st.halted_ud2,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        st.r11 == Val64::RegionPtr(b),
        (b as int) < regions.len(),
        (st.r8 as int) < regions[b as int].len as int,
        0 <= st.ip,
        st.ip + 35 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 35) =~= spec_q16_part2(),
    ensures ({
        let vb = st.mem[regions[b as int].offset as int + st.r8 as int];
        let b0: i64 = (((vb as u64) << 32u64) >> 32u64) as i64;
        let b1: i64 = vb >> 32i64;
        &&& spec_v1_x86_run(bytes, regions, st, 7nat) == Some(st_out)
        &&& st_out.ip == st.ip + 35
        &&& !st_out.halted_ud2
        &&& st_out.rsp_depth == st.rsp_depth
        &&& st_out.rdx == st.rdx
        &&& st_out.r8 == st.r8
        &&& st_out.r9 == st.r9
        &&& st_out.r10 == st.r10
        &&& st_out.r11 == st.r11
        &&& st_out.rax == Val64::Int(b1)
        &&& st_out.rcx == Val64::Int(b0)
        &&& st_out.mem == st.mem
        &&& st_out.scalar_out == st.scalar_out
        &&& st_out.stack == st.stack.update(35, Val64::Int(b0)).update(36, Val64::Int(b1))
    }),
{
    reveal(spec_q16_part2);
    let ip = st.ip;
    let vb = st.mem[regions[b as int].offset as int + st.r8 as int];
    let p1 = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC3u8];
    let p2 = seq![0x48u8, 0x89u8, 0xC1u8];
    let p3 = seq![0x48u8, 0xC1u8, 0xE1u8, 32u8];
    let p4 = seq![0x48u8, 0xC1u8, 0xE9u8, 32u8];
    let p5 = spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_B0_OFF);
    let p6 = seq![0x48u8, 0xC1u8, 0xF8u8, 32u8];
    let p7 = spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_B1_OFF);
    lemma_subrange_split3(bytes, ip, p1 + p2 + p3 + p4 + p5, p6, p7);
    lemma_subrange_split5(bytes, ip, p1, p2, p3, p4, p5);

    let s1 = lemma_step_load_r11_r8(bytes, regions, st, b);
    let s2 = lemma_step_mov_rcx_rax(bytes, regions, s1);
    let s3 = lemma_step_shift_imm(bytes, regions, s2, 0xE1u8, 32u8, vb);
    let v_shl: i64 = ((vb as u64) << 32u64) as i64;
    let s4 = lemma_step_shift_imm(bytes, regions, s3, 0xE9u8, 32u8, v_shl);
    assert(((v_shl as u64) >> 32u64) == (((vb as u64) << 32u64) >> 32u64)) by (bit_vector)
        requires v_shl == ((vb as u64) << 32u64) as i64;
    let s5 = lemma_step_store_stack_slot(bytes, regions, s4, 0x8Cu8, 35usize);
    let s6 = lemma_step_shift_imm(bytes, regions, s5, 0xF8u8, 32u8, vb);
    let s7 = lemma_step_store_stack_slot(bytes, regions, s6, 0x84u8, 36usize);
    lemma_run_add(bytes, regions, st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, st, s2, s3, 2nat, 1nat);
    lemma_run_add(bytes, regions, st, s3, s4, 3nat, 1nat);
    lemma_run_add(bytes, regions, st, s4, s5, 4nat, 1nat);
    lemma_run_add(bytes, regions, st, s5, s6, 5nat, 1nat);
    lemma_run_add(bytes, regions, st, s6, s7, 6nat, 1nat);
    s7
}

proof fn lemma_step_q16_part3(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, a0: i64, a1: i64, b0: i64, b1: i64,
) -> (st_out: V1X86State)
    requires
        !st.halted_ud2,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        st.stack[33] == Val64::Int(a0),
        st.stack[34] == Val64::Int(a1),
        st.rcx == Val64::Int(b0),
        st.rax == Val64::Int(b1),
        0 <= st.ip,
        st.ip + 37 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 37) =~= spec_q16_part3(),
    ensures ({
        let lo: i64 = ((b0.wrapping_mul(a0) as u64) >> 16u64) as i64;
        let hi: i64 = ((b1.wrapping_mul(a1) as u64) << 48u64) as i64;
        let s5: i64 = hi.wrapping_add(lo);
        &&& spec_v1_x86_run(bytes, regions, st, 6nat) == Some(st_out)
        &&& st_out.ip == st.ip + 37
        &&& !st_out.halted_ud2
        &&& st_out.rsp_depth == st.rsp_depth
        &&& st_out.rdx == st.rdx
        &&& st_out.r8 == st.r8
        &&& st_out.r9 == st.r9
        &&& st_out.r10 == st.r10
        &&& st_out.r11 == st.r11
        &&& st_out.mem == st.mem
        &&& st_out.scalar_out == st.scalar_out
        &&& st_out.stack == st.stack.update(37, Val64::Int(s5))
    }),
{
    reveal(spec_q16_part3);
    let ip = st.ip;
    let p1 = spec_emit_imul_stack(0x8Cu8, SCRATCH_A0_OFF);
    let p2 = seq![0x48u8, 0xC1u8, 0xE9u8, 16u8];
    let p3 = spec_emit_imul_stack(0x84u8, SCRATCH_A1_OFF);
    let p4 = seq![0x48u8, 0xC1u8, 0xE0u8, 48u8];
    let p5 = seq![0x48u8, 0x01u8, 0xC8u8];
    let p6 = spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_ACC_OFF);
    lemma_subrange_split(bytes, ip, p1 + p2 + p3 + p4 + p5, p6);
    lemma_subrange_split5(bytes, ip, p1, p2, p3, p4, p5);

    let p00 = b0.wrapping_mul(a0);
    let lo: i64 = ((p00 as u64) >> 16u64) as i64;
    let p11 = b1.wrapping_mul(a1);
    let hi: i64 = ((p11 as u64) << 48u64) as i64;

    let s1 = lemma_step_imul_stack_slot(bytes, regions, st, 0x8Cu8, 33usize, b0, a0);
    let s2 = lemma_step_shift_imm(bytes, regions, s1, 0xE9u8, 16u8, p00);
    let s3 = lemma_step_imul_stack_slot(bytes, regions, s2, 0x84u8, 34usize, b1, a1);
    let s4 = lemma_step_shift_imm(bytes, regions, s3, 0xE0u8, 48u8, p11);
    let s5 = lemma_step_add_rax_rcx(bytes, regions, s4, hi, lo);
    let s6 = lemma_step_store_stack_slot(bytes, regions, s5, 0x84u8, 37usize);
    lemma_run_add(bytes, regions, st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, st, s2, s3, 2nat, 1nat);
    lemma_run_add(bytes, regions, st, s3, s4, 3nat, 1nat);
    lemma_run_add(bytes, regions, st, s4, s5, 4nat, 1nat);
    lemma_run_add(bytes, regions, st, s5, s6, 5nat, 1nat);
    s6
}

proof fn lemma_step_q16_part4(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State,
    dst: u8, a0: i64, a1: i64, b0: i64, b1: i64, s5: i64,
) -> (st_out: V1X86State)
    requires
        !st.halted_ud2,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        st.r9 == Val64::RegionPtr(dst),
        (dst as int) < regions.len(),
        (st.r8 as int) < regions[dst as int].len as int,
        st.stack[33] == Val64::Int(a0),
        st.stack[34] == Val64::Int(a1),
        st.stack[35] == Val64::Int(b0),
        st.stack[36] == Val64::Int(b1),
        st.stack[37] == Val64::Int(s5),
        0 <= st.ip,
        st.ip + 53 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 53) =~= spec_q16_part4(),
    ensures ({
        let cross: i64 = ((a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0)) as u64) << 16u64) as i64;
        let out_v: i64 = cross.wrapping_add(s5);
        &&& spec_v1_x86_run(bytes, regions, st, 8nat) == Some(st_out)
        &&& st_out.ip == st.ip + 53
        &&& !st_out.halted_ud2
        &&& st_out.rsp_depth == st.rsp_depth
        &&& st_out.rdx == st.rdx
        &&& st_out.r8 == st.r8
        &&& st_out.r9 == st.r9
        &&& st_out.r10 == st.r10
        &&& st_out.r11 == st.r11
        &&& st_out.stack == st.stack
        &&& st_out.scalar_out == st.scalar_out
        &&& st_out.mem == st.mem.update(regions[dst as int].offset as int + st.r8 as int, out_v)
    }),
{
    reveal(spec_q16_part4);
    let ip = st.ip;
    let p1 = spec_emit_stack_disp32(0x8Bu8, 0x84u8, SCRATCH_A0_OFF);
    let p2 = spec_emit_imul_stack(0x84u8, SCRATCH_B1_OFF);
    let p3 = spec_emit_stack_disp32(0x8Bu8, 0x8Cu8, SCRATCH_A1_OFF);
    let p4 = spec_emit_imul_stack(0x8Cu8, SCRATCH_B0_OFF);
    let p5 = seq![0x48u8, 0x01u8, 0xC8u8];
    let p6 = seq![0x48u8, 0xC1u8, 0xE0u8, 16u8];
    let p7 = spec_emit_stack_disp32(0x03u8, 0x84u8, SCRATCH_ACC_OFF);
    let p8 = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    lemma_subrange_split4(bytes, ip, p1 + p2 + p3 + p4 + p5, p6, p7, p8);
    lemma_subrange_split5(bytes, ip, p1, p2, p3, p4, p5);

    let c01 = a0.wrapping_mul(b1);
    let c10 = a1.wrapping_mul(b0);
    let csum = c01.wrapping_add(c10);
    let cross: i64 = ((csum as u64) << 16u64) as i64;
    let out_v = cross.wrapping_add(s5);

    let s1 = lemma_step_load_stack_slot(bytes, regions, st, 0x84u8, 33usize);
    let s2 = lemma_step_imul_stack_slot(bytes, regions, s1, 0x84u8, 36usize, a0, b1);
    let s3 = lemma_step_load_stack_slot(bytes, regions, s2, 0x8Cu8, 34usize);
    let s4 = lemma_step_imul_stack_slot(bytes, regions, s3, 0x8Cu8, 35usize, a1, b0);
    let s5_st = lemma_step_add_rax_rcx(bytes, regions, s4, c01, c10);
    let s6 = lemma_step_shift_imm(bytes, regions, s5_st, 0xE0u8, 16u8, csum);
    let s7 = lemma_step_add_rax_stack_slot(bytes, regions, s6, 37usize, cross, s5);
    let s8 = lemma_step_store_r9_r8(bytes, regions, s7, dst, out_v);
    lemma_run_add(bytes, regions, st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, st, s2, s3, 2nat, 1nat);
    lemma_run_add(bytes, regions, st, s3, s4, 3nat, 1nat);
    lemma_run_add(bytes, regions, st, s4, s5_st, 4nat, 1nat);
    lemma_run_add(bytes, regions, st, s5_st, s6, 5nat, 1nat);
    lemma_run_add(bytes, regions, st, s6, s7, 6nat, 1nat);
    lemma_run_add(bytes, regions, st, s7, s8, 7nat, 1nat);
    s8
}

proof fn lemma_step_q16_mul_wide_body(
    bytes: Seq<u8>, regions: Seq<RegionDesc>, st: V1X86State, dst: u8, a: u8, b: u8,
) -> (st_out: V1X86State)
    requires
        !st.halted_ud2,
        st.rsp_depth == V1_FRAME_BYTES as int,
        st.stack.len() == V1_STACK_SLOTS,
        (dst as int) < regions.len(),
        (a as int) < regions.len(),
        (b as int) < regions.len(),
        (st.r8 as int) < regions[dst as int].len as int,
        (st.r8 as int) < regions[a as int].len as int,
        (st.r8 as int) < regions[b as int].len as int,
        st.r9 == Val64::RegionPtr(dst),
        st.r10 == Val64::RegionPtr(a),
        st.r11 == Val64::RegionPtr(b),
        0 <= st.ip,
        st.ip + 160 <= bytes.len(),
        bytes.subrange(st.ip, st.ip + 160) =~= spec_emit_q16_mul_wide_body(),
    ensures
        spec_v1_x86_run(bytes, regions, st, 28nat) == Some(st_out),
        st_out.ip == st.ip + 160,
        !st_out.halted_ud2,
        st_out.rsp_depth == st.rsp_depth,
        st_out.rdx == st.rdx,
        st_out.r8 == st.r8,
        st_out.r9 == st.r9,
        st_out.r10 == st.r10,
        st_out.r11 == st.r11,
        st_out.stack.len() == V1_STACK_SLOTS,
        st_out.stack.subrange(0, 33) =~= st.stack.subrange(0, 33),
        st_out.scalar_out == st.scalar_out,
        st_out.mem == st.mem.update(
            regions[dst as int].offset as int + st.r8 as int,
            spec_eval_bin(
                BinOpV1::Q16MulWide,
                st.mem[regions[a as int].offset as int + st.r8 as int],
                st.mem[regions[b as int].offset as int + st.r8 as int],
            ),
        ),
{
    let va = st.mem[regions[a as int].offset as int + st.r8 as int];
    let vb = st.mem[regions[b as int].offset as int + st.r8 as int];
    let a0: i64 = (((va as u64) << 32u64) >> 32u64) as i64;
    let a1: i64 = va >> 32i64;
    let b0: i64 = (((vb as u64) << 32u64) >> 32u64) as i64;
    let b1: i64 = vb >> 32i64;
    let lo: i64 = ((b0.wrapping_mul(a0) as u64) >> 16u64) as i64;
    let hi: i64 = ((b1.wrapping_mul(a1) as u64) << 48u64) as i64;
    let s5: i64 = hi.wrapping_add(lo);

    reveal(spec_emit_q16_mul_wide_body);
    lemma_q16_body_len();
    lemma_subrange_split4(bytes, st.ip, spec_q16_part1(), spec_q16_part2(), spec_q16_part3(), spec_q16_part4());
    let p1 = lemma_step_q16_part1(bytes, regions, st, a);
    let p2 = lemma_step_q16_part2(bytes, regions, p1, b);
    let p3 = lemma_step_q16_part3(bytes, regions, p2, a0, a1, b0, b1);
    let p4 = lemma_step_q16_part4(bytes, regions, p3, dst, a0, a1, b0, b1, s5);
    lemma_run_add(bytes, regions, st, p1, p2, 7nat, 7nat);
    lemma_run_add(bytes, regions, st, p2, p3, 14nat, 6nat);
    lemma_run_add(bytes, regions, st, p3, p4, 20nat, 8nat);
    lemma_q16_mul_wide_limbs_exact(va, vb);
    assert(p4.stack.subrange(0, 33) =~= st.stack.subrange(0, 33));
    p4
}

proof fn lemma_emit_row_loop_q16_mul_wide(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    dst: u8,
    a: u8,
    b: u8,
    nrows: usize,
    st_in: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, st_in.mem.len() as int, nrows),
        (dst as int) < MAX_REGIONS,
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        0 <= hdr_ip,
        hdr_ip + 177 <= bytes.len(),
        bytes.subrange(hdr_ip, hdr_ip + 177) =~= spec_emit_row_loop(spec_emit_q16_mul_wide_body()),
        st_in.ip == hdr_ip,
        !st_in.halted_ud2,
        st_in.rsp_depth == V1_FRAME_BYTES as int,
        st_in.stack.len() == V1_STACK_SLOTS,
        st_in.rdx == nrows,
        st_in.r8 <= nrows,
        st_in.r9 == Val64::RegionPtr(dst),
        st_in.r10 == Val64::RegionPtr(a),
        st_in.r11 == Val64::RegionPtr(b),
    ensures
        spec_v1_x86_run(bytes, regions, st_in, res.1) == Some(res.0),
        res.0.ip == hdr_ip + 177,
        !res.0.halted_ud2,
        res.0.rsp_depth == V1_FRAME_BYTES as int,
        res.0.rdx == nrows,
        res.0.stack.len() == V1_STACK_SLOTS,
        res.0.stack.subrange(0, 33) =~= st_in.stack.subrange(0, 33),
        res.0.scalar_out == st_in.scalar_out,
        res.0.mem =~= Seq::new(
            st_in.mem.len(),
            |idx: int|
                if regions[dst as int].offset as int + st_in.r8 as int <= idx
                    && idx < regions[dst as int].offset as int + nrows as int
                {
                    let k = idx - regions[dst as int].offset as int;
                    spec_eval_bin(
                        BinOpV1::Q16MulWide,
                        st_in.mem[regions[a as int].offset as int + k],
                        st_in.mem[regions[b as int].offset as int + k],
                    )
                } else {
                    st_in.mem[idx]
                },
        ),
    decreases nrows - st_in.r8,
{
    lemma_q16_body_len();
    let body = spec_emit_q16_mul_wide_body();
    let s2 = lemma_step_loop_hdr(bytes, regions, hdr_ip, body, st_in);
    if st_in.r8 == nrows {
        (s2, 2nat)
    } else {
        lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
        let b28 = lemma_step_q16_mul_wide_body(bytes, regions, s2, dst, a, b);
        let b30 = lemma_step_loop_latch(bytes, regions, hdr_ip, body, b28);
        lemma_run_add(bytes, regions, st_in, s2, b28, 2nat, 28nat);
        lemma_run_add(bytes, regions, st_in, b28, b30, 30nat, 2nat);
        let (fin, rest_n) = lemma_emit_row_loop_q16_mul_wide(bytes, regions, hdr_ip, dst, a, b, nrows, b30);
        lemma_run_add(bytes, regions, st_in, b30, fin, 32nat, rest_n);
        if dst != a {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[a as int]));
        }
        if dst != b {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[b as int]));
        }
        assert forall|idx: int| 0 <= idx < st_in.mem.len() implies fin.mem[idx] == (
            if regions[dst as int].offset as int + st_in.r8 as int <= idx
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                spec_eval_bin(
                    BinOpV1::Q16MulWide,
                    st_in.mem[regions[a as int].offset as int + k],
                    st_in.mem[regions[b as int].offset as int + k],
                )
            } else {
                st_in.mem[idx]
            }
        ) by {
            if idx > regions[dst as int].offset as int + st_in.r8 as int
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                assert(regions[a as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
                assert(regions[b as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
            }
        };
        (fin, 32nat + rest_n)
    }
}

pub proof fn lemma_refine_op_q16_mul_wide(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst: u8,
    a: u8,
    b: u8,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst as int) < MAX_REGIONS,
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }).len())
            =~= spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    reveal(spec_emit_op);
    lemma_q16_body_len();
    let s0_b = spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_RCX_OFF);
    let s1_b = spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32);
    let s2_b = spec_emit_load_ctx_ptr(0x91u8, ((a as int) * 8) as u32);
    let s3_b = spec_emit_load_ctx_ptr(0x99u8, ((b as int) * 8) as u32);
    let s4_b = seq![0x4Du8, 0x31u8, 0xC0u8];
    let lp_b = spec_emit_row_loop(spec_emit_q16_mul_wide_body());
    let td_b = spec_emit_stack_disp32(0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF);

    lemma_subrange_split3(bytes, ip0, s0_b + s1_b + s2_b + s3_b + s4_b, lp_b, td_b);
    lemma_subrange_split5(bytes, ip0, s0_b, s1_b, s2_b, s3_b, s4_b);

    let s0 = lemma_step_store_stack_slot(bytes, regions, x_st, 0x8Cu8, 32usize);
    let s1 = lemma_step_load_ctx_region(bytes, regions, s0, 0x89u8, dst);
    let s2 = lemma_step_load_ctx_region(bytes, regions, s1, 0x91u8, a);
    let s3 = lemma_step_load_ctx_region(bytes, regions, s2, 0x99u8, b);
    let s4 = lemma_step_xor_r8(bytes, regions, s3);
    lemma_run_add(bytes, regions, x_st, s0, s1, 1nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s1, s2, 2nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s2, s3, 3nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s3, s4, 4nat, 1nat);

    let (s_loop, ln) = lemma_emit_row_loop_q16_mul_wide(bytes, regions, ip0 + 32, dst, a, b, nrows, s4);
    lemma_run_add(bytes, regions, x_st, s4, s_loop, 5nat, ln);
    assert(s_loop.stack[32] == s_loop.stack.subrange(0, 33)[32]);
    assert(s4.stack.subrange(0, 33)[32] == Val64::CtxPtr);
    let s_fin = lemma_step_load_stack_slot(bytes, regions, s_loop, 0x8Cu8, 32usize);
    lemma_run_add(bytes, regions, x_st, s_loop, s_fin, 5nat + ln, 1nat);
    assert((init_mask | 0u32) == init_mask) by (bit_vector);
    assert forall|r: int| 0 <= r < MAX_REGS && (init_mask & block_ir_v1::spec_reg_bit(r as u8)) != 0u32 implies
        s_fin.stack[r] == Val64::Int(ir_st.regs[r])
    by {
        assert(s_fin.stack[r] == s_loop.stack.subrange(0, 33)[r]);
        assert(s4.stack.subrange(0, 33)[r] == x_st.stack[r]);
    };
    (s_fin, 6nat + ln)
}

} // verus! (refine_q16)
} // mod refine_q16

// ============================================================================
// Section 4c: Whole-Program & Multi-Chunk Refinement Composition
// ============================================================================
mod refine {
use crate::emit_core::{
    spec_binop_v1_supported, spec_emit_binop_mem_r11, spec_emit_epilogue, spec_emit_load_ctx_ptr,
    spec_emit_load_reg, spec_emit_mov_rax_imm64, spec_emit_op, spec_emit_ops_prefix,
    spec_emit_prog_v1, spec_emit_prologue, spec_emit_row_loop, spec_emit_scalar_export,
    spec_emit_store_reg, spec_emit_unop_alu, spec_init_regs_after, spec_le32, spec_le64,
    spec_op_regs_initialized, spec_op_v1_supported, spec_prog_v1_subset_ok,
    spec_unop_v1_supported, ATTEMPT_CTX_SCALAR_OUT_OFF, V1_FRAME_BYTES, V1_STACK_SLOTS,
};
use crate::refine_core::{
    lemma_bitnot_xor_neg1, lemma_reg_bit_in_mask, lemma_row_loop_hdr_latch_bytes, lemma_run_add,
    lemma_stack_update_matches, lemma_step_add_r10_r8, lemma_step_add_rsp,
    lemma_step_binop_mem_1, lemma_step_cmovne_rax_r10, lemma_step_cmp_r11_r8,
    lemma_step_cmp_r11_zero, lemma_step_cmp_rax_r11, lemma_step_load_ctx_region,
    lemma_step_load_ctx_scalar_out, lemma_step_load_r10_from_r10_r8, lemma_step_load_r10_r8,
    lemma_step_load_r11_from_r10_r8, lemma_step_load_reg, lemma_step_loop_hdr,
    lemma_step_loop_latch, lemma_step_mov_r11_imm64, lemma_step_mov_rax_imm64,
    lemma_step_mov_rax_r11, lemma_step_setcc_al, lemma_step_store_r9_r8, lemma_step_store_reg,
    lemma_step_store_scalar_out, lemma_step_sub_r11_rax, lemma_step_sub_rsp, lemma_step_ud2,
    lemma_step_xor_r11, lemma_step_xor_r8, lemma_step_xor_rax, lemma_step_xor_rax_r11,
    lemma_subrange_split, lemma_subrange_split3, lemma_subrange_split4, lemma_subrange_split5,
    spec_stack_matches_regs, spec_uniform_regions_wf, spec_v1_x86_run, V1X86State, Val64,
};
use crate::refine_q16::lemma_refine_op_q16_mul_wide;
use block_ir_v1::{
    spec_eval_bin, spec_eval_un, spec_fold, spec_op_reg_reads_mask, spec_op_reg_writes_mask,
    spec_op_writes_mask, spec_reg_bit, spec_region_bit, spec_region_seq,
    spec_regions_disjoint_pair, spec_regions_wf, spec_run_prog, spec_run_slice,
    spec_select_i64, spec_step_op, BinOpV1, OpV1, RedOp, RegionDesc, UnOpV1, V1State,
    MAX_REGIONS, MAX_REGION_LEN, MAX_REGS,
};
use vstd::prelude::*;

verus! {

proof fn lemma_step_unop_alu(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    uop: UnOpV1,
    v: i64,
) -> (res: (V1X86State, nat))
    requires
        !st.halted_ud2,
        spec_unop_v1_supported(uop),
        st.rax == Val64::Int(v),
        0 <= st.ip,
        st.ip + spec_emit_unop_alu(uop).len() <= bytes.len(),
        bytes.subrange(st.ip, st.ip + spec_emit_unop_alu(uop).len()) =~= spec_emit_unop_alu(uop),
    ensures
        spec_v1_x86_run(bytes, regions, st, res.1) == Some(res.0),
        res.0.ip == st.ip + spec_emit_unop_alu(uop).len(),
        !res.0.halted_ud2,
        res.0.rax == Val64::Int(spec_eval_un(uop, v)),
        res.0.rcx == st.rcx,
        res.0.rsp_depth == st.rsp_depth,
        res.0.rdx == st.rdx,
        res.0.r8 == st.r8,
        res.0.r9 == st.r9,
        res.0.r10 == st.r10,
        res.0.stack == st.stack,
        res.0.mem == st.mem,
        res.0.scalar_out == st.scalar_out,
{
    reveal(spec_emit_unop_alu);
    let ip = st.ip;
    match uop {
        UnOpV1::Copy => {
            assert(spec_v1_x86_run(bytes, regions, st, 0nat) == Some(st));
            (st, 0nat)
        }
        UnOpV1::Neg => {
            assert(bytes.subrange(ip, ip + 3) =~= seq![0x4Du8, 0x31u8, 0xDBu8]);
            let a1 = lemma_step_xor_r11(bytes, regions, st);
            assert(bytes.subrange(ip + 3, ip + 6) =~= seq![0x49u8, 0x29u8, 0xC3u8]);
            let a2 = lemma_step_sub_r11_rax(bytes, regions, a1, 0i64, v);
            assert(bytes.subrange(ip + 6, ip + 9) =~= seq![0x4Cu8, 0x89u8, 0xD8u8]);
            let a3 = lemma_step_mov_rax_r11(bytes, regions, a2);
            lemma_run_add(bytes, regions, st, a1, a2, 1nat, 1nat);
            lemma_run_add(bytes, regions, st, a2, a3, 2nat, 1nat);
            (a3, 3nat)
        }
        UnOpV1::BitNot => {
            lemma_subrange_split(
                bytes,
                ip,
                seq![0x49u8, 0xBBu8] + spec_le64(0xFFFF_FFFF_FFFF_FFFFu64),
                seq![0x4Cu8, 0x31u8, 0xD8u8],
            );
            let a1 = lemma_step_mov_r11_imm64(bytes, regions, st, 0xFFFF_FFFF_FFFF_FFFFu64);
            assert((0xFFFF_FFFF_FFFF_FFFFu64 as i64) == -1i64) by (bit_vector);
            let a2 = lemma_step_xor_rax_r11(bytes, regions, a1, v, -1i64);
            lemma_bitnot_xor_neg1(v);
            lemma_run_add(bytes, regions, st, a1, a2, 1nat, 1nat);
            (a2, 2nat)
        }
        UnOpV1::LogNot => {
            lemma_subrange_split3(
                bytes,
                ip,
                seq![0x4Du8, 0x31u8, 0xDBu8, 0x4Cu8, 0x39u8, 0xD8u8],
                spec_emit_mov_rax_imm64(0i64),
                seq![0x40u8, 0x0Fu8, 0x94u8, 0xC0u8],
            );
            assert(bytes.subrange(ip, ip + 3) =~= seq![0x4Du8, 0x31u8, 0xDBu8]);
            let a1 = lemma_step_xor_r11(bytes, regions, st);
            assert(bytes.subrange(ip + 3, ip + 6) =~= seq![0x4Cu8, 0x39u8, 0xD8u8]);
            let a2 = lemma_step_cmp_rax_r11(bytes, regions, a1, v, 0i64);
            let a3 = lemma_step_mov_rax_imm64(bytes, regions, a2, 0i64);
            let a4 = lemma_step_setcc_al(bytes, regions, a3, 0x94u8);
            lemma_run_add(bytes, regions, st, a1, a2, 1nat, 1nat);
            lemma_run_add(bytes, regions, st, a2, a3, 2nat, 1nat);
            lemma_run_add(bytes, regions, st, a3, a4, 3nat, 1nat);
            (a4, 4nat)
        }
        _ => (st, 0nat),
    }
}

proof fn lemma_step_binop_mem_r11(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    bop: BinOpV1,
    va: i64,
    b: u8,
) -> (res: (V1X86State, nat))
    requires
        !st.halted_ud2,
        spec_binop_v1_supported(bop),
        !matches!(bop, BinOpV1::Q16MulWide),
        st.rax == Val64::Int(va),
        st.r11 == Val64::RegionPtr(b),
        (b as int) < regions.len(),
        (st.r8 as int) < regions[b as int].len as int,
        0 <= st.ip,
        st.ip + spec_emit_binop_mem_r11(bop).len() <= bytes.len(),
        bytes.subrange(st.ip, st.ip + spec_emit_binop_mem_r11(bop).len()) =~= spec_emit_binop_mem_r11(bop),
    ensures
        spec_v1_x86_run(bytes, regions, st, res.1) == Some(res.0),
        res.0.ip == st.ip + spec_emit_binop_mem_r11(bop).len(),
        !res.0.halted_ud2,
        res.0.rax == Val64::Int(spec_eval_bin(bop, va, st.mem[regions[b as int].offset as int + st.r8 as int])),
        res.0.rcx == st.rcx,
        res.0.rsp_depth == st.rsp_depth,
        res.0.rdx == st.rdx,
        res.0.r8 == st.r8,
        res.0.r9 == st.r9,
        res.0.r10 == st.r10,
        res.0.r11 == st.r11,
        res.0.stack == st.stack,
        res.0.mem == st.mem,
        res.0.scalar_out == st.scalar_out,
{
    reveal(spec_emit_binop_mem_r11);
    let ip = st.ip;
    match bop {
        BinOpV1::Add | BinOpV1::Sub | BinOpV1::Mul | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => {
            let a1 = lemma_step_binop_mem_1(bytes, regions, st, bop, va, b);
            (a1, 1nat)
        }
        BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => {
            let cc: u8 = match bop {
                BinOpV1::Eq => 0x94u8,
                BinOpV1::LtS => 0x9Cu8,
                _ => 0x92u8,
            };
            lemma_subrange_split3(
                bytes,
                ip,
                seq![0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8],
                spec_emit_mov_rax_imm64(0i64),
                seq![0x40u8, 0x0Fu8, cc, 0xC0u8],
            );
            let a1 = lemma_step_cmp_r11_r8(bytes, regions, st, va, b);
            let a2 = lemma_step_mov_rax_imm64(bytes, regions, a1, 0i64);
            let a3 = lemma_step_setcc_al(bytes, regions, a2, cc);
            lemma_run_add(bytes, regions, st, a1, a2, 1nat, 1nat);
            lemma_run_add(bytes, regions, st, a2, a3, 2nat, 1nat);
            (a3, 3nat)
        }
        _ => (st, 0nat),
    }
}

proof fn lemma_step_map_select_body(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    st: V1X86State,
    dst: u8,
    cond: u8,
    t: u8,
    f: u8,
) -> (st_out: V1X86State)
    requires
        !st.halted_ud2,
        (dst as int) < MAX_REGIONS,
        (cond as int) < MAX_REGIONS,
        (t as int) < MAX_REGIONS,
        (f as int) < MAX_REGIONS,
        regions.len() == MAX_REGIONS,
        (st.r8 as int) < regions[dst as int].len as int,
        (st.r8 as int) < regions[cond as int].len as int,
        (st.r8 as int) < regions[t as int].len as int,
        (st.r8 as int) < regions[f as int].len as int,
        st.rcx == Val64::CtxPtr,
        st.r9 == Val64::RegionPtr(dst),
        0 <= st.ip,
        ({
            let body = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
                + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
                + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
                + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
            st.ip + 45 <= bytes.len() && bytes.subrange(st.ip, st.ip + 45) =~= body
        }),
    ensures
        spec_v1_x86_run(bytes, regions, st, 9nat) == Some(st_out),
        st_out.ip == st.ip + 45,
        !st_out.halted_ud2,
        st_out.rcx == Val64::CtxPtr,
        st_out.rsp_depth == st.rsp_depth,
        st_out.rdx == st.rdx,
        st_out.r8 == st.r8,
        st_out.r9 == st.r9,
        st_out.stack == st.stack,
        st_out.scalar_out == st.scalar_out,
        st_out.mem == st.mem.update(
            regions[dst as int].offset as int + st.r8 as int,
            spec_select_i64(
                st.mem[regions[cond as int].offset as int + st.r8 as int],
                st.mem[regions[t as int].offset as int + st.r8 as int],
                st.mem[regions[f as int].offset as int + st.r8 as int],
            ),
        ),
{
    let ip = st.ip;
    let vc = st.mem[regions[cond as int].offset as int + st.r8 as int];
    let vt = st.mem[regions[t as int].offset as int + st.r8 as int];
    let vf = st.mem[regions[f as int].offset as int + st.r8 as int];
    let p1 = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32);
    let p2 = seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8];
    let p3 = spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32);
    let p4 = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let p5 = spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32);
    let p6 = seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8];
    let p7 = seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8];
    let p8 = seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8];
    let p9 = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    lemma_subrange_split5(bytes, ip, p1 + p2 + p3 + p4 + p5, p6, p7, p8, p9);
    lemma_subrange_split5(bytes, ip, p1, p2, p3, p4, p5);
    let b1 = lemma_step_load_ctx_region(bytes, regions, st, 0x91u8, cond);
    let b2 = lemma_step_load_r11_from_r10_r8(bytes, regions, b1, cond);
    let b3 = lemma_step_load_ctx_region(bytes, regions, b2, 0x91u8, f);
    let b4 = lemma_step_load_r10_r8(bytes, regions, b3, f);
    let b5 = lemma_step_load_ctx_region(bytes, regions, b4, 0x91u8, t);
    let b6 = lemma_step_load_r10_from_r10_r8(bytes, regions, b5, t);
    let b7 = lemma_step_cmp_r11_zero(bytes, regions, b6, vc);
    let b8 = lemma_step_cmovne_rax_r10(bytes, regions, b7);
    let v_sel = spec_select_i64(vc, vt, vf);
    assert(b8.rax == Val64::Int(v_sel));
    let b9 = lemma_step_store_r9_r8(bytes, regions, b8, dst, v_sel);
    lemma_run_add(bytes, regions, st, b1, b2, 1nat, 1nat);
    lemma_run_add(bytes, regions, st, b2, b3, 2nat, 1nat);
    lemma_run_add(bytes, regions, st, b3, b4, 3nat, 1nat);
    lemma_run_add(bytes, regions, st, b4, b5, 4nat, 1nat);
    lemma_run_add(bytes, regions, st, b5, b6, 5nat, 1nat);
    lemma_run_add(bytes, regions, st, b6, b7, 6nat, 1nat);
    lemma_run_add(bytes, regions, st, b7, b8, 7nat, 1nat);
    lemma_run_add(bytes, regions, st, b8, b9, 8nat, 1nat);
    b9
}

proof fn lemma_emit_row_loop_fill(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    dst: u8,
    val: i64,
    nrows: usize,
    st_in: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, st_in.mem.len() as int, nrows),
        (dst as int) < MAX_REGIONS,
        0 <= hdr_ip,
        hdr_ip + 21 <= bytes.len(),
        bytes.subrange(hdr_ip, hdr_ip + 21) =~= spec_emit_row_loop(seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]),
        st_in.ip == hdr_ip,
        !st_in.halted_ud2,
        st_in.rdx == nrows,
        st_in.r8 <= nrows,
        st_in.r9 == Val64::RegionPtr(dst),
        st_in.rax == Val64::Int(val),
    ensures
        spec_v1_x86_run(bytes, regions, st_in, res.1) == Some(res.0),
        res.0.ip == hdr_ip + 21,
        !res.0.halted_ud2,
        res.0.rcx == st_in.rcx,
        res.0.rsp_depth == st_in.rsp_depth,
        res.0.rdx == nrows,
        res.0.stack == st_in.stack,
        res.0.scalar_out == st_in.scalar_out,
        res.0.mem =~= Seq::new(
            st_in.mem.len(),
            |idx: int|
                if regions[dst as int].offset as int + st_in.r8 as int <= idx
                    && idx < regions[dst as int].offset as int + nrows as int
                {
                    val
                } else {
                    st_in.mem[idx]
                },
        ),
    decreases nrows - st_in.r8,
{
    let body = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let s2 = lemma_step_loop_hdr(bytes, regions, hdr_ip, body, st_in);
    if st_in.r8 == nrows {
        (s2, 2nat)
    } else {
        lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
        let s3 = lemma_step_store_r9_r8(bytes, regions, s2, dst, val);
        let s5 = lemma_step_loop_latch(bytes, regions, hdr_ip, body, s3);
        lemma_run_add(bytes, regions, st_in, s2, s3, 2nat, 1nat);
        lemma_run_add(bytes, regions, st_in, s3, s5, 3nat, 2nat);
        let (fin, rest_n) = lemma_emit_row_loop_fill(bytes, regions, hdr_ip, dst, val, nrows, s5);
        lemma_run_add(bytes, regions, st_in, s5, fin, 5nat, rest_n);
        (fin, 5nat + rest_n)
    }
}

proof fn lemma_emit_row_loop_map_un(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    dst: u8,
    src: u8,
    uop: UnOpV1,
    nrows: usize,
    st_in: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, st_in.mem.len() as int, nrows),
        (dst as int) < MAX_REGIONS,
        (src as int) < MAX_REGIONS,
        spec_unop_v1_supported(uop),
        0 <= hdr_ip,
        ({
            let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_unop_alu(uop)
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
            let loop_bytes = spec_emit_row_loop(body);
            hdr_ip + loop_bytes.len() <= bytes.len()
                && bytes.subrange(hdr_ip, hdr_ip + loop_bytes.len()) =~= loop_bytes
        }),
        st_in.ip == hdr_ip,
        !st_in.halted_ud2,
        st_in.rdx == nrows,
        st_in.r8 <= nrows,
        st_in.r9 == Val64::RegionPtr(dst),
        st_in.r10 == Val64::RegionPtr(src),
    ensures ({
        let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
            + spec_emit_unop_alu(uop)
            + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
        let loop_len = spec_emit_row_loop(body).len();
        &&& spec_v1_x86_run(bytes, regions, st_in, res.1) == Some(res.0)
        &&& res.0.ip == hdr_ip + loop_len
        &&& !res.0.halted_ud2
        &&& res.0.rcx == st_in.rcx
        &&& res.0.rsp_depth == st_in.rsp_depth
        &&& res.0.rdx == nrows
        &&& res.0.stack == st_in.stack
        &&& res.0.scalar_out == st_in.scalar_out
        &&& res.0.mem =~= Seq::new(
            st_in.mem.len(),
            |idx: int|
                if regions[dst as int].offset as int + st_in.r8 as int <= idx
                    && idx < regions[dst as int].offset as int + nrows as int
                {
                    let k = idx - regions[dst as int].offset as int;
                    spec_eval_un(uop, st_in.mem[regions[src as int].offset as int + k])
                } else {
                    st_in.mem[idx]
                },
        )
    }),
    decreases nrows - st_in.r8,
{
    crate::emit_core::lemma_unop_len(uop);
    let alu = spec_emit_unop_alu(uop);
    let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] + alu + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let s2 = lemma_step_loop_hdr(bytes, regions, hdr_ip, body, st_in);
    if st_in.r8 == nrows {
        (s2, 2nat)
    } else {
        lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
        lemma_subrange_split3(
            bytes,
            hdr_ip + 9,
            seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8],
            alu,
            seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8],
        );
        let s_load = lemma_step_load_r10_r8(bytes, regions, s2, src);
        let v_src = st_in.mem[regions[src as int].offset as int + st_in.r8 as int];
        let (s_alu, alu_steps) = lemma_step_unop_alu(bytes, regions, s_load, uop, v_src);
        let s_st = lemma_step_store_r9_r8(bytes, regions, s_alu, dst, spec_eval_un(uop, v_src));
        let s_jmp = lemma_step_loop_latch(bytes, regions, hdr_ip, body, s_st);
        lemma_run_add(bytes, regions, st_in, s2, s_load, 2nat, 1nat);
        lemma_run_add(bytes, regions, st_in, s_load, s_alu, 3nat, alu_steps);
        lemma_run_add(bytes, regions, st_in, s_alu, s_st, 3nat + alu_steps, 1nat);
        lemma_run_add(bytes, regions, st_in, s_st, s_jmp, 4nat + alu_steps, 2nat);
        let (fin, rest_n) = lemma_emit_row_loop_map_un(bytes, regions, hdr_ip, dst, src, uop, nrows, s_jmp);
        lemma_run_add(bytes, regions, st_in, s_jmp, fin, 6nat + alu_steps, rest_n);
        if dst != src {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[src as int]));
        }
        assert forall|idx: int| 0 <= idx < st_in.mem.len() implies fin.mem[idx] == (
            if regions[dst as int].offset as int + st_in.r8 as int <= idx
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                spec_eval_un(uop, st_in.mem[regions[src as int].offset as int + k])
            } else {
                st_in.mem[idx]
            }
        ) by {
            if idx > regions[dst as int].offset as int + st_in.r8 as int
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                assert(regions[src as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
            }
        };
        (fin, 6nat + alu_steps + rest_n)
    }
}

proof fn lemma_emit_row_loop_map_bin(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    dst: u8,
    a: u8,
    b: u8,
    bop: BinOpV1,
    nrows: usize,
    st_in: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, st_in.mem.len() as int, nrows),
        (dst as int) < MAX_REGIONS,
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        spec_binop_v1_supported(bop),
        !matches!(bop, BinOpV1::Q16MulWide),
        0 <= hdr_ip,
        ({
            let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_binop_mem_r11(bop)
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
            let loop_bytes = spec_emit_row_loop(body);
            hdr_ip + loop_bytes.len() <= bytes.len()
                && bytes.subrange(hdr_ip, hdr_ip + loop_bytes.len()) =~= loop_bytes
        }),
        st_in.ip == hdr_ip,
        !st_in.halted_ud2,
        st_in.rdx == nrows,
        st_in.r8 <= nrows,
        st_in.r9 == Val64::RegionPtr(dst),
        st_in.r10 == Val64::RegionPtr(a),
        st_in.r11 == Val64::RegionPtr(b),
    ensures ({
        let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
            + spec_emit_binop_mem_r11(bop)
            + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
        let loop_len = spec_emit_row_loop(body).len();
        &&& spec_v1_x86_run(bytes, regions, st_in, res.1) == Some(res.0)
        &&& res.0.ip == hdr_ip + loop_len
        &&& !res.0.halted_ud2
        &&& res.0.rcx == st_in.rcx
        &&& res.0.rsp_depth == st_in.rsp_depth
        &&& res.0.rdx == nrows
        &&& res.0.stack == st_in.stack
        &&& res.0.scalar_out == st_in.scalar_out
        &&& res.0.mem =~= Seq::new(
            st_in.mem.len(),
            |idx: int|
                if regions[dst as int].offset as int + st_in.r8 as int <= idx
                    && idx < regions[dst as int].offset as int + nrows as int
                {
                    let k = idx - regions[dst as int].offset as int;
                    spec_eval_bin(
                        bop,
                        st_in.mem[regions[a as int].offset as int + k],
                        st_in.mem[regions[b as int].offset as int + k],
                    )
                } else {
                    st_in.mem[idx]
                },
        )
    }),
    decreases nrows - st_in.r8,
{
    crate::emit_core::lemma_binop_len(bop);
    let alu = spec_emit_binop_mem_r11(bop);
    let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] + alu + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let s2 = lemma_step_loop_hdr(bytes, regions, hdr_ip, body, st_in);
    if st_in.r8 == nrows {
        (s2, 2nat)
    } else {
        lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
        lemma_subrange_split3(
            bytes,
            hdr_ip + 9,
            seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8],
            alu,
            seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8],
        );
        let s_load = lemma_step_load_r10_r8(bytes, regions, s2, a);
        let va = st_in.mem[regions[a as int].offset as int + st_in.r8 as int];
        let vb = st_in.mem[regions[b as int].offset as int + st_in.r8 as int];
        let (s_alu, alu_steps) = lemma_step_binop_mem_r11(bytes, regions, s_load, bop, va, b);
        let s_st = lemma_step_store_r9_r8(bytes, regions, s_alu, dst, spec_eval_bin(bop, va, vb));
        let s_jmp = lemma_step_loop_latch(bytes, regions, hdr_ip, body, s_st);
        lemma_run_add(bytes, regions, st_in, s2, s_load, 2nat, 1nat);
        lemma_run_add(bytes, regions, st_in, s_load, s_alu, 3nat, alu_steps);
        lemma_run_add(bytes, regions, st_in, s_alu, s_st, 3nat + alu_steps, 1nat);
        lemma_run_add(bytes, regions, st_in, s_st, s_jmp, 4nat + alu_steps, 2nat);
        let (fin, rest_n) = lemma_emit_row_loop_map_bin(bytes, regions, hdr_ip, dst, a, b, bop, nrows, s_jmp);
        lemma_run_add(bytes, regions, st_in, s_jmp, fin, 6nat + alu_steps, rest_n);
        if dst != a {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[a as int]));
        }
        if dst != b {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[b as int]));
        }
        assert forall|idx: int| 0 <= idx < st_in.mem.len() implies fin.mem[idx] == (
            if regions[dst as int].offset as int + st_in.r8 as int <= idx
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                spec_eval_bin(
                    bop,
                    st_in.mem[regions[a as int].offset as int + k],
                    st_in.mem[regions[b as int].offset as int + k],
                )
            } else {
                st_in.mem[idx]
            }
        ) by {
            if idx > regions[dst as int].offset as int + st_in.r8 as int
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                assert(regions[a as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
                assert(regions[b as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
            }
        };
        (fin, 6nat + alu_steps + rest_n)
    }
}

proof fn lemma_emit_row_loop_map_select(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    dst: u8,
    cond: u8,
    t: u8,
    f: u8,
    nrows: usize,
    st_in: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, st_in.mem.len() as int, nrows),
        (dst as int) < MAX_REGIONS,
        (cond as int) < MAX_REGIONS,
        (t as int) < MAX_REGIONS,
        (f as int) < MAX_REGIONS,
        0 <= hdr_ip,
        ({
            let body = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
                + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
                + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
                + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
            let loop_bytes = spec_emit_row_loop(body);
            hdr_ip + loop_bytes.len() <= bytes.len()
                && bytes.subrange(hdr_ip, hdr_ip + loop_bytes.len()) =~= loop_bytes
        }),
        st_in.ip == hdr_ip,
        !st_in.halted_ud2,
        st_in.rdx == nrows,
        st_in.r8 <= nrows,
        st_in.rcx == Val64::CtxPtr,
        st_in.r9 == Val64::RegionPtr(dst),
    ensures
        spec_v1_x86_run(bytes, regions, st_in, res.1) == Some(res.0),
        res.0.ip == hdr_ip + 62,
        !res.0.halted_ud2,
        res.0.rcx == Val64::CtxPtr,
        res.0.rsp_depth == st_in.rsp_depth,
        res.0.rdx == nrows,
        res.0.stack == st_in.stack,
        res.0.scalar_out == st_in.scalar_out,
        res.0.mem =~= Seq::new(
            st_in.mem.len(),
            |idx: int|
                if regions[dst as int].offset as int + st_in.r8 as int <= idx
                    && idx < regions[dst as int].offset as int + nrows as int
                {
                    let k = idx - regions[dst as int].offset as int;
                    spec_select_i64(
                        st_in.mem[regions[cond as int].offset as int + k],
                        st_in.mem[regions[t as int].offset as int + k],
                        st_in.mem[regions[f as int].offset as int + k],
                    )
                } else {
                    st_in.mem[idx]
                },
        ),
    decreases nrows - st_in.r8,
{
    let body = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
        + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
        + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
        + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
        + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
        + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
        + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
        + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let s2 = lemma_step_loop_hdr(bytes, regions, hdr_ip, body, st_in);
    if st_in.r8 == nrows {
        (s2, 2nat)
    } else {
        lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
        let b9 = lemma_step_map_select_body(bytes, regions, s2, dst, cond, t, f);
        let b11 = lemma_step_loop_latch(bytes, regions, hdr_ip, body, b9);
        lemma_run_add(bytes, regions, st_in, s2, b9, 2nat, 9nat);
        lemma_run_add(bytes, regions, st_in, b9, b11, 11nat, 2nat);
        let (fin, rest_n) = lemma_emit_row_loop_map_select(bytes, regions, hdr_ip, dst, cond, t, f, nrows, b11);
        lemma_run_add(bytes, regions, st_in, b11, fin, 13nat, rest_n);
        if dst != cond {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[cond as int]));
        }
        if dst != t {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[t as int]));
        }
        if dst != f {
            assert(spec_regions_disjoint_pair(regions[dst as int], regions[f as int]));
        }
        assert forall|idx: int| 0 <= idx < st_in.mem.len() implies fin.mem[idx] == (
            if regions[dst as int].offset as int + st_in.r8 as int <= idx
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                spec_select_i64(
                    st_in.mem[regions[cond as int].offset as int + k],
                    st_in.mem[regions[t as int].offset as int + k],
                    st_in.mem[regions[f as int].offset as int + k],
                )
            } else {
                st_in.mem[idx]
            }
        ) by {
            if idx > regions[dst as int].offset as int + st_in.r8 as int
                && idx < regions[dst as int].offset as int + nrows as int
            {
                let k = idx - regions[dst as int].offset as int;
                assert(regions[cond as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
                assert(regions[t as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
                assert(regions[f as int].offset as int + k != regions[dst as int].offset as int + st_in.r8 as int);
            }
        };
        (fin, 13nat + rest_n)
    }
}

proof fn lemma_emit_row_loop_reduce_add(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    hdr_ip: int,
    src: u8,
    nrows: usize,
    st_in: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, st_in.mem.len() as int, nrows),
        (src as int) < MAX_REGIONS,
        0 <= hdr_ip,
        hdr_ip + 21 <= bytes.len(),
        bytes.subrange(hdr_ip, hdr_ip + 21) =~= spec_emit_row_loop(seq![0x4Bu8, 0x03u8, 0x04u8, 0xC2u8]),
        st_in.ip == hdr_ip,
        !st_in.halted_ud2,
        st_in.rdx == nrows,
        st_in.r8 <= nrows,
        st_in.r10 == Val64::RegionPtr(src),
        st_in.rax == Val64::Int(spec_fold(RedOp::Add, spec_region_seq(regions, st_in.mem, src as int).take(st_in.r8 as int))),
    ensures
        spec_v1_x86_run(bytes, regions, st_in, res.1) == Some(res.0),
        res.0.ip == hdr_ip + 21,
        !res.0.halted_ud2,
        res.0.rcx == st_in.rcx,
        res.0.rsp_depth == st_in.rsp_depth,
        res.0.rdx == nrows,
        res.0.stack == st_in.stack,
        res.0.mem == st_in.mem,
        res.0.scalar_out == st_in.scalar_out,
        res.0.rax == Val64::Int(spec_fold(RedOp::Add, spec_region_seq(regions, st_in.mem, src as int))),
    decreases nrows - st_in.r8,
{
    let body = seq![0x4Bu8, 0x03u8, 0x04u8, 0xC2u8];
    let sseq = spec_region_seq(regions, st_in.mem, src as int);
    let s2 = lemma_step_loop_hdr(bytes, regions, hdr_ip, body, st_in);
    if st_in.r8 == nrows {
        assert(sseq.take(nrows as int) =~= sseq);
        (s2, 2nat)
    } else {
        lemma_row_loop_hdr_latch_bytes(bytes, hdr_ip, body);
        let cur_acc = spec_fold(RedOp::Add, sseq.take(st_in.r8 as int));
        let s3 = lemma_step_add_r10_r8(bytes, regions, s2, src, cur_acc);
        let s5 = lemma_step_loop_latch(bytes, regions, hdr_ip, body, s3);
        assert(sseq.take(st_in.r8 as int + 1) =~= sseq.take(st_in.r8 as int).push(sseq[st_in.r8 as int]));
        block_ir_v1::lemma_fold_push(RedOp::Add, sseq.take(st_in.r8 as int), sseq[st_in.r8 as int]);
        lemma_run_add(bytes, regions, st_in, s2, s3, 2nat, 1nat);
        lemma_run_add(bytes, regions, st_in, s3, s5, 3nat, 2nat);
        let (fin, rest_n) = lemma_emit_row_loop_reduce_add(bytes, regions, hdr_ip, src, nrows, s5);
        lemma_run_add(bytes, regions, st_in, s5, fin, 5nat, rest_n);
        (fin, 5nat + rest_n)
    }
}

proof fn lemma_refine_op_set_const(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst: u8,
    val: i64,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst as int) < MAX_REGS,
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::SetConst { dst, val }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::SetConst { dst, val }).len()) =~= spec_emit_op(OpV1::SetConst { dst, val }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::SetConst { dst, val };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    reveal(spec_emit_op);
    lemma_subrange_split(bytes, ip0, spec_emit_mov_rax_imm64(val), spec_emit_store_reg(dst));
    let s1 = lemma_step_mov_rax_imm64(bytes, regions, x_st, val);
    let s2 = lemma_step_store_reg(bytes, regions, s1, dst, val);
    lemma_run_add(bytes, regions, x_st, s1, s2, 1nat, 1nat);
    lemma_stack_update_matches(x_st.stack, ir_st.regs, init_mask, dst, val);
    (s2, 2nat)
}

proof fn lemma_refine_op_fill(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst: u8,
    val_reg: u8,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst as int) < MAX_REGIONS,
        (val_reg as int) < MAX_REGS,
        spec_op_regs_initialized(OpV1::Fill { dst, val_reg }, init_mask),
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::Fill { dst, val_reg }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::Fill { dst, val_reg }).len()) =~= spec_emit_op(OpV1::Fill { dst, val_reg }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::Fill { dst, val_reg };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    reveal(spec_emit_op);
    lemma_reg_bit_in_mask(val_reg, init_mask);
    lemma_subrange_split4(
        bytes,
        ip0,
        spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32),
        spec_emit_load_reg(val_reg),
        seq![0x4Du8, 0x31u8, 0xC0u8],
        spec_emit_row_loop(seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]),
    );
    let s1 = lemma_step_load_ctx_region(bytes, regions, x_st, 0x89u8, dst);
    let s2 = lemma_step_load_reg(bytes, regions, s1, val_reg);
    let s3 = lemma_step_xor_r8(bytes, regions, s2);
    lemma_run_add(bytes, regions, x_st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s2, s3, 2nat, 1nat);
    let (fin, ln) = lemma_emit_row_loop_fill(bytes, regions, ip0 + 18, dst, ir_st.regs[val_reg as int], nrows, s3);
    lemma_run_add(bytes, regions, x_st, s3, fin, 3nat, ln);
    assert((init_mask | 0u32) == init_mask) by (bit_vector);
    (fin, 3nat + ln)
}

proof fn lemma_refine_op_map_un(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst: u8,
    src: u8,
    uop: UnOpV1,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst as int) < MAX_REGIONS,
        (src as int) < MAX_REGIONS,
        spec_unop_v1_supported(uop),
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::MapUn { dst, src, op: uop }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::MapUn { dst, src, op: uop }).len())
            =~= spec_emit_op(OpV1::MapUn { dst, src, op: uop }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::MapUn { dst, src, op: uop };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    reveal(spec_emit_op);
    let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] + spec_emit_unop_alu(uop) + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    lemma_subrange_split4(
        bytes,
        ip0,
        spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32),
        spec_emit_load_ctx_ptr(0x91u8, ((src as int) * 8) as u32),
        seq![0x4Du8, 0x31u8, 0xC0u8],
        spec_emit_row_loop(body),
    );
    let s1 = lemma_step_load_ctx_region(bytes, regions, x_st, 0x89u8, dst);
    let s2 = lemma_step_load_ctx_region(bytes, regions, s1, 0x91u8, src);
    let s3 = lemma_step_xor_r8(bytes, regions, s2);
    lemma_run_add(bytes, regions, x_st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s2, s3, 2nat, 1nat);
    let (fin, ln) = lemma_emit_row_loop_map_un(bytes, regions, ip0 + 17, dst, src, uop, nrows, s3);
    lemma_run_add(bytes, regions, x_st, s3, fin, 3nat, ln);
    assert((init_mask | 0u32) == init_mask) by (bit_vector);
    (fin, 3nat + ln)
}

proof fn lemma_refine_op_map_bin(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst: u8,
    a: u8,
    b: u8,
    bop: BinOpV1,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst as int) < MAX_REGIONS,
        (a as int) < MAX_REGIONS,
        (b as int) < MAX_REGIONS,
        spec_binop_v1_supported(bop),
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }).len())
            =~= spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::MapBin { dst, a, b, op: bop };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    if matches!(bop, BinOpV1::Q16MulWide) {
        return lemma_refine_op_q16_mul_wide(bytes, regions, ip0, dst, a, b, init_mask, nrows, ir_st, x_st);
    }
    reveal(spec_emit_op);
    let body = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8] + spec_emit_binop_mem_r11(bop) + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    lemma_subrange_split5(
        bytes,
        ip0,
        spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32),
        spec_emit_load_ctx_ptr(0x91u8, ((a as int) * 8) as u32),
        spec_emit_load_ctx_ptr(0x99u8, ((b as int) * 8) as u32),
        seq![0x4Du8, 0x31u8, 0xC0u8],
        spec_emit_row_loop(body),
    );
    let s1 = lemma_step_load_ctx_region(bytes, regions, x_st, 0x89u8, dst);
    let s2 = lemma_step_load_ctx_region(bytes, regions, s1, 0x91u8, a);
    let s3 = lemma_step_load_ctx_region(bytes, regions, s2, 0x99u8, b);
    let s4 = lemma_step_xor_r8(bytes, regions, s3);
    lemma_run_add(bytes, regions, x_st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s2, s3, 2nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s3, s4, 3nat, 1nat);
    let (fin, ln) = lemma_emit_row_loop_map_bin(bytes, regions, ip0 + 24, dst, a, b, bop, nrows, s4);
    lemma_run_add(bytes, regions, x_st, s4, fin, 4nat, ln);
    assert((init_mask | 0u32) == init_mask) by (bit_vector);
    (fin, 4nat + ln)
}

proof fn lemma_refine_op_map_select(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst: u8,
    cond: u8,
    t: u8,
    f: u8,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst as int) < MAX_REGIONS,
        (cond as int) < MAX_REGIONS,
        (t as int) < MAX_REGIONS,
        (f as int) < MAX_REGIONS,
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::MapSelect { dst, cond, t, f }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::MapSelect { dst, cond, t, f }).len())
            =~= spec_emit_op(OpV1::MapSelect { dst, cond, t, f }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::MapSelect { dst, cond, t, f };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    reveal(spec_emit_op);
    let body = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
        + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
        + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
        + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
        + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
        + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
        + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
        + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    lemma_subrange_split3(
        bytes,
        ip0,
        spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32),
        seq![0x4Du8, 0x31u8, 0xC0u8],
        spec_emit_row_loop(body),
    );
    let s1 = lemma_step_load_ctx_region(bytes, regions, x_st, 0x89u8, dst);
    let s2 = lemma_step_xor_r8(bytes, regions, s1);
    lemma_run_add(bytes, regions, x_st, s1, s2, 1nat, 1nat);
    let (fin, ln) = lemma_emit_row_loop_map_select(bytes, regions, ip0 + 10, dst, cond, t, f, nrows, s2);
    lemma_run_add(bytes, regions, x_st, s2, fin, 2nat, ln);
    assert((init_mask | 0u32) == init_mask) by (bit_vector);
    (fin, 2nat + ln)
}

proof fn lemma_refine_op_reduce_add(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    dst_reg: u8,
    src: u8,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        (dst_reg as int) < MAX_REGS,
        (src as int) < MAX_REGIONS,
        0 <= ip0,
        ip0 + spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add }).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add }).len())
            =~= spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add }),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let op = OpV1::Reduce { dst_reg, src, op: RedOp::Add };
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    reveal(spec_emit_op);
    lemma_subrange_split5(
        bytes,
        ip0,
        spec_emit_load_ctx_ptr(0x91u8, ((src as int) * 8) as u32),
        seq![0x48u8, 0x31u8, 0xC0u8],
        seq![0x4Du8, 0x31u8, 0xC0u8],
        spec_emit_row_loop(seq![0x4Bu8, 0x03u8, 0x04u8, 0xC2u8]),
        spec_emit_store_reg(dst_reg),
    );
    let s1 = lemma_step_load_ctx_region(bytes, regions, x_st, 0x91u8, src);
    let s2 = lemma_step_xor_rax(bytes, regions, s1);
    let s3 = lemma_step_xor_r8(bytes, regions, s2);
    lemma_run_add(bytes, regions, x_st, s1, s2, 1nat, 1nat);
    lemma_run_add(bytes, regions, x_st, s2, s3, 2nat, 1nat);
    assert(spec_region_seq(regions, s3.mem, src as int).take(0).len() == 0);
    let (s_loop, ln) = lemma_emit_row_loop_reduce_add(bytes, regions, ip0 + 13, src, nrows, s3);
    lemma_run_add(bytes, regions, x_st, s3, s_loop, 3nat, ln);
    let acc = spec_fold(RedOp::Add, spec_region_seq(regions, ir_st.mem, src as int));
    let s_fin = lemma_step_store_reg(bytes, regions, s_loop, dst_reg, acc);
    lemma_run_add(bytes, regions, x_st, s_loop, s_fin, 3nat + ln, 1nat);
    lemma_stack_update_matches(x_st.stack, ir_st.regs, init_mask, dst_reg, acc);
    (s_fin, 4nat + ln)
}

/// Per-op concrete byte-refinement lemma: executing `spec_emit_op(op)` matches `spec_step_op(op, ...)`.
proof fn lemma_emit_single_op_refines(
    bytes: Seq<u8>,
    regions: Seq<RegionDesc>,
    ip0: int,
    op: OpV1,
    init_mask: u32,
    nrows: usize,
    ir_st: V1State,
    x_st: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_uniform_regions_wf(regions, ir_st.mem.len() as int, nrows),
        ir_st.regs.len() == MAX_REGS,
        spec_op_v1_supported(op),
        spec_op_regs_initialized(op, init_mask),
        0 <= ip0,
        ip0 + spec_emit_op(op).len() <= bytes.len(),
        bytes.subrange(ip0, ip0 + spec_emit_op(op).len()) =~= spec_emit_op(op),
        x_st.ip == ip0,
        !x_st.halted_ud2,
        x_st.rsp_depth == V1_FRAME_BYTES as int,
        x_st.rcx == Val64::CtxPtr,
        x_st.rdx == nrows,
        x_st.mem =~= ir_st.mem,
        spec_stack_matches_regs(x_st.stack, ir_st.regs, init_mask),
    ensures ({
        let ir1 = spec_step_op(op, regions, ir_st);
        &&& spec_v1_x86_run(bytes, regions, x_st, res.1) == Some(res.0)
        &&& res.0.ip == ip0 + spec_emit_op(op).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x_st.scalar_out
        &&& res.0.mem =~= ir1.mem
        &&& spec_stack_matches_regs(res.0.stack, ir1.regs, init_mask | spec_op_reg_writes_mask(op))
    }),
{
    match op {
        OpV1::SetConst { dst, val } =>
            lemma_refine_op_set_const(bytes, regions, ip0, dst, val, init_mask, nrows, ir_st, x_st),
        OpV1::Fill { dst, val_reg } =>
            lemma_refine_op_fill(bytes, regions, ip0, dst, val_reg, init_mask, nrows, ir_st, x_st),
        OpV1::MapUn { dst, src, op: uop } =>
            lemma_refine_op_map_un(bytes, regions, ip0, dst, src, uop, init_mask, nrows, ir_st, x_st),
        OpV1::MapBin { dst, a, b, op: bop } =>
            lemma_refine_op_map_bin(bytes, regions, ip0, dst, a, b, bop, init_mask, nrows, ir_st, x_st),
        OpV1::MapSelect { dst, cond, t, f } =>
            lemma_refine_op_map_select(bytes, regions, ip0, dst, cond, t, f, init_mask, nrows, ir_st, x_st),
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } =>
            lemma_refine_op_reduce_add(bytes, regions, ip0, dst_reg, src, init_mask, nrows, ir_st, x_st),
        _ => (x_st, 0nat),
    }
}

proof fn lemma_prog_bytes_op_slice(
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    k: int,
)
    requires 1 <= k <= prog.len(),
    ensures ({
        let bytes = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
        let ip_prev: int = 7 + spec_emit_ops_prefix(prog, k - 1).len() as int;
        let op_bytes = spec_emit_op(prog[k - 1]);
        &&& ip_prev + op_bytes.len() <= bytes.len()
        &&& bytes.subrange(ip_prev, ip_prev + op_bytes.len()) =~= op_bytes
    }),
{
    let bytes = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
    let p_pro = spec_emit_prologue();
    let p_ops = spec_emit_ops_prefix(prog, prog.len() as int);
    let p_exp = spec_emit_scalar_export(has_scalar_export, export_scalar_reg);
    let p_epi = spec_emit_epilogue();
    assert(bytes.subrange(0, bytes.len() as int) =~= p_pro + p_ops + p_exp + p_epi);
    lemma_subrange_split4(bytes, 0, p_pro, p_ops, p_exp, p_epi);
    lemma_emit_ops_prefix_is_prefix(prog, k, prog.len() as int);
    let p_k = spec_emit_ops_prefix(prog, k);
    assert(bytes.subrange(7, 7 + p_k.len() as int) =~= p_ops.subrange(0, p_k.len() as int));
    assert(p_k =~= spec_emit_ops_prefix(prog, k - 1) + spec_emit_op(prog[k - 1]));
    lemma_subrange_split(bytes, 7, spec_emit_ops_prefix(prog, k - 1), spec_emit_op(prog[k - 1]));
}

proof fn lemma_prog_bytes_sections(
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
)
    ensures ({
        let bytes = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
        let p_ops = spec_emit_ops_prefix(prog, prog.len() as int);
        let ip_exp: int = 7 + p_ops.len() as int;
        let exp_len: int = if has_scalar_export { 18 } else { 0 };
        let ip_epi: int = ip_exp + exp_len;
        &&& bytes.len() == ip_epi + 9
        &&& bytes.subrange(0, 7) =~= seq![0x48u8, 0x81u8, 0xECu8] + spec_le32(V1_FRAME_BYTES)
        &&& (has_scalar_export ==> {
            &&& bytes.subrange(ip_exp, ip_exp + 7) =~= spec_emit_load_ctx_ptr(0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF)
            &&& bytes.subrange(ip_exp + 7, ip_exp + 15) =~= spec_emit_load_reg(export_scalar_reg)
            &&& bytes.subrange(ip_exp + 15, ip_exp + 18) =~= seq![0x49u8, 0x89u8, 0x02u8]
        })
        &&& bytes.subrange(ip_epi, ip_epi + 7) =~= seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES)
        &&& bytes.subrange(ip_epi + 7, ip_epi + 9) =~= seq![0x0Fu8, 0x0Bu8]
    }),
{
    let bytes = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
    let p_pro = spec_emit_prologue();
    let p_ops = spec_emit_ops_prefix(prog, prog.len() as int);
    let p_exp = spec_emit_scalar_export(has_scalar_export, export_scalar_reg);
    let p_epi = spec_emit_epilogue();
    assert(bytes.subrange(0, bytes.len() as int) =~= p_pro + p_ops + p_exp + p_epi);
    lemma_subrange_split4(bytes, 0, p_pro, p_ops, p_exp, p_epi);
    let ip_exp: int = 7 + p_ops.len() as int;
    if has_scalar_export {
        lemma_subrange_split3(
            bytes,
            ip_exp,
            spec_emit_load_ctx_ptr(0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF),
            spec_emit_load_reg(export_scalar_reg),
            seq![0x49u8, 0x89u8, 0x02u8],
        );
    }
    let ip_epi: int = ip_exp + p_exp.len() as int;
    lemma_subrange_split(
        bytes,
        ip_epi,
        seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES),
        seq![0x0Fu8, 0x0Bu8],
    );
}

proof fn lemma_emit_prefix_refines(
    bytes: Seq<u8>,
    prog: Seq<OpV1>,
    k: int,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    nrows: usize,
    ir0: V1State,
    x0: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_prog_v1_subset_ok(prog, ro_input_mask, has_scalar_export, export_scalar_reg),
        0 <= k <= prog.len(),
        bytes == spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg),
        spec_uniform_regions_wf(regions, ir0.mem.len() as int, nrows),
        ir0.regs.len() == MAX_REGS,
        x0.ip == 7,
        !x0.halted_ud2,
        x0.rsp_depth == V1_FRAME_BYTES as int,
        x0.rcx == Val64::CtxPtr,
        x0.rdx == nrows,
        x0.stack.len() == V1_STACK_SLOTS,
        x0.mem =~= ir0.mem,
    ensures ({
        let ir_k = spec_run_slice(prog, regions, ir0, 0, k);
        &&& spec_v1_x86_run(bytes, regions, x0, res.1) == Some(res.0)
        &&& res.0.ip == 7 + spec_emit_ops_prefix(prog, k).len()
        &&& !res.0.halted_ud2
        &&& res.0.rsp_depth == V1_FRAME_BYTES as int
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.scalar_out == x0.scalar_out
        &&& res.0.mem =~= ir_k.mem
        &&& spec_stack_matches_regs(res.0.stack, ir_k.regs, spec_init_regs_after(prog, k))
    }),
    decreases k,
{
    if k == 0 {
        assert(spec_v1_x86_run(bytes, regions, x0, 0nat) == Some(x0));
        assert(spec_stack_matches_regs(x0.stack, ir0.regs, 0u32)) by {
            assert forall|r: int| 0 <= r < MAX_REGS && (0u32 & spec_reg_bit(r as u8)) != 0u32 implies
                x0.stack[r] == Val64::Int(ir0.regs[r])
            by {
                let b = spec_reg_bit(r as u8);
                assert((0u32 & b) == 0u32) by (bit_vector);
            };
        };
        (x0, 0nat)
    } else {
        let (x_prev, n_prev) = lemma_emit_prefix_refines(
            bytes, prog, k - 1, regions, ro_input_mask, has_scalar_export, export_scalar_reg, nrows, ir0, x0,
        );
        let ir_prev = spec_run_slice(prog, regions, ir0, 0, k - 1);
        let op = prog[k - 1];
        lemma_straight_slice_snoc(prog, regions, ro_input_mask, has_scalar_export, export_scalar_reg, ir0, k);
        lemma_straight_slice_preserves_lens(prog, regions, ro_input_mask, has_scalar_export, export_scalar_reg, ir0, k - 1);
        let ip_prev: int = 7 + spec_emit_ops_prefix(prog, k - 1).len() as int;
        lemma_prog_bytes_op_slice(prog, has_scalar_export, export_scalar_reg, k);
        let (x_fin, n_op) = lemma_emit_single_op_refines(
            bytes, regions, ip_prev, op, spec_init_regs_after(prog, k - 1), nrows, ir_prev, x_prev,
        );
        lemma_run_add(bytes, regions, x0, x_prev, x_fin, n_prev, n_op);
        (x_fin, n_prev + n_op)
    }
}

proof fn lemma_emit_ops_prefix_is_prefix(prog: Seq<OpV1>, a: int, b: int)
    requires 0 <= a <= b <= prog.len(),
    ensures
        spec_emit_ops_prefix(prog, a).len() <= spec_emit_ops_prefix(prog, b).len(),
        spec_emit_ops_prefix(prog, b).subrange(0, spec_emit_ops_prefix(prog, a).len() as int)
            =~= spec_emit_ops_prefix(prog, a),
    decreases b - a,
{
    if a < b {
        lemma_emit_ops_prefix_is_prefix(prog, a, b - 1);
    }
}

proof fn lemma_straight_slice_wf(
    prog: Seq<OpV1>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    lo: int,
    hi: int,
)
    requires
        spec_prog_v1_subset_ok(prog, ro_input_mask, has_scalar_export, export_scalar_reg),
        0 <= lo <= hi <= prog.len(),
    ensures
        block_ir_v1::spec_slice_wf(prog, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        assert(spec_op_v1_supported(prog[lo]));
        lemma_straight_slice_wf(prog, ro_input_mask, has_scalar_export, export_scalar_reg, lo + 1, hi);
    }
}

// Prove the shape fact on a single state, independently of the recursive slice.
proof fn lemma_supported_step_lens(op: OpV1, regions: Seq<RegionDesc>, st: V1State)
    requires
        spec_op_v1_supported(op),
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
    ensures
        spec_step_op(op, regions, st).mem.len() == st.mem.len(),
        spec_step_op(op, regions, st).regs.len() == MAX_REGS,
{
    match op {
        OpV1::Fill { .. } => {}
        OpV1::MapUn { .. } => {}
        OpV1::MapBin { .. } => {}
        OpV1::MapSelect { .. } => {}
        _ => {}
    }
}

pub proof fn lemma_supported_slice_lens(
    prog: Seq<OpV1>, regions: Seq<RegionDesc>, st: V1State, lo: int, hi: int,
)
    requires
        0 <= lo <= hi <= prog.len(),
        forall|i: int| lo <= i < hi ==> spec_op_v1_supported(#[trigger] prog[i]),
        spec_regions_wf(regions, st.mem.len() as int),
        st.regs.len() == MAX_REGS,
    ensures
        spec_run_slice(prog, regions, st, lo, hi).mem.len() == st.mem.len(),
        spec_run_slice(prog, regions, st, lo, hi).regs.len() == MAX_REGS,
    decreases hi - lo,
{
    if lo < hi {
        let op = prog[lo];
        lemma_supported_step_lens(op, regions, st);
        lemma_supported_slice_lens(prog, regions, spec_step_op(op, regions, st), lo + 1, hi);
    }
}

proof fn lemma_straight_slice_preserves_lens(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    st0: V1State,
    k: int,
)
    requires
        spec_prog_v1_subset_ok(prog, ro_input_mask, has_scalar_export, export_scalar_reg),
        0 <= k <= prog.len(),
        spec_regions_wf(regions, st0.mem.len() as int),
        st0.regs.len() == MAX_REGS,
    ensures
        spec_run_slice(prog, regions, st0, 0, k).mem.len() == st0.mem.len(),
        spec_run_slice(prog, regions, st0, 0, k).regs.len() == MAX_REGS,
{
    lemma_supported_slice_lens(prog, regions, st0, 0, k);
}

proof fn lemma_straight_slice_snoc(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    st0: V1State,
    k: int,
)
    requires
        spec_prog_v1_subset_ok(prog, ro_input_mask, has_scalar_export, export_scalar_reg),
        1 <= k <= prog.len(),
    ensures
        spec_run_slice(prog, regions, st0, 0, k)
            == spec_step_op(prog[k - 1], regions, spec_run_slice(prog, regions, st0, 0, k - 1)),
{
    lemma_straight_slice_wf(prog, ro_input_mask, has_scalar_export, export_scalar_reg, 0, k - 1);
    lemma_straight_slice_wf(prog, ro_input_mask, has_scalar_export, export_scalar_reg, k - 1, k);
    block_ir_v1::lemma_run_slice_seq_compose(prog, regions, st0, 0, k - 1, k);
    let prev = spec_run_slice(prog, regions, st0, 0, k - 1);
    let op = prog[k - 1];
    assert(spec_op_v1_supported(op));
    match op {
        OpV1::SetConst { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. } => {
            let next = spec_step_op(op, regions, prev);
            assert(spec_run_slice(prog, regions, next, k, k) == next);
        }
        _ => {}
    }
}

/// Whole-Program Concrete x86-64 Refinement Theorem for the Step 7 / Step 8A Ring-3 IR v1 Subset:
/// Executing the exact emitted bytes from ANY arbitrary volatile GPRs, flags, and 304-byte
/// stack scratch (with `rcx == Val64::CtxPtr`) terminates cleanly at `ud2`, restores `rsp_depth == 0`
/// and `rcx == Val64::CtxPtr`, preserves `rdx`, refines `block_ir_v1::spec_run_prog(prog, regions, ir0).mem`
/// bit-for-bit, and writes the exact `export_scalar_reg` value to `scalar_out` when `has_scalar_export` is true.
pub proof fn lemma_emit_v1_exec_refines_ir_v1(
    prog: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    nrows: usize,
    ir0: V1State,
    x0: V1X86State,
) -> (res: (V1X86State, nat))
    requires
        spec_prog_v1_subset_ok(prog, ro_input_mask, has_scalar_export, export_scalar_reg),
        spec_uniform_regions_wf(regions, ir0.mem.len() as int, nrows),
        ir0.regs.len() == MAX_REGS,
        x0.ip == 0,
        !x0.halted_ud2,
        x0.rsp_depth == 0,
        x0.rcx == Val64::CtxPtr,
        x0.rdx == nrows,
        x0.stack.len() == V1_STACK_SLOTS,
        x0.mem =~= ir0.mem,
    ensures ({
        let bytes = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
        let ir_fin = spec_run_prog(prog, regions, ir0);
        &&& spec_v1_x86_run(bytes, regions, x0, res.1) == Some(res.0)
        &&& res.0.halted_ud2
        &&& res.0.ip == bytes.len() - 2
        &&& res.0.rsp_depth == 0
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.stack.len() == V1_STACK_SLOTS
        &&& res.0.mem =~= ir_fin.mem
        &&& (has_scalar_export ==> res.0.scalar_out == ir_fin.regs[export_scalar_reg as int])
        &&& (!has_scalar_export ==> res.0.scalar_out == x0.scalar_out)
    }),
{
    let bytes = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
    lemma_prog_bytes_sections(prog, has_scalar_export, export_scalar_reg);
    // Prologue: sub rsp, 304
    let x1 = lemma_step_sub_rsp(bytes, regions, x0, V1_FRAME_BYTES);
    // All ops in `prog`
    let (x_ops, n_ops) = lemma_emit_prefix_refines(
        bytes, prog, prog.len() as int, regions, ro_input_mask, has_scalar_export, export_scalar_reg, nrows, ir0, x1,
    );
    lemma_run_add(bytes, regions, x0, x1, x_ops, 1nat, n_ops);
    let ir_fin = spec_run_prog(prog, regions, ir0);
    assert(ir_fin == spec_run_slice(prog, regions, ir0, 0, prog.len() as int));
    // Optional checked scalar export store
    let (x_post_exp, n_exp): (V1X86State, nat) = if has_scalar_export {
        assert(x_ops.stack[export_scalar_reg as int] == Val64::Int(ir_fin.regs[export_scalar_reg as int]));
        let e1 = lemma_step_load_ctx_scalar_out(bytes, regions, x_ops);
        let e2 = lemma_step_load_reg(bytes, regions, e1, export_scalar_reg);
        let e3 = lemma_step_store_scalar_out(bytes, regions, e2, ir_fin.regs[export_scalar_reg as int]);
        lemma_run_add(bytes, regions, x_ops, e1, e2, 1nat, 1nat);
        lemma_run_add(bytes, regions, x_ops, e2, e3, 2nat, 1nat);
        (e3, 3nat)
    } else {
        assert(spec_v1_x86_run(bytes, regions, x_ops, 0nat) == Some(x_ops));
        (x_ops, 0nat)
    };
    lemma_run_add(bytes, regions, x0, x_ops, x_post_exp, 1nat + n_ops, n_exp);
    // Epilogue: add rsp, 304; ud2
    let x_add = lemma_step_add_rsp(bytes, regions, x_post_exp, V1_FRAME_BYTES);
    let x_ud2 = lemma_step_ud2(bytes, regions, x_add);
    lemma_run_add(bytes, regions, x_post_exp, x_add, x_ud2, 1nat, 1nat);
    lemma_run_add(bytes, regions, x0, x_post_exp, x_ud2, 1nat + n_ops + n_exp, 2nat);
    (x_ud2, 3nat + n_ops + n_exp)
}

} // verus! (refine)
} // mod refine

// ============================================================================
// Section 4d: Multi-Chunk Whole-Program Refinement Composition
// (Isolated sibling module — composes `lemma_emit_v1_exec_refines_ir_v1` cleanly)
// ============================================================================
mod refine_chunks {
use crate::emit_core::{
    spec_emit_prog_v1, spec_op_v1_supported, spec_prog_v1_subset_ok, V1_STACK_SLOTS,
};
use crate::refine::lemma_emit_v1_exec_refines_ir_v1;
use crate::refine_core::{spec_uniform_regions_wf, spec_v1_x86_run, V1X86State, Val64};
use block_ir_v1::{
    spec_regions_wf, spec_run_prog, spec_run_slice, spec_step_op, OpV1, RegionDesc, V1State,
    MAX_REGS,
};
use vstd::prelude::*;

verus! {

/// Concatenation of a sequence of straight-line IR v1 chunks into one logical program.
pub open spec fn spec_concat_chunks(chunks: Seq<Seq<OpV1>>) -> Seq<OpV1>
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        Seq::empty()
    } else {
        spec_concat_chunks(chunks.take(chunks.len() - 1)) + chunks[chunks.len() - 1]
    }
}

/// Sequential Ring-3 dispatch of verified chunks `chunks[0..chunks.len())` on shared `regions`
/// and `AttemptCtxV1`, resetting `ip = 0, halted_ud2 = false` at each chunk boundary and enabling
/// the scalar export port on the final chunk when `has_scalar_export` is true.
pub open spec fn spec_v1_x86_run_chunks(
    chunks: Seq<Seq<OpV1>>,
    regions: Seq<RegionDesc>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    x0: V1X86State,
    step_counts: Seq<nat>,
) -> Option<V1X86State>
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        if step_counts.len() == 0 { Some(x0) } else { None }
    } else if step_counts.len() != chunks.len() {
        None
    } else {
        let n = chunks.len() - 1;
        match spec_v1_x86_run_chunks(
            chunks.take(n),
            regions,
            false,
            0u8,
            x0,
            step_counts.take(n),
        ) {
            None => None,
            Some(x_prev) => {
                let x_in = V1X86State { ip: 0, halted_ud2: false, ..x_prev };
                let bytes = spec_emit_prog_v1(chunks[n], has_scalar_export, export_scalar_reg);
                spec_v1_x86_run(bytes, regions, x_in, step_counts[n])
            }
        }
    }
}

proof fn lemma_straight_run_slice_shift(
    p: Seq<OpV1>,
    q: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    lo: int,
    hi: int,
)
    requires
        0 <= lo <= hi <= q.len(),
        forall|i: int| lo <= i < hi ==> spec_op_v1_supported(#[trigger] q[i]),
    ensures
        spec_run_slice(p + q, regions, st, p.len() + lo, p.len() + hi)
            == spec_run_slice(q, regions, st, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        let pq = p + q;
        assert(pq[p.len() + lo] == q[lo]);
        let op = q[lo];
        assert(spec_op_v1_supported(op));
        let next = spec_step_op(op, regions, st);
        lemma_straight_run_slice_shift(p, q, regions, next, lo + 1, hi);
    }
}

proof fn lemma_straight_run_slice_prefix(
    p: Seq<OpV1>,
    q: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st: V1State,
    lo: int,
    hi: int,
)
    requires
        0 <= lo <= hi <= p.len(),
        forall|i: int| lo <= i < hi ==> spec_op_v1_supported(#[trigger] p[i]),
    ensures
        spec_run_slice(p + q, regions, st, lo, hi)
            == spec_run_slice(p, regions, st, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        let pq = p + q;
        assert(pq[lo] == p[lo]);
        let op = p[lo];
        assert(spec_op_v1_supported(op));
        let next = spec_step_op(op, regions, st);
        lemma_straight_run_slice_prefix(p, q, regions, next, lo + 1, hi);
    }
}

proof fn lemma_straight_slice_wf_supported(prog: Seq<OpV1>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= prog.len(),
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
    ensures
        block_ir_v1::spec_slice_wf(prog, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        assert(spec_op_v1_supported(prog[lo]));
        lemma_straight_slice_wf_supported(prog, lo + 1, hi);
    }
}

proof fn lemma_run_prog_concat_straight(
    p: Seq<OpV1>,
    q: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    st0: V1State,
)
    requires
        forall|i: int| 0 <= i < p.len() ==> spec_op_v1_supported(#[trigger] p[i]),
        forall|j: int| 0 <= j < q.len() ==> spec_op_v1_supported(#[trigger] q[j]),
    ensures
        spec_run_prog(p + q, regions, st0) == spec_run_prog(q, regions, spec_run_prog(p, regions, st0)),
{
    let pq = p + q;
    assert forall|k: int| 0 <= k < pq.len() implies spec_op_v1_supported(#[trigger] pq[k]) by {
        if k < p.len() {
            assert(pq[k] == p[k]);
        } else {
            assert(pq[k] == q[k - p.len()]);
        }
    };
    lemma_straight_slice_wf_supported(pq, 0, p.len() as int);
    lemma_straight_slice_wf_supported(pq, p.len() as int, pq.len() as int);
    block_ir_v1::lemma_run_slice_seq_compose(pq, regions, st0, 0, p.len() as int, pq.len() as int);
    lemma_straight_run_slice_prefix(p, q, regions, st0, 0, p.len() as int);
    let mid = spec_run_prog(p, regions, st0);
    lemma_straight_run_slice_shift(p, q, regions, mid, 0, q.len() as int);
}

proof fn lemma_concat_chunks_supported(chunks: Seq<Seq<OpV1>>, ro_input_mask: u16, has_scalar_export: bool, export_scalar_reg: u8)
    requires
        forall|c: int| 0 <= c < chunks.len() ==>
            spec_prog_v1_subset_ok(
                #[trigger] chunks[c],
                ro_input_mask,
                if c == chunks.len() - 1 { has_scalar_export } else { false },
                if c == chunks.len() - 1 { export_scalar_reg } else { 0u8 },
            ),
    ensures
        forall|i: int| 0 <= i < spec_concat_chunks(chunks).len() ==>
            spec_op_v1_supported(#[trigger] spec_concat_chunks(chunks)[i]),
    decreases chunks.len(),
{
    if chunks.len() > 0 {
        let n = chunks.len() - 1;
        let pre = chunks.take(n);
        assert forall|c: int| 0 <= c < pre.len() implies
            spec_prog_v1_subset_ok(#[trigger] pre[c], ro_input_mask, false, 0u8)
        by {
            assert(pre[c] == chunks[c]);
        };
        lemma_concat_chunks_supported(pre, ro_input_mask, false, 0u8);
        let p = spec_concat_chunks(pre);
        let q = chunks[n];
        let pq = p + q;
        assert(spec_concat_chunks(chunks) == pq);
        assert forall|i: int| 0 <= i < pq.len() implies spec_op_v1_supported(#[trigger] pq[i]) by {
            if i < p.len() {
                assert(pq[i] == p[i]);
            } else {
                assert(pq[i] == q[i - p.len()]);
            }
        };
    }
}

proof fn lemma_run_prog_preserves_lens_supported(prog: Seq<OpV1>, regions: Seq<RegionDesc>, st0: V1State, k: int)
    requires
        0 <= k <= prog.len(),
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
        spec_regions_wf(regions, st0.mem.len() as int),
        st0.regs.len() == MAX_REGS,
    ensures
        spec_run_slice(prog, regions, st0, 0, k).mem.len() == st0.mem.len(),
        spec_run_slice(prog, regions, st0, 0, k).regs.len() == MAX_REGS,
{
    crate::refine::lemma_supported_slice_lens(prog, regions, st0, 0, k);
}

/// Multi-Chunk Whole-Program Concrete x86-64 Refinement Theorem (Step 8A):
/// Executing any non-empty sequence of independently verified `EmittedV1Block` chunks
/// sequentially on shared `regions` and `AttemptCtxV1` (with RO inputs untouched and scalar
/// export emitted on the final chunk) refines `block_ir_v1::spec_run_prog` of the concatenated
/// whole program bit-for-bit across all memory cells and the exported scalar value.
pub proof fn lemma_emit_v1_multi_chunk_refines_ir_v1(
    chunks: Seq<Seq<OpV1>>,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    nrows: usize,
    ir0: V1State,
    x0: V1X86State,
) -> (res: (V1X86State, Seq<nat>))
    requires
        chunks.len() >= 1,
        forall|c: int| 0 <= c < chunks.len() ==>
            spec_prog_v1_subset_ok(
                #[trigger] chunks[c],
                ro_input_mask,
                if c == chunks.len() - 1 { has_scalar_export } else { false },
                if c == chunks.len() - 1 { export_scalar_reg } else { 0u8 },
            ),
        spec_uniform_regions_wf(regions, ir0.mem.len() as int, nrows),
        ir0.regs.len() == MAX_REGS,
        x0.ip == 0,
        !x0.halted_ud2,
        x0.rsp_depth == 0,
        x0.rcx == Val64::CtxPtr,
        x0.rdx == nrows,
        x0.stack.len() == V1_STACK_SLOTS,
        x0.mem =~= ir0.mem,
    ensures ({
        let whole = spec_concat_chunks(chunks);
        let ir_fin = spec_run_prog(whole, regions, ir0);
        &&& res.1.len() == chunks.len()
        &&& spec_v1_x86_run_chunks(chunks, regions, has_scalar_export, export_scalar_reg, x0, res.1) == Some(res.0)
        &&& res.0.halted_ud2
        &&& res.0.rsp_depth == 0
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.stack.len() == V1_STACK_SLOTS
        &&& res.0.mem =~= ir_fin.mem
        &&& (has_scalar_export ==> res.0.scalar_out == ir_fin.regs[export_scalar_reg as int])
        &&& (!has_scalar_export ==> res.0.scalar_out == x0.scalar_out)
    }),
    decreases chunks.len(),
{
    let n = chunks.len() - 1;
    let last = chunks[n];
    if n == 0 {
        let (xf, sf) = lemma_emit_v1_exec_refines_ir_v1(
            last, regions, ro_input_mask, has_scalar_export, export_scalar_reg, nrows, ir0, x0,
        );
        let counts = seq![sf];
        assert(chunks.take(0) =~= Seq::<Seq<OpV1>>::empty());
        assert(counts.take(0) =~= Seq::<nat>::empty());
        assert(spec_v1_x86_run_chunks(chunks.take(0), regions, false, 0u8, x0, counts.take(0)) == Some(x0));
        assert(spec_concat_chunks(chunks.take(0)) =~= Seq::<OpV1>::empty());
        assert(spec_concat_chunks(chunks) =~= last);
        let x_in = V1X86State { ip: 0, halted_ud2: false, ..x0 };
        assert(x_in == x0);
        assert(spec_v1_x86_run_chunks(chunks, regions, has_scalar_export, export_scalar_reg, x0, counts) == Some(xf));
        (xf, counts)
    } else {
        let pre = chunks.take(n);
        assert forall|c: int| 0 <= c < pre.len() implies
            spec_prog_v1_subset_ok(#[trigger] pre[c], ro_input_mask, false, 0u8)
        by {
            assert(pre[c] == chunks[c]);
        };
        let (x_mid, pre_counts) = lemma_emit_v1_multi_chunk_refines_ir_v1(
            pre, regions, ro_input_mask, false, 0u8, nrows, ir0, x0,
        );
        let p = spec_concat_chunks(pre);
        lemma_concat_chunks_supported(pre, ro_input_mask, false, 0u8);
        lemma_run_prog_preserves_lens_supported(p, regions, ir0, p.len() as int);
        let ir_mid = spec_run_prog(p, regions, ir0);
        let x_in = V1X86State { ip: 0, halted_ud2: false, ..x_mid };
        let (x_fin, s_last) = lemma_emit_v1_exec_refines_ir_v1(
            last, regions, ro_input_mask, has_scalar_export, export_scalar_reg, nrows, ir_mid, x_in,
        );
        lemma_run_prog_concat_straight(p, last, regions, ir0);
        let counts = pre_counts.push(s_last);
        assert(counts.take(n) =~= pre_counts);
        assert(counts[n] == s_last);
        assert(spec_concat_chunks(chunks) =~= p + last);
        assert(spec_v1_x86_run_chunks(chunks, regions, has_scalar_export, export_scalar_reg, x0, counts) == Some(x_fin));
        (x_fin, counts)
    }
}

/// A separate host call supplies each entry image. Only region memory is
/// threaded through the calls. In particular, the stack contents, flags and
/// volatile work registers need not agree with the preceding exit image.
pub open spec fn spec_v1_chunk_entry(x: V1X86State, nrows: usize) -> bool {
    &&& x.ip == 0
    &&& !x.halted_ud2
    &&& x.rsp_depth == 0
    &&& x.rcx == Val64::CtxPtr
    &&& x.rdx == nrows
    &&& x.stack.len() == V1_STACK_SLOTS
}

pub open spec fn spec_v1_x86_run_at_entries(
    chunks: Seq<Seq<OpV1>>,
    regions: Seq<RegionDesc>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    initial_mem: Seq<i64>,
    entries: Seq<V1X86State>,
    counts: Seq<nat>,
) -> Option<V1X86State>
    decreases chunks.len(),
{
    if chunks.len() == 0 || entries.len() != chunks.len() || counts.len() != chunks.len() {
        None
    } else {
        let n = chunks.len() - 1;
        let bytes = spec_emit_prog_v1(chunks[n], has_scalar_export, export_scalar_reg);
        if n == 0 {
            let x = V1X86State { mem: initial_mem, ..entries[0] };
            spec_v1_x86_run(bytes, regions, x, counts[0])
        } else {
            match spec_v1_x86_run_at_entries(
                chunks.take(n), regions, false, 0u8, initial_mem, entries.take(n), counts.take(n),
            ) {
                None => None,
                Some(prev) => {
                    let x = V1X86State { mem: prev.mem, ..entries[n] };
                    spec_v1_x86_run(bytes, regions, x, counts[n])
                }
            }
        }
    }
}

/// Every independently admitted chunk reads only scalar registers it defines.
/// For any sequence of ABI entry images, the full memory and final export
/// therefore agree with a single IR execution of the concatenated program.
pub proof fn lemma_emit_v1_chunks_any_boundary_state(
    chunks: Seq<Seq<OpV1>>,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    nrows: usize,
    ir0: V1State,
    entries: Seq<V1X86State>,
) -> (res: (V1X86State, Seq<nat>))
    requires
        chunks.len() >= 1,
        entries.len() == chunks.len(),
        forall|i: int| 0 <= i < entries.len() ==> spec_v1_chunk_entry(#[trigger] entries[i], nrows),
        forall|c: int| 0 <= c < chunks.len() ==>
            spec_prog_v1_subset_ok(
                #[trigger] chunks[c], ro_input_mask,
                if c == chunks.len() - 1 { has_scalar_export } else { false },
                if c == chunks.len() - 1 { export_scalar_reg } else { 0u8 },
            ),
        spec_uniform_regions_wf(regions, ir0.mem.len() as int, nrows),
        ir0.regs.len() == MAX_REGS,
    ensures ({
        let ir_fin = spec_run_prog(spec_concat_chunks(chunks), regions, ir0);
        &&& res.1.len() == chunks.len()
        &&& spec_v1_x86_run_at_entries(
            chunks, regions, has_scalar_export, export_scalar_reg, ir0.mem, entries, res.1,
        ) == Some(res.0)
        &&& res.0.halted_ud2
        &&& res.0.rsp_depth == 0
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.stack.len() == V1_STACK_SLOTS
        &&& res.0.mem =~= ir_fin.mem
        &&& (has_scalar_export ==> res.0.scalar_out == ir_fin.regs[export_scalar_reg as int])
        &&& (!has_scalar_export ==> res.0.scalar_out == entries.last().scalar_out)
    }),
    decreases chunks.len(),
{
    let n = chunks.len() - 1;
    let last = chunks[n];
    let pre = chunks.take(n);
    let p = spec_concat_chunks(pre);
    let (ir_in, mem, prior) = if n == 0 {
        assert(p =~= Seq::<OpV1>::empty());
        assert(spec_concat_chunks(chunks) =~= last);
        (ir0, ir0.mem, Seq::<nat>::empty())
    } else {
        assert forall|i: int| 0 <= i < pre.len() implies
            spec_prog_v1_subset_ok(#[trigger] pre[i], ro_input_mask, false, 0u8)
        by { assert(pre[i] == chunks[i]); };
        let images = entries.take(n);
        assert forall|i: int| 0 <= i < images.len() implies
            spec_v1_chunk_entry(#[trigger] images[i], nrows)
        by { assert(images[i] == entries[i]); };
        let (prev, counts) = lemma_emit_v1_chunks_any_boundary_state(
            pre, regions, ro_input_mask, false, 0u8, nrows, ir0, images,
        );
        lemma_concat_chunks_supported(pre, ro_input_mask, false, 0u8);
        lemma_run_prog_preserves_lens_supported(p, regions, ir0, p.len() as int);
        lemma_run_prog_concat_straight(p, last, regions, ir0);
        (spec_run_prog(p, regions, ir0), prev.mem, counts)
    };
    let x = V1X86State { mem, ..entries[n] };
    let (out, steps) = lemma_emit_v1_exec_refines_ir_v1(
        last, regions, ro_input_mask, has_scalar_export, export_scalar_reg, nrows, ir_in, x,
    );
    let counts = prior.push(steps);
    assert(counts.take(n) =~= prior);
    assert(counts[n] == steps);
    (out, counts)
}

/// Two-Chunk Whole-Program Refinement Corollary (direct match for 2-chunk Black-Hole Orbit split).
pub proof fn lemma_emit_v1_two_chunk_refines_ir_v1(
    chunk1: Seq<OpV1>,
    chunk2: Seq<OpV1>,
    regions: Seq<RegionDesc>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    nrows: usize,
    ir0: V1State,
    x0: V1X86State,
) -> (res: (V1X86State, nat, nat))
    requires
        spec_prog_v1_subset_ok(chunk1, ro_input_mask, false, 0u8),
        spec_prog_v1_subset_ok(chunk2, ro_input_mask, has_scalar_export, export_scalar_reg),
        spec_uniform_regions_wf(regions, ir0.mem.len() as int, nrows),
        ir0.regs.len() == MAX_REGS,
        x0.ip == 0,
        !x0.halted_ud2,
        x0.rsp_depth == 0,
        x0.rcx == Val64::CtxPtr,
        x0.rdx == nrows,
        x0.stack.len() == V1_STACK_SLOTS,
        x0.mem =~= ir0.mem,
    ensures ({
        let chunks = seq![chunk1, chunk2];
        let ir_fin = spec_run_prog(chunk1 + chunk2, regions, ir0);
        &&& spec_v1_x86_run_chunks(
            chunks, regions, has_scalar_export, export_scalar_reg, x0, seq![res.1, res.2],
        ) == Some(res.0)
        &&& res.0.halted_ud2
        &&& res.0.rsp_depth == 0
        &&& res.0.rcx == Val64::CtxPtr
        &&& res.0.rdx == nrows
        &&& res.0.mem =~= ir_fin.mem
        &&& (has_scalar_export ==> res.0.scalar_out == ir_fin.regs[export_scalar_reg as int])
        &&& (!has_scalar_export ==> res.0.scalar_out == x0.scalar_out)
    }),
{
    let chunks = seq![chunk1, chunk2];
    assert forall|c: int| 0 <= c < chunks.len() implies
        spec_prog_v1_subset_ok(
            #[trigger] chunks[c],
            ro_input_mask,
            if c == chunks.len() - 1 { has_scalar_export } else { false },
            if c == chunks.len() - 1 { export_scalar_reg } else { 0u8 },
        )
    by {
        if c == 0 {
            assert(chunks[0] == chunk1);
        } else {
            assert(chunks[1] == chunk2);
        }
    };
    let (x2, counts) = lemma_emit_v1_multi_chunk_refines_ir_v1(
        chunks, regions, ro_input_mask, has_scalar_export, export_scalar_reg, nrows, ir0, x0,
    );
    let s1 = counts[0];
    let s2 = counts[1];
    assert(counts =~= seq![s1, s2]);
    assert(chunks.take(1) =~= seq![chunk1]);
    assert(chunks.take(1).take(0) =~= Seq::<Seq<OpV1>>::empty());
    assert(spec_concat_chunks(chunks.take(1).take(0)) =~= Seq::<OpV1>::empty());
    assert(spec_concat_chunks(chunks.take(1)) =~= chunk1);
    assert(spec_concat_chunks(chunks) =~= chunk1 + chunk2);
    (x2, s1, s2)
}

} // verus! (refine_chunks)
} // mod refine_chunks

// ============================================================================
// Section 5a: Single-Instruction Validator Decode & Opaque Step Primitives
// ============================================================================
mod val_decode {
use crate::emit_core::{
    spec_emit_load_ctx_ptr, spec_emit_mov_rax_imm64, spec_le32, V1_FRAME_BYTES,
};
use validator::{
    lemma_decode_rel32_u32_bytes, spec_decode_modrm_tail, spec_decode_one_insn,
    spec_decode_rel32_target, spec_decode_rel32_u32, spec_stream_branches_aligned,
    spec_stream_is_start, spec_stream_uses_avx2, spec_stream_valid, MAX_BLOCK_BYTES,
    MAX_BLOCK_INSNS,
};
use vstd::prelude::*;

verus! {

#[verifier::opaque]
pub open spec fn matches_bytes(code: Seq<u8>, pos: int, pat: Seq<u8>) -> bool {
    code.subrange(pos, pos + pat.len()) =~= pat
}

pub open spec fn matches_at(code: Seq<u8>, pos: int, pat: Seq<u8>) -> bool {
    0 <= pos && pos + pat.len() <= code.len() && matches_bytes(code, pos, pat)
}

#[verifier::opaque]
pub open spec fn spec_insn_at(
    code: Seq<u8>,
    pos: int,
    len: int,
    is_term: bool,
    is_avx2: bool,
    tgt: Option<int>,
) -> bool {
    spec_decode_one_insn(code, pos) == Some((len, is_term, is_avx2, tgt))
}

#[verifier::opaque]
pub open spec fn spec_admit_aligned(code: Seq<u8>, pos: int) -> bool {
    spec_stream_branches_aligned(code, pos)
}

#[verifier::opaque]
pub open spec fn spec_admit_is_start(code: Seq<u8>, pos: int, target: int) -> bool {
    spec_stream_is_start(code, pos, target)
}

pub proof fn lemma_matches_split(code: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>)
    requires matches_at(code, pos, a + b),
    ensures
        matches_at(code, pos, a),
        matches_at(code, pos + a.len(), b),
{
    reveal(matches_bytes);
    let ab = a + b;
    let s = code.subrange(pos, pos + ab.len());
    assert(s == ab);
    assert forall|i: int| 0 <= i < a.len() implies code.subrange(pos, pos + a.len())[i] == a[i] by {
        assert(s[i] == ab[i]);
    };
    assert forall|i: int| 0 <= i < b.len() implies code.subrange(pos + a.len(), pos + a.len() + b.len())[i] == b[i] by {
        assert(s[a.len() + i] == ab[a.len() + i]);
    };
    assert(code.subrange(pos, pos + a.len()) =~= a);
    assert(code.subrange(pos + a.len(), pos + a.len() + b.len()) =~= b);
}

pub proof fn lemma_matches_join(code: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>)
    requires
        matches_at(code, pos, a),
        matches_at(code, pos + a.len(), b),
    ensures
        matches_at(code, pos, a + b),
{
    reveal(matches_bytes);
    let ab = a + b;
    assert forall|i: int| 0 <= i < ab.len() implies code.subrange(pos, pos + ab.len())[i] == ab[i] by {
        if i < a.len() {
            assert(code.subrange(pos, pos + a.len())[i] == a[i]);
        } else {
            assert(code.subrange(pos + a.len(), pos + a.len() + b.len())[i - a.len()] == b[i - a.len()]);
        }
    };
    assert(code.subrange(pos, pos + ab.len()) =~= ab);
}

pub proof fn lemma_matches_self(code: Seq<u8>)
    ensures matches_at(code, 0, code),
{
    reveal(matches_bytes);
    assert(code.subrange(0, code.len() as int) =~= code);
}

pub proof fn lemma_matches_eq(code: Seq<u8>, pos: int, p1: Seq<u8>, p2: Seq<u8>)
    requires
        matches_at(code, pos, p1),
        p1 =~= p2,
    ensures
        matches_at(code, pos, p2),
{
    reveal(matches_bytes);
}

pub proof fn lemma_aligned_cons(code: Seq<u8>, pos: int, len: int, tgt: Option<int>)
    requires
        0 <= pos,
        len > 0,
        pos + len <= code.len(),
        spec_insn_at(code, pos, len, false, false, tgt),
        match tgt { Some(t) => spec_admit_is_start(code, 0, t), None => true },
        spec_admit_aligned(code, pos + len),
    ensures
        spec_admit_aligned(code, pos),
{
    reveal(spec_insn_at);
    reveal(spec_admit_aligned);
    reveal(spec_admit_is_start);
}

pub proof fn lemma_ud2_end_aligned(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        pos + 2 == code.len(),
        matches_at(code, pos, seq![0x0Fu8, 0x0Bu8]),
    ensures
        spec_admit_aligned(code, pos),
{
    lemma_decode_ud2_end(code, pos);
    reveal(spec_insn_at);
    reveal(spec_admit_aligned);
    assert(spec_stream_branches_aligned(code, code.len() as int));
}

/// `count` consecutive non-terminating, non-AVX2, branch-free (`tgt is None`) instructions
/// decode cleanly from `start` to `end`.
#[verifier::opaque]
pub open spec fn spec_bf_steps(code: Seq<u8>, start: int, end: int, count: nat) -> bool
    decreases count,
{
    if count == 0 {
        0 <= start <= code.len() && start == end
    } else {
        0 <= start < code.len() && match spec_decode_one_insn(code, start) {
            Some((len, is_term, is_avx2, tgt)) =>
                len > 0 && !is_term && !is_avx2 && tgt is None
                    && start + len <= code.len()
                    && spec_bf_steps(code, start + len, end, (count - 1) as nat),
            None => false,
        }
    }
}

/// `count` consecutive non-terminating, non-AVX2 instructions (allowing relative branches)
/// decode cleanly from `start` to `end`.
#[verifier::opaque]
pub open spec fn spec_steps(code: Seq<u8>, start: int, end: int, count: nat) -> bool
    decreases count,
{
    if count == 0 {
        0 <= start <= code.len() && start == end
    } else {
        0 <= start < code.len() && match spec_decode_one_insn(code, start) {
            Some((len, is_term, is_avx2, _tgt)) =>
                len > 0 && !is_term && !is_avx2
                    && start + len <= code.len()
                    && spec_steps(code, start + len, end, (count - 1) as nat),
            None => false,
        }
    }
}

pub proof fn lemma_bf_zero(code: Seq<u8>, pos: int)
    requires 0 <= pos <= code.len(),
    ensures spec_bf_steps(code, pos, pos, 0nat),
{
    reveal(spec_bf_steps);
}

pub proof fn lemma_bf_cons(code: Seq<u8>, pos: int, len: int, end: int, n: nat)
    requires
        0 <= pos,
        len > 0,
        pos + len <= code.len(),
        spec_insn_at(code, pos, len, false, false, None::<int>),
        spec_bf_steps(code, pos + len, end, n),
    ensures
        spec_bf_steps(code, pos, end, n + 1nat),
{
    reveal(spec_insn_at);
    reveal(spec_bf_steps);
}

pub proof fn lemma_bf_one(code: Seq<u8>, pos: int, len: int)
    requires
        0 <= pos,
        len > 0,
        pos + len <= code.len(),
        spec_insn_at(code, pos, len, false, false, None::<int>),
    ensures
        spec_bf_steps(code, pos, pos + len, 1nat),
{
    lemma_bf_zero(code, pos + len);
    lemma_bf_cons(code, pos, len, pos + len, 0nat);
}

pub proof fn lemma_steps_zero(code: Seq<u8>, pos: int)
    requires 0 <= pos <= code.len(),
    ensures spec_steps(code, pos, pos, 0nat),
{
    reveal(spec_steps);
}

pub proof fn lemma_steps_cons(code: Seq<u8>, pos: int, len: int, tgt: Option<int>, end: int, n: nat)
    requires
        0 <= pos,
        len > 0,
        pos + len <= code.len(),
        spec_insn_at(code, pos, len, false, false, tgt),
        spec_steps(code, pos + len, end, n),
    ensures
        spec_steps(code, pos, end, n + 1nat),
{
    reveal(spec_insn_at);
    reveal(spec_steps);
}

pub proof fn lemma_bf_concat(code: Seq<u8>, a: int, b: int, c: int, n1: nat, n2: nat)
    requires
        spec_bf_steps(code, a, b, n1),
        spec_bf_steps(code, b, c, n2),
    ensures
        spec_bf_steps(code, a, c, n1 + n2),
    decreases n1,
{
    reveal(spec_bf_steps);
    if n1 > 0 {
        match spec_decode_one_insn(code, a) {
            Some((len, _, _, _)) => lemma_bf_concat(code, a + len, b, c, (n1 - 1) as nat, n2),
            None => {}
        }
    }
}

pub proof fn lemma_bf_to_steps(code: Seq<u8>, a: int, b: int, n: nat)
    requires spec_bf_steps(code, a, b, n),
    ensures spec_steps(code, a, b, n),
    decreases n,
{
    reveal(spec_bf_steps);
    reveal(spec_steps);
    if n > 0 {
        match spec_decode_one_insn(code, a) {
            Some((len, _, _, _)) => lemma_bf_to_steps(code, a + len, b, (n - 1) as nat),
            None => {}
        }
    }
}

pub proof fn lemma_steps_concat(code: Seq<u8>, a: int, b: int, c: int, n1: nat, n2: nat)
    requires
        spec_steps(code, a, b, n1),
        spec_steps(code, b, c, n2),
    ensures
        spec_steps(code, a, c, n1 + n2),
    decreases n1,
{
    reveal(spec_steps);
    if n1 > 0 {
        match spec_decode_one_insn(code, a) {
            Some((len, _, _, _)) => lemma_steps_concat(code, a + len, b, c, (n1 - 1) as nat, n2),
            None => {}
        }
    }
}

pub proof fn lemma_steps_implies_is_start(code: Seq<u8>, pos: int, target: int, n: nat)
    requires
        spec_steps(code, pos, target, n),
        target < code.len(),
    ensures
        spec_admit_is_start(code, pos, target),
    decreases n,
{
    reveal(spec_steps);
    reveal(spec_admit_is_start);
    if n > 0 && pos != target {
        match spec_decode_one_insn(code, pos) {
            Some((len, _, _, _)) => lemma_steps_implies_is_start(code, pos + len, target, (n - 1) as nat),
            None => {}
        }
    }
}

proof fn lemma_steps_extend_valid(code: Seq<u8>, a: int, b: int, n: nat, rem: int)
    requires
        spec_steps(code, a, b, n),
        spec_stream_valid(code, b, rem),
        !spec_stream_uses_avx2(code, b),
        rem > 0,
    ensures
        spec_stream_valid(code, a, rem + n as int),
        !spec_stream_uses_avx2(code, a),
    decreases n,
{
    reveal(spec_steps);
    if n > 0 {
        match spec_decode_one_insn(code, a) {
            Some((len, _, _, _)) => {
                lemma_steps_extend_valid(code, a + len, b, (n - 1) as nat, rem);
                assert(a + len < code.len());
            }
            None => {}
        }
    }
}

proof fn lemma_stream_valid_mono(code: Seq<u8>, pos: int, r1: int, r2: int)
    requires
        spec_stream_valid(code, pos, r1),
        r1 <= r2,
    ensures
        spec_stream_valid(code, pos, r2),
    decreases code.len() - pos,
{
    match spec_decode_one_insn(code, pos) {
        Some((len, _, _, _)) => {
            if pos + len < code.len() {
                lemma_stream_valid_mono(code, pos + len, r1 - 1, r2 - 1);
            }
        }
        None => {}
    }
}

pub proof fn lemma_bf_extend_aligned(code: Seq<u8>, a: int, b: int, n: nat)
    requires
        spec_bf_steps(code, a, b, n),
        spec_admit_aligned(code, b),
    ensures
        spec_admit_aligned(code, a),
    decreases n,
{
    reveal(spec_bf_steps);
    reveal(spec_admit_aligned);
    if n > 0 {
        match spec_decode_one_insn(code, a) {
            Some((len, _, _, _)) => lemma_bf_extend_aligned(code, a + len, b, (n - 1) as nat),
            None => {}
        }
    }
}

/// Bridges the opaque `val_decode` summary predicates to `validator`'s concrete open specs.
pub proof fn lemma_admit_finish(b: Seq<u8>, total_before_ud2: nat)
    requires
        2 <= b.len() <= MAX_BLOCK_BYTES,
        total_before_ud2 + 1nat <= MAX_BLOCK_INSNS as nat,
        spec_steps(b, 0, b.len() - 2, total_before_ud2),
        matches_at(b, b.len() - 2, seq![0x0Fu8, 0x0Bu8]),
        spec_admit_aligned(b, 0),
    ensures
        spec_stream_valid(b, 0, MAX_BLOCK_INSNS as int),
        spec_stream_branches_aligned(b, 0),
        !spec_stream_uses_avx2(b, 0),
        b[b.len() - 2] == 0x0Fu8 && b[b.len() - 1] == 0x0Bu8,
{
    let pos_ud2: int = b.len() - 2;
    lemma_decode_ud2_end(b, pos_ud2);
    reveal(matches_bytes);
    reveal(spec_insn_at);
    reveal(spec_admit_aligned);
    assert(b[pos_ud2] == 0x0Fu8 && b[pos_ud2 + 1] == 0x0Bu8);
    assert(!spec_stream_uses_avx2(b, b.len() as int));
    assert(spec_stream_valid(b, pos_ud2, 1int));
    assert(!spec_stream_uses_avx2(b, pos_ud2));
    lemma_steps_extend_valid(b, 0, pos_ud2, total_before_ud2, 1int);
    lemma_stream_valid_mono(b, 0, 1int + total_before_ud2 as int, MAX_BLOCK_INSNS as int);
}

// ---------------------------------------------------------------------------
// Single-Instruction Validator Decode Lemmas (all 16 emitted forms)
// ---------------------------------------------------------------------------

proof fn lemma_decode_le32_roundtrip(code: Seq<u8>, disp_pos: int, v: u32)
    requires
        0 <= disp_pos,
        disp_pos + 4 <= code.len(),
        matches_at(code, disp_pos, spec_le32(v)),
    ensures
        spec_decode_rel32_u32(code, disp_pos) == v,
{
    reveal(matches_bytes);
    lemma_decode_rel32_u32_bytes(code, disp_pos);
    let pat = spec_le32(v);
    assert(code[disp_pos] == pat[0]);
    assert(code[disp_pos + 1] == pat[1]);
    assert(code[disp_pos + 2] == pat[2]);
    assert(code[disp_pos + 3] == pat[3]);
    assert(
        ((((v & 0xFFu32) as u8) as u32)
        | ((((v >> 8u32) & 0xFFu32) as u8 as u32) << 8u32)
        | ((((v >> 16u32) & 0xFFu32) as u8 as u32) << 16u32)
        | ((((v >> 24u32) & 0xFFu32) as u8 as u32) << 24u32)) == v
    ) by (bit_vector);
}

pub proof fn lemma_decode_sub_or_add_rsp(code: Seq<u8>, pos: int, modrm: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        modrm == 0xECu8 || modrm == 0xC4u8,
        matches_at(code, pos, seq![0x48u8, 0x81u8, modrm] + spec_le32(V1_FRAME_BYTES)),
    ensures
        spec_insn_at(code, pos, 7int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x48u8, 0x81u8, modrm] + spec_le32(V1_FRAME_BYTES);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0xECu8 >> 6u8) & 3u8) == 3u8 && ((0xC4u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(1int));
}

pub proof fn lemma_decode_ud2_end(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        pos + 2 == code.len(),
        matches_at(code, pos, seq![0x0Fu8, 0x0Bu8]),
    ensures
        spec_insn_at(code, pos, 2int, true, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x0Fu8, 0x0Bu8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
}

pub proof fn lemma_decode_mov_imm64(code: Seq<u8>, pos: int, rex: u8, op: u8, imm_bytes: Seq<u8>)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        0x48u8 <= rex <= 0x4Fu8,
        0xB8u8 <= op <= 0xBFu8,
        imm_bytes.len() == 8,
        matches_at(code, pos, seq![rex, op] + imm_bytes),
    ensures
        spec_insn_at(code, pos, 10int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![rex, op] + imm_bytes;
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
}

pub proof fn lemma_decode_mov_rax_imm64(code: Seq<u8>, pos: int, val: i64)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_mov_rax_imm64(val)),
    ensures
        spec_insn_at(code, pos, 10int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = spec_emit_mov_rax_imm64(val);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
}

pub proof fn lemma_decode_stack_reg8(code: Seq<u8>, pos: int, op: u8, r: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        op == 0x89u8 || op == 0x8Bu8,
        matches_at(code, pos, seq![0x48u8, op, 0x84u8, 0x24u8] + spec_le32(((r as int) * 8) as u32)),
    ensures
        spec_insn_at(code, pos, 8int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x48u8, op, 0x84u8, 0x24u8] + spec_le32(((r as int) * 8) as u32);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(6int));
}

pub proof fn lemma_decode_load_ctx_ptr(code: Seq<u8>, pos: int, modrm: u8, disp32: u32)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        modrm == 0x89u8 || modrm == 0x91u8 || modrm == 0x99u8,
        matches_at(code, pos, spec_emit_load_ctx_ptr(modrm, disp32)),
    ensures
        spec_insn_at(code, pos, 7int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = spec_emit_load_ctx_ptr(modrm, disp32);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(
        (((0x89u8 >> 6u8) & 3u8) == 2u8 && (0x89u8 & 7u8) == 1u8)
        && (((0x91u8 >> 6u8) & 3u8) == 2u8 && (0x91u8 & 7u8) == 1u8)
        && (((0x99u8 >> 6u8) & 3u8) == 2u8 && (0x99u8 & 7u8) == 1u8)
    ) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(5int));
}

pub proof fn lemma_decode_store_scalar_out(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![0x49u8, 0x89u8, 0x02u8]),
    ensures
        spec_insn_at(code, pos, 3int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x49u8, 0x89u8, 0x02u8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0x02u8 >> 6u8) & 3u8) == 0u8 && (0x02u8 & 7u8) == 2u8) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(1int));
}

pub proof fn lemma_decode_rex_reg3(code: Seq<u8>, pos: int, rex: u8, op: u8, modrm: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        0x40u8 <= rex <= 0x4Fu8,
        op == 0x01u8 || op == 0x29u8 || op == 0x31u8 || op == 0x39u8 || op == 0x89u8,
        modrm == 0xC0u8 || modrm == 0xC1u8 || modrm == 0xC3u8 || modrm == 0xC8u8
            || modrm == 0xD0u8 || modrm == 0xD8u8 || modrm == 0xDBu8,
        matches_at(code, pos, seq![rex, op, modrm]),
    ensures
        spec_insn_at(code, pos, 3int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![rex, op, modrm];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(
        ((0xC0u8 >> 6u8) & 3u8) == 3u8
        && ((0xC1u8 >> 6u8) & 3u8) == 3u8
        && ((0xC3u8 >> 6u8) & 3u8) == 3u8
        && ((0xC8u8 >> 6u8) & 3u8) == 3u8
        && ((0xD0u8 >> 6u8) & 3u8) == 3u8
        && ((0xD8u8 >> 6u8) & 3u8) == 3u8
        && ((0xDBu8 >> 6u8) & 3u8) == 3u8
    ) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(1int));
}

pub proof fn lemma_decode_rex_sib4(code: Seq<u8>, pos: int, rex: u8, op: u8, modrm: u8, sib: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        0x40u8 <= rex <= 0x4Fu8,
        op == 0x03u8 || op == 0x0Bu8 || op == 0x23u8 || op == 0x2Bu8
            || op == 0x33u8 || op == 0x3Bu8 || op == 0x89u8 || op == 0x8Bu8,
        modrm == 0x04u8 || modrm == 0x14u8 || modrm == 0x1Cu8,
        sib == 0xC1u8 || sib == 0xC2u8 || sib == 0xC3u8,
        matches_at(code, pos, seq![rex, op, modrm, sib]),
    ensures
        spec_insn_at(code, pos, 4int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![rex, op, modrm, sib];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    assert(
        (((0x04u8 >> 6u8) & 3u8) == 0u8 && (0x04u8 & 7u8) == 4u8)
        && (((0x14u8 >> 6u8) & 3u8) == 0u8 && (0x14u8 & 7u8) == 4u8)
        && (((0x1Cu8 >> 6u8) & 3u8) == 0u8 && (0x1Cu8 & 7u8) == 4u8)
        && ((0xC1u8 & 7u8) == 1u8 && (0xC2u8 & 7u8) == 2u8 && (0xC3u8 & 7u8) == 3u8)
    ) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(2int));
}

pub proof fn lemma_decode_imul_sib5(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![0x4Bu8, 0x0Fu8, 0xAFu8, 0x04u8, 0xC3u8]),
    ensures
        spec_insn_at(code, pos, 5int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x4Bu8, 0x0Fu8, 0xAFu8, 0x04u8, 0xC3u8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]
        && code[pos + 3] == pat[3] && code[pos + 4] == pat[4]);
    assert(((0x04u8 >> 6u8) & 3u8) == 0u8 && (0x04u8 & 7u8) == 4u8 && (0xC3u8 & 7u8) == 3u8)
        by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 3) == Some(2int));
}

pub proof fn lemma_decode_setcc_al(code: Seq<u8>, pos: int, op2: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        op2 == 0x92u8 || op2 == 0x94u8 || op2 == 0x9Cu8,
        matches_at(code, pos, seq![0x40u8, 0x0Fu8, op2, 0xC0u8]),
    ensures
        spec_insn_at(code, pos, 4int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x40u8, 0x0Fu8, op2, 0xC0u8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    assert((0xC0u8 & 0xF8u8) == 0xC0u8) by (bit_vector);
}

pub proof fn lemma_decode_cmp_r11_0(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]),
    ensures
        spec_insn_at(code, pos, 4int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0xFBu8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(1int));
}

pub proof fn lemma_decode_cmovne(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]),
    ensures
        spec_insn_at(code, pos, 4int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    assert(((0xC2u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 3) == Some(1int));
}

pub proof fn lemma_decode_inc_r8(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![0x49u8, 0xFFu8, 0xC0u8]),
    ensures
        spec_insn_at(code, pos, 3int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x49u8, 0xFFu8, 0xC0u8];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0xC0u8 >> 3u8) & 7u8) == 0u8 && ((0xC0u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(1int));
}

pub proof fn lemma_decode_jae_fwd(code: Seq<u8>, pos: int, skip_fwd: u32)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        skip_fwd < 0x8000_0000u32,
        pos + 6 + (skip_fwd as int) < code.len(),
        matches_at(code, pos, seq![0x0Fu8, 0x83u8] + spec_le32(skip_fwd)),
    ensures
        spec_insn_at(code, pos, 6int, false, false, Some(pos + 6 + (skip_fwd as int))),
{
    lemma_matches_split(code, pos, seq![0x0Fu8, 0x83u8], spec_le32(skip_fwd));
    lemma_decode_le32_roundtrip(code, pos + 2, skip_fwd);
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x0Fu8, 0x83u8] + spec_le32(skip_fwd);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
    assert(spec_decode_rel32_target(code, pos + 2, pos + 6) == Some(pos + 6 + (skip_fwd as int)));
}

pub proof fn lemma_decode_jmp_back(code: Seq<u8>, pos: int, back_dist: u32)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        1u32 <= back_dist <= 0x1000u32,
        (back_dist as int) <= pos + 5,
        pos + 5 <= code.len(),
        matches_at(code, pos, seq![0xE9u8] + spec_le32(0u32.wrapping_sub(back_dist))),
    ensures
        spec_insn_at(code, pos, 5int, false, false, Some(pos + 5 - (back_dist as int))),
{
    let rel: u32 = 0u32.wrapping_sub(back_dist);
    lemma_matches_split(code, pos, seq![0xE9u8], spec_le32(rel));
    lemma_decode_le32_roundtrip(code, pos + 1, rel);
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0xE9u8] + spec_le32(rel);
    assert(code[pos] == pat[0]);
    assert(rel >= 0x8000_0000u32 && (0x1_0000_0000u64 - (rel as u64)) == back_dist as u64)
        by (bit_vector)
        requires 1u32 <= back_dist <= 0x1000u32, rel == 0u32.wrapping_sub(back_dist);
    assert(0x1_0000_0000int - (rel as int) == back_dist as int);
    assert(spec_decode_rel32_target(code, pos + 1, pos + 5) == Some(pos + 5 - (back_dist as int)));
}

pub proof fn lemma_decode_shift_imm4(code: Seq<u8>, pos: int, modrm: u8, imm: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        modrm == 0xE0u8 || modrm == 0xE1u8 || modrm == 0xE9u8 || modrm == 0xF8u8,
        imm < 64u8,
        matches_at(code, pos, seq![0x48u8, 0xC1u8, modrm, imm]),
    ensures
        spec_insn_at(code, pos, 4int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = seq![0x48u8, 0xC1u8, modrm, imm];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    assert(
        ((0xE0u8 & 0xC0u8) == 0xC0u8 && ((0xE0u8 >> 3u8) & 7u8) == 4u8)
        && ((0xE1u8 & 0xC0u8) == 0xC0u8 && ((0xE1u8 >> 3u8) & 7u8) == 4u8)
        && ((0xE9u8 & 0xC0u8) == 0xC0u8 && ((0xE9u8 >> 3u8) & 7u8) == 5u8)
        && ((0xF8u8 & 0xC0u8) == 0xC0u8 && ((0xF8u8 >> 3u8) & 7u8) == 7u8)
    ) by (bit_vector);
}

pub proof fn lemma_decode_stack_disp32_8(code: Seq<u8>, pos: int, op: u8, modrm: u8, disp32: u32)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        op == 0x89u8 || op == 0x8Bu8 || op == 0x03u8,
        modrm == 0x84u8 || modrm == 0x8Cu8,
        matches_at(code, pos, crate::emit_core::spec_emit_stack_disp32(op, modrm, disp32)),
    ensures
        spec_insn_at(code, pos, 8int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = crate::emit_core::spec_emit_stack_disp32(op, modrm, disp32);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(
        (((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8)
        && (((0x8Cu8 >> 6u8) & 3u8) == 2u8 && (0x8Cu8 & 7u8) == 4u8)
    ) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 2) == Some(6int));
}

pub proof fn lemma_decode_imul_stack9(code: Seq<u8>, pos: int, modrm: u8, disp32: u32)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        modrm == 0x84u8 || modrm == 0x8Cu8,
        matches_at(code, pos, crate::emit_core::spec_emit_imul_stack(modrm, disp32)),
    ensures
        spec_insn_at(code, pos, 9int, false, false, None::<int>),
{
    reveal(matches_bytes);
    reveal(spec_insn_at);
    let pat = crate::emit_core::spec_emit_imul_stack(modrm, disp32);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    assert(
        (((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8)
        && (((0x8Cu8 >> 6u8) & 3u8) == 2u8 && (0x8Cu8 & 7u8) == 4u8)
    ) by (bit_vector);
    assert(spec_decode_modrm_tail(code, pos + 3) == Some(6int));
}

} // verus! (val_decode)
} // mod val_decode

// ============================================================================
// Section 5b: Compositional Universal Validator Admission Proof
// (Zero direct x86 decoder axioms — purely composes opaque `val_decode` facts)
// ============================================================================
mod val_admit {
use crate::emit_core::{
    lemma_emit_prog_len_bound, lemma_q16_body_len, spec_binop_v1_supported,
    spec_emit_binop_mem_r11,
    spec_emit_epilogue, spec_emit_imul_stack, spec_emit_load_ctx_ptr, spec_emit_load_reg,
    spec_emit_mov_rax_imm64, spec_emit_op, spec_emit_ops_prefix, spec_emit_prog_v1,
    spec_emit_prologue, spec_emit_q16_mul_wide_body, spec_emit_row_loop, spec_emit_scalar_export,
    spec_emit_stack_disp32, spec_emit_store_reg, spec_emit_unop_alu, spec_le32, spec_op_insn_count,
    spec_op_v1_supported, spec_ops_prefix_insn_count, spec_prog_insn_count,
    spec_prog_v1_subset_ok, spec_q16_part1, spec_q16_part2, spec_q16_part3, spec_q16_part4,
    spec_unop_v1_supported, ATTEMPT_CTX_SCALAR_OUT_OFF, MAX_V1_EMIT_OPS, MAX_V1_PROG_BOUND_BYTES,
    SCRATCH_A0_OFF, SCRATCH_A1_OFF, SCRATCH_ACC_OFF, SCRATCH_B0_OFF, SCRATCH_B1_OFF,
    SCRATCH_RCX_OFF, V1_FRAME_BYTES,
};
use crate::val_decode::{
    lemma_admit_finish, lemma_aligned_cons, lemma_bf_concat, lemma_bf_cons,
    lemma_bf_extend_aligned, lemma_bf_one, lemma_bf_to_steps, lemma_bf_zero,
    lemma_decode_cmp_r11_0, lemma_decode_cmovne, lemma_decode_imul_sib5, lemma_decode_imul_stack9,
    lemma_decode_inc_r8, lemma_decode_jae_fwd, lemma_decode_jmp_back, lemma_decode_load_ctx_ptr,
    lemma_decode_mov_imm64, lemma_decode_mov_rax_imm64, lemma_decode_rex_reg3,
    lemma_decode_rex_sib4, lemma_decode_setcc_al, lemma_decode_shift_imm4,
    lemma_decode_stack_disp32_8, lemma_decode_stack_reg8, lemma_decode_store_scalar_out,
    lemma_decode_sub_or_add_rsp, lemma_matches_eq, lemma_matches_join, lemma_matches_self,
    lemma_matches_split, lemma_steps_concat, lemma_steps_cons, lemma_steps_implies_is_start,
    lemma_steps_zero, lemma_ud2_end_aligned, matches_at, spec_admit_aligned, spec_admit_is_start,
    spec_bf_steps, spec_steps,
};
use block_ir_v1::{BinOpV1, OpV1, RedOp, UnOpV1};
use validator::{
    spec_stream_branches_aligned, spec_stream_uses_avx2, spec_stream_valid, MAX_BLOCK_BYTES,
    MAX_BLOCK_INSNS,
};
use vstd::prelude::*;

verus! {

/// Tight upper bound on emitted instructions per supported `OpV1` (tight on `MapBin(Q16MulWide) = 38`).
pub const MAX_V1_OP_INSNS: usize = 38;

/// Exact instruction cap enforced by `spec_prog_v1_subset_ok` (`<= MAX_BLOCK_INSNS = 512`).
pub const MAX_V1_PROG_BOUND_INSNS: usize = MAX_BLOCK_INSNS;

// ---------------------------------------------------------------------------
// Composite Fragment & Row-Loop Admission Lemmas
// ---------------------------------------------------------------------------

proof fn lemma_split_row_loop(code: Seq<u8>, hdr: int, body: Seq<u8>)
    requires
        matches_at(code, hdr, spec_emit_row_loop(body)),
    ensures ({
        let skip_fwd: u32 = (body.len() + 8) as u32;
        let back_dist: u32 = (body.len() + 17) as u32;
        let back_rel: u32 = 0u32.wrapping_sub(back_dist);
        &&& matches_at(code, hdr, seq![0x49u8, 0x39u8, 0xD0u8])
        &&& matches_at(code, hdr + 3, seq![0x0Fu8, 0x83u8] + spec_le32(skip_fwd))
        &&& matches_at(code, hdr + 9, body)
        &&& matches_at(code, hdr + 9 + body.len(), seq![0x49u8, 0xFFu8, 0xC0u8])
        &&& matches_at(code, hdr + 9 + body.len() + 3, seq![0xE9u8] + spec_le32(back_rel))
    }),
{
    let skip_fwd: u32 = (body.len() + 8) as u32;
    let back_dist: u32 = (body.len() + 17) as u32;
    let back_rel: u32 = 0u32.wrapping_sub(back_dist);
    let h5 = seq![0x49u8, 0x39u8, 0xD0u8, 0x0Fu8, 0x83u8];
    let l4 = seq![0x49u8, 0xFFu8, 0xC0u8, 0xE9u8];
    let p1 = h5 + spec_le32(skip_fwd);
    let p2 = p1 + body;
    let p3 = p2 + l4;
    lemma_matches_split(code, hdr, p3, spec_le32(back_rel));
    lemma_matches_split(code, hdr, p2, l4);
    lemma_matches_split(code, hdr, p1, body);
    lemma_matches_split(code, hdr, h5, spec_le32(skip_fwd));

    assert(h5 =~= seq![0x49u8, 0x39u8, 0xD0u8] + seq![0x0Fu8, 0x83u8]);
    lemma_matches_eq(code, hdr, h5, seq![0x49u8, 0x39u8, 0xD0u8] + seq![0x0Fu8, 0x83u8]);
    lemma_matches_split(code, hdr, seq![0x49u8, 0x39u8, 0xD0u8], seq![0x0Fu8, 0x83u8]);
    lemma_matches_join(code, hdr + 3, seq![0x0Fu8, 0x83u8], spec_le32(skip_fwd));

    assert(l4 =~= seq![0x49u8, 0xFFu8, 0xC0u8] + seq![0xE9u8]);
    lemma_matches_eq(code, hdr + 9 + body.len(), l4, seq![0x49u8, 0xFFu8, 0xC0u8] + seq![0xE9u8]);
    lemma_matches_split(code, hdr + 9 + body.len(), seq![0x49u8, 0xFFu8, 0xC0u8], seq![0xE9u8]);
    lemma_matches_join(code, hdr + 9 + body.len() + 3, seq![0xE9u8], spec_le32(back_rel));
}

proof fn lemma_row_loop_steps(code: Seq<u8>, hdr: int, body: Seq<u8>, n_body: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        body.len() <= 512,
        matches_at(code, hdr, spec_emit_row_loop(body)),
        hdr + spec_emit_row_loop(body).len() < code.len(),
        spec_bf_steps(code, hdr + 9, hdr + 9 + body.len(), n_body),
    ensures
        spec_steps(code, hdr, hdr + spec_emit_row_loop(body).len(), n_body + 4nat),
{
    let skip_fwd: u32 = (body.len() + 8) as u32;
    let back_dist: u32 = (body.len() + 17) as u32;
    let loop_end = hdr + 9 + body.len() + 8;
    lemma_split_row_loop(code, hdr, body);

    lemma_decode_rex_reg3(code, hdr, 0x49u8, 0x39u8, 0xD0u8);
    lemma_decode_jae_fwd(code, hdr + 3, skip_fwd);
    lemma_bf_to_steps(code, hdr + 9, hdr + 9 + body.len(), n_body);
    lemma_decode_inc_r8(code, hdr + 9 + body.len());
    lemma_decode_jmp_back(code, hdr + 9 + body.len() + 3, back_dist);

    lemma_steps_zero(code, loop_end);
    lemma_steps_cons(code, hdr + 9 + body.len() + 3, 5, Some(hdr), loop_end, 0nat);
    lemma_steps_cons(code, hdr + 9 + body.len(), 3, None::<int>, loop_end, 1nat);
    lemma_steps_concat(code, hdr + 9, hdr + 9 + body.len(), loop_end, n_body, 2nat);
    lemma_steps_cons(code, hdr + 3, 6, Some(loop_end), loop_end, n_body + 2nat);
    lemma_steps_cons(code, hdr, 3, None::<int>, loop_end, n_body + 3nat);
}

proof fn lemma_row_loop_extend_aligned(code: Seq<u8>, hdr: int, body: Seq<u8>, n_body: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        body.len() <= 512,
        matches_at(code, hdr, spec_emit_row_loop(body)),
        hdr + spec_emit_row_loop(body).len() < code.len(),
        spec_bf_steps(code, hdr + 9, hdr + 9 + body.len(), n_body),
        spec_admit_is_start(code, 0, hdr),
        spec_admit_is_start(code, 0, hdr + spec_emit_row_loop(body).len()),
        spec_admit_aligned(code, hdr + spec_emit_row_loop(body).len()),
    ensures
        spec_admit_aligned(code, hdr),
{
    let skip_fwd: u32 = (body.len() + 8) as u32;
    let back_dist: u32 = (body.len() + 17) as u32;
    let loop_end = hdr + 9 + body.len() + 8;
    lemma_split_row_loop(code, hdr, body);

    lemma_decode_jmp_back(code, hdr + 9 + body.len() + 3, back_dist);
    lemma_aligned_cons(code, hdr + 9 + body.len() + 3, 5, Some(hdr));
    lemma_decode_inc_r8(code, hdr + 9 + body.len());
    lemma_aligned_cons(code, hdr + 9 + body.len(), 3, None::<int>);
    lemma_bf_extend_aligned(code, hdr + 9, hdr + 9 + body.len(), n_body);
    lemma_decode_jae_fwd(code, hdr + 3, skip_fwd);
    lemma_aligned_cons(code, hdr + 3, 6, Some(loop_end));
    lemma_decode_rex_reg3(code, hdr, 0x49u8, 0x39u8, 0xD0u8);
    lemma_aligned_cons(code, hdr, 3, None::<int>);
}

proof fn lemma_unop_alu_bf(code: Seq<u8>, pos: int, uop: UnOpV1) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_unop_v1_supported(uop),
        matches_at(code, pos, spec_emit_unop_alu(uop)),
    ensures
        spec_bf_steps(code, pos, pos + spec_emit_unop_alu(uop).len(), n),
        n == match uop {
            UnOpV1::Copy => 0nat,
            UnOpV1::Neg => 3nat,
            UnOpV1::BitNot => 2nat,
            UnOpV1::LogNot => 4nat,
            _ => 0nat,
        },
{
    reveal(spec_emit_unop_alu);
    match uop {
        UnOpV1::Copy => {
            lemma_bf_zero(code, pos);
            0nat
        }
        UnOpV1::Neg => {
            let p1 = seq![0x4Du8, 0x31u8, 0xDBu8];
            let p2 = seq![0x49u8, 0x29u8, 0xC3u8];
            let p3 = seq![0x4Cu8, 0x89u8, 0xD8u8];
            assert(spec_emit_unop_alu(uop) =~= p1 + p2 + p3);
            lemma_matches_eq(code, pos, spec_emit_unop_alu(uop), (p1 + p2) + p3);
            lemma_matches_split(code, pos, p1 + p2, p3);
            lemma_matches_split(code, pos, p1, p2);
            lemma_decode_rex_reg3(code, pos, 0x4Du8, 0x31u8, 0xDBu8);
            lemma_decode_rex_reg3(code, pos + 3, 0x49u8, 0x29u8, 0xC3u8);
            lemma_decode_rex_reg3(code, pos + 6, 0x4Cu8, 0x89u8, 0xD8u8);
            lemma_bf_zero(code, pos + 9);
            lemma_bf_cons(code, pos + 6, 3, pos + 9, 0nat);
            lemma_bf_cons(code, pos + 3, 3, pos + 9, 1nat);
            lemma_bf_cons(code, pos, 3, pos + 9, 2nat);
            3nat
        }
        UnOpV1::BitNot => {
            let m = seq![0x49u8, 0xBBu8] + crate::emit_core::spec_le64(0xFFFF_FFFF_FFFF_FFFFu64);
            let x = seq![0x4Cu8, 0x31u8, 0xD8u8];
            lemma_matches_split(code, pos, m, x);
            lemma_decode_mov_imm64(code, pos, 0x49u8, 0xBBu8, crate::emit_core::spec_le64(0xFFFF_FFFF_FFFF_FFFFu64));
            lemma_decode_rex_reg3(code, pos + 10, 0x4Cu8, 0x31u8, 0xD8u8);
            lemma_bf_zero(code, pos + 13);
            lemma_bf_cons(code, pos + 10, 3, pos + 13, 0nat);
            lemma_bf_cons(code, pos, 10, pos + 13, 1nat);
            2nat
        }
        UnOpV1::LogNot => {
            let p12 = seq![0x4Du8, 0x31u8, 0xDBu8, 0x4Cu8, 0x39u8, 0xD8u8];
            let m0 = spec_emit_mov_rax_imm64(0i64);
            let sc = seq![0x40u8, 0x0Fu8, 0x94u8, 0xC0u8];
            lemma_matches_split(code, pos, p12 + m0, sc);
            lemma_matches_split(code, pos, p12, m0);
            assert(p12 =~= seq![0x4Du8, 0x31u8, 0xDBu8] + seq![0x4Cu8, 0x39u8, 0xD8u8]);
            lemma_matches_eq(code, pos, p12, seq![0x4Du8, 0x31u8, 0xDBu8] + seq![0x4Cu8, 0x39u8, 0xD8u8]);
            lemma_matches_split(code, pos, seq![0x4Du8, 0x31u8, 0xDBu8], seq![0x4Cu8, 0x39u8, 0xD8u8]);
            lemma_decode_rex_reg3(code, pos, 0x4Du8, 0x31u8, 0xDBu8);
            lemma_decode_rex_reg3(code, pos + 3, 0x4Cu8, 0x39u8, 0xD8u8);
            lemma_decode_mov_rax_imm64(code, pos + 6, 0i64);
            lemma_decode_setcc_al(code, pos + 16, 0x94u8);
            lemma_bf_zero(code, pos + 20);
            lemma_bf_cons(code, pos + 16, 4, pos + 20, 0nat);
            lemma_bf_cons(code, pos + 6, 10, pos + 20, 1nat);
            lemma_bf_cons(code, pos + 3, 3, pos + 20, 2nat);
            lemma_bf_cons(code, pos, 3, pos + 20, 3nat);
            4nat
        }
        _ => 0nat,
    }
}

proof fn lemma_binop_mem_bf(code: Seq<u8>, pos: int, bop: BinOpV1) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_binop_v1_supported(bop),
        !matches!(bop, BinOpV1::Q16MulWide),
        matches_at(code, pos, spec_emit_binop_mem_r11(bop)),
    ensures
        spec_bf_steps(code, pos, pos + spec_emit_binop_mem_r11(bop).len(), n),
        n == match bop {
            BinOpV1::Add | BinOpV1::Sub | BinOpV1::Mul | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => 1nat,
            BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => 3nat,
            _ => 0nat,
        },
{
    reveal(spec_emit_binop_mem_r11);
    match bop {
        BinOpV1::Add => { lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x03u8, 0x04u8, 0xC3u8); lemma_bf_one(code, pos, 4); 1nat }
        BinOpV1::Sub => { lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x2Bu8, 0x04u8, 0xC3u8); lemma_bf_one(code, pos, 4); 1nat }
        BinOpV1::Mul => { lemma_decode_imul_sib5(code, pos); lemma_bf_one(code, pos, 5); 1nat }
        BinOpV1::And => { lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x23u8, 0x04u8, 0xC3u8); lemma_bf_one(code, pos, 4); 1nat }
        BinOpV1::Or  => { lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x0Bu8, 0x04u8, 0xC3u8); lemma_bf_one(code, pos, 4); 1nat }
        BinOpV1::Xor => { lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x33u8, 0x04u8, 0xC3u8); lemma_bf_one(code, pos, 4); 1nat }
        BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => {
            let setcc_op2: u8 = match bop {
                BinOpV1::Eq => 0x94u8,
                BinOpV1::LtS => 0x9Cu8,
                _ => 0x92u8,
            };
            let cmp = seq![0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8];
            let m0 = spec_emit_mov_rax_imm64(0i64);
            let sc = seq![0x40u8, 0x0Fu8, setcc_op2, 0xC0u8];
            lemma_matches_split(code, pos, cmp + m0, sc);
            lemma_matches_split(code, pos, cmp, m0);
            lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x3Bu8, 0x04u8, 0xC3u8);
            lemma_decode_mov_rax_imm64(code, pos + 4, 0i64);
            lemma_decode_setcc_al(code, pos + 14, setcc_op2);
            lemma_bf_zero(code, pos + 18);
            lemma_bf_cons(code, pos + 14, 4, pos + 18, 0nat);
            lemma_bf_cons(code, pos + 4, 10, pos + 18, 1nat);
            lemma_bf_cons(code, pos, 4, pos + 18, 2nat);
            3nat
        }
        _ => 0nat,
    }
}

proof fn lemma_map_select_body_bf(code: Seq<u8>, pos: int, cond: u8, t: u8, f: u8)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos,
            spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
                + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
                + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
                + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
                + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]),
    ensures
        spec_bf_steps(code, pos, pos + 45, 9nat),
{
    let s1 = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32);
    let s2 = seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8];
    let s3 = spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32);
    let s4 = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let s5 = spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32);
    let s6 = seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8];
    let s7 = seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8];
    let s8 = seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8];
    let s9 = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];

    let p2 = s1 + s2;
    let p3 = p2 + s3;
    let p4 = p3 + s4;
    let p5 = p4 + s5;
    let p6 = p5 + s6;
    let p7 = p6 + s7;
    let p8 = p7 + s8;
    lemma_matches_split(code, pos, p8, s9);
    lemma_matches_split(code, pos, p7, s8);
    lemma_matches_split(code, pos, p6, s7);
    lemma_matches_split(code, pos, p5, s6);
    lemma_matches_split(code, pos, p4, s5);
    lemma_matches_split(code, pos, p3, s4);
    lemma_matches_split(code, pos, p2, s3);
    lemma_matches_split(code, pos, s1, s2);

    lemma_decode_load_ctx_ptr(code, pos, 0x91u8, ((cond as int) * 8) as u32);
    lemma_decode_rex_sib4(code, pos + 7, 0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8);
    lemma_decode_load_ctx_ptr(code, pos + 11, 0x91u8, ((f as int) * 8) as u32);
    lemma_decode_rex_sib4(code, pos + 18, 0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8);
    lemma_decode_load_ctx_ptr(code, pos + 22, 0x91u8, ((t as int) * 8) as u32);
    lemma_decode_rex_sib4(code, pos + 29, 0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8);
    lemma_decode_cmp_r11_0(code, pos + 33);
    lemma_decode_cmovne(code, pos + 37);
    lemma_decode_rex_sib4(code, pos + 41, 0x4Bu8, 0x89u8, 0x04u8, 0xC1u8);

    lemma_bf_zero(code, pos + 45);
    lemma_bf_cons(code, pos + 41, 4, pos + 45, 0nat);
    lemma_bf_cons(code, pos + 37, 4, pos + 45, 1nat);
    lemma_bf_cons(code, pos + 33, 4, pos + 45, 2nat);
    lemma_bf_cons(code, pos + 29, 4, pos + 45, 3nat);
    lemma_bf_cons(code, pos + 22, 7, pos + 45, 4nat);
    lemma_bf_cons(code, pos + 18, 4, pos + 45, 5nat);
    lemma_bf_cons(code, pos + 11, 7, pos + 45, 6nat);
    lemma_bf_cons(code, pos + 7, 4, pos + 45, 7nat);
    lemma_bf_cons(code, pos, 7, pos + 45, 8nat);
}

// ---------------------------------------------------------------------------
// Per-Op Steps & Branch Alignment Lemmas (All 6 Supported OpV1 Variants)
// ---------------------------------------------------------------------------

proof fn lemma_op_setconst_admit(
    code: Seq<u8>, pos: int, dst: u8, val: i64, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_op(OpV1::SetConst { dst, val })),
        pos + spec_emit_op(OpV1::SetConst { dst, val }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(OpV1::SetConst { dst, val }).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::SetConst { dst, val }).len(), n),
        n == 2nat,
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    reveal(spec_emit_op);
    let op_end = pos + 18;
    lemma_matches_split(code, pos, spec_emit_mov_rax_imm64(val), spec_emit_store_reg(dst));
    lemma_decode_mov_rax_imm64(code, pos, val);
    lemma_decode_stack_reg8(code, pos + 10, 0x89u8, dst);
    lemma_bf_zero(code, op_end);
    lemma_bf_cons(code, pos + 10, 8, op_end, 0nat);
    lemma_bf_cons(code, pos, 10, op_end, 1nat);
    lemma_bf_to_steps(code, pos, op_end, 2nat);
    if prove_aligned { lemma_bf_extend_aligned(code, pos, op_end, 2nat); }
    2nat
}

proof fn lemma_op_fill_admit(
    code: Seq<u8>, pos: int, dst: u8, val_reg: u8, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_op(OpV1::Fill { dst, val_reg })),
        pos + spec_emit_op(OpV1::Fill { dst, val_reg }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(OpV1::Fill { dst, val_reg }).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::Fill { dst, val_reg }).len(), n),
        n == 8nat,
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    reveal(spec_emit_op);
    let s1 = spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32);
    let s2 = spec_emit_load_reg(val_reg);
    let s3 = seq![0x4Du8, 0x31u8, 0xC0u8];
    let body = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let lp = spec_emit_row_loop(body);
    let hdr = pos + 18;
    let op_end = hdr + 21;
    lemma_matches_split(code, pos, s1 + s2 + s3, lp);
    lemma_matches_split(code, pos, s1 + s2, s3);
    lemma_matches_split(code, pos, s1, s2);
    lemma_split_row_loop(code, hdr, body);

    lemma_decode_load_ctx_ptr(code, pos, 0x89u8, ((dst as int) * 8) as u32);
    lemma_decode_stack_reg8(code, pos + 7, 0x8Bu8, val_reg);
    lemma_decode_rex_reg3(code, pos + 15, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_bf_zero(code, hdr);
    lemma_bf_cons(code, pos + 15, 3, hdr, 0nat);
    lemma_bf_cons(code, pos + 7, 8, hdr, 1nat);
    lemma_bf_cons(code, pos, 7, hdr, 2nat);
    lemma_bf_to_steps(code, pos, hdr, 3nat);

    lemma_decode_rex_sib4(code, hdr + 9, 0x4Bu8, 0x89u8, 0x04u8, 0xC1u8);
    lemma_bf_one(code, hdr + 9, 4);
    lemma_row_loop_steps(code, hdr, body, 1nat);
    lemma_steps_concat(code, pos, hdr, op_end, 3nat, 5nat);
    if prove_aligned {
        lemma_steps_concat(code, 0, pos, hdr, n_before, 3nat);
        lemma_steps_concat(code, 0, hdr, op_end, n_before + 3nat, 5nat);
        lemma_steps_implies_is_start(code, 0, hdr, n_before + 3nat);
        lemma_steps_implies_is_start(code, 0, op_end, n_before + 8nat);
        lemma_row_loop_extend_aligned(code, hdr, body, 1nat);
        lemma_bf_extend_aligned(code, pos, hdr, 3nat);
    }
    8nat
}

proof fn lemma_op_mapun_admit(
    code: Seq<u8>, pos: int, dst: u8, src: u8, uop: UnOpV1, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_unop_v1_supported(uop),
        matches_at(code, pos, spec_emit_op(OpV1::MapUn { dst, src, op: uop })),
        pos + spec_emit_op(OpV1::MapUn { dst, src, op: uop }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(OpV1::MapUn { dst, src, op: uop }).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::MapUn { dst, src, op: uop }).len(), n),
        n == spec_op_insn_count(OpV1::MapUn { dst, src, op: uop }),
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    reveal(spec_emit_unop_alu);
    reveal(spec_emit_op);
    let s1 = spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32);
    let s2 = spec_emit_load_ctx_ptr(0x91u8, ((src as int) * 8) as u32);
    let s3 = seq![0x4Du8, 0x31u8, 0xC0u8];
    let ld = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let alu = spec_emit_unop_alu(uop);
    let st = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let body = ld + alu + st;
    let lp = spec_emit_row_loop(body);
    let hdr = pos + 17;
    let op_end = pos + spec_emit_op(OpV1::MapUn { dst, src, op: uop }).len();
    lemma_matches_split(code, pos, s1 + s2 + s3, lp);
    lemma_matches_split(code, pos, s1 + s2, s3);
    lemma_matches_split(code, pos, s1, s2);
    lemma_split_row_loop(code, hdr, body);
    lemma_matches_split(code, hdr + 9, ld + alu, st);
    lemma_matches_split(code, hdr + 9, ld, alu);

    lemma_decode_load_ctx_ptr(code, pos, 0x89u8, ((dst as int) * 8) as u32);
    lemma_decode_load_ctx_ptr(code, pos + 7, 0x91u8, ((src as int) * 8) as u32);
    lemma_decode_rex_reg3(code, pos + 14, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_bf_zero(code, hdr);
    lemma_bf_cons(code, pos + 14, 3, hdr, 0nat);
    lemma_bf_cons(code, pos + 7, 7, hdr, 1nat);
    lemma_bf_cons(code, pos, 7, hdr, 2nat);
    lemma_bf_to_steps(code, pos, hdr, 3nat);

    lemma_decode_rex_sib4(code, hdr + 9, 0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8);
    lemma_bf_one(code, hdr + 9, 4);
    let n_alu = lemma_unop_alu_bf(code, hdr + 13, uop);
    lemma_decode_rex_sib4(code, hdr + 13 + alu.len(), 0x4Bu8, 0x89u8, 0x04u8, 0xC1u8);
    lemma_bf_one(code, hdr + 13 + alu.len(), 4);
    lemma_bf_concat(code, hdr + 9, hdr + 13, hdr + 13 + alu.len(), 1nat, n_alu);
    lemma_bf_concat(code, hdr + 9, hdr + 13 + alu.len(), hdr + 9 + body.len(), 1nat + n_alu, 1nat);

    let n_body = n_alu + 2nat;
    lemma_row_loop_steps(code, hdr, body, n_body);
    lemma_steps_concat(code, pos, hdr, op_end, 3nat, n_body + 4nat);
    if prove_aligned {
        lemma_steps_concat(code, 0, pos, hdr, n_before, 3nat);
        lemma_steps_concat(code, 0, hdr, op_end, n_before + 3nat, n_body + 4nat);
        lemma_steps_implies_is_start(code, 0, hdr, n_before + 3nat);
        lemma_steps_implies_is_start(code, 0, op_end, n_before + 3nat + n_body + 4nat);
        lemma_row_loop_extend_aligned(code, hdr, body, n_body);
        lemma_bf_extend_aligned(code, pos, hdr, 3nat);
    }
    n_body + 7nat
}

proof fn lemma_q16_part1_bf(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_q16_part1()),
    ensures
        spec_bf_steps(code, pos, pos + 35, 7nat),
{
    reveal(spec_q16_part1);
    let p1 = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let p2 = seq![0x48u8, 0x89u8, 0xC1u8];
    let p3 = seq![0x48u8, 0xC1u8, 0xE1u8, 32u8];
    let p4 = seq![0x48u8, 0xC1u8, 0xE9u8, 32u8];
    let p5 = spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_A0_OFF);
    let p6 = seq![0x48u8, 0xC1u8, 0xF8u8, 32u8];
    let p7 = spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_A1_OFF);
    let c2 = p1 + p2;
    let c3 = c2 + p3;
    let c4 = c3 + p4;
    let c5 = c4 + p5;
    let c6 = c5 + p6;
    lemma_matches_split(code, pos, c6, p7);
    lemma_matches_split(code, pos, c5, p6);
    lemma_matches_split(code, pos, c4, p5);
    lemma_matches_split(code, pos, c3, p4);
    lemma_matches_split(code, pos, c2, p3);
    lemma_matches_split(code, pos, p1, p2);

    lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8);
    lemma_decode_rex_reg3(code, pos + 4, 0x48u8, 0x89u8, 0xC1u8);
    lemma_decode_shift_imm4(code, pos + 7, 0xE1u8, 32u8);
    lemma_decode_shift_imm4(code, pos + 11, 0xE9u8, 32u8);
    lemma_decode_stack_disp32_8(code, pos + 15, 0x89u8, 0x8Cu8, SCRATCH_A0_OFF);
    lemma_decode_shift_imm4(code, pos + 23, 0xF8u8, 32u8);
    lemma_decode_stack_disp32_8(code, pos + 27, 0x89u8, 0x84u8, SCRATCH_A1_OFF);

    lemma_bf_zero(code, pos + 35);
    lemma_bf_cons(code, pos + 27, 8, pos + 35, 0nat);
    lemma_bf_cons(code, pos + 23, 4, pos + 35, 1nat);
    lemma_bf_cons(code, pos + 15, 8, pos + 35, 2nat);
    lemma_bf_cons(code, pos + 11, 4, pos + 35, 3nat);
    lemma_bf_cons(code, pos + 7, 4, pos + 35, 4nat);
    lemma_bf_cons(code, pos + 4, 3, pos + 35, 5nat);
    lemma_bf_cons(code, pos, 4, pos + 35, 6nat);
}

proof fn lemma_q16_part2_bf(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_q16_part2()),
    ensures
        spec_bf_steps(code, pos, pos + 35, 7nat),
{
    reveal(spec_q16_part2);
    let p1 = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC3u8];
    let p2 = seq![0x48u8, 0x89u8, 0xC1u8];
    let p3 = seq![0x48u8, 0xC1u8, 0xE1u8, 32u8];
    let p4 = seq![0x48u8, 0xC1u8, 0xE9u8, 32u8];
    let p5 = spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_B0_OFF);
    let p6 = seq![0x48u8, 0xC1u8, 0xF8u8, 32u8];
    let p7 = spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_B1_OFF);
    let c2 = p1 + p2;
    let c3 = c2 + p3;
    let c4 = c3 + p4;
    let c5 = c4 + p5;
    let c6 = c5 + p6;
    lemma_matches_split(code, pos, c6, p7);
    lemma_matches_split(code, pos, c5, p6);
    lemma_matches_split(code, pos, c4, p5);
    lemma_matches_split(code, pos, c3, p4);
    lemma_matches_split(code, pos, c2, p3);
    lemma_matches_split(code, pos, p1, p2);

    lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x8Bu8, 0x04u8, 0xC3u8);
    lemma_decode_rex_reg3(code, pos + 4, 0x48u8, 0x89u8, 0xC1u8);
    lemma_decode_shift_imm4(code, pos + 7, 0xE1u8, 32u8);
    lemma_decode_shift_imm4(code, pos + 11, 0xE9u8, 32u8);
    lemma_decode_stack_disp32_8(code, pos + 15, 0x89u8, 0x8Cu8, SCRATCH_B0_OFF);
    lemma_decode_shift_imm4(code, pos + 23, 0xF8u8, 32u8);
    lemma_decode_stack_disp32_8(code, pos + 27, 0x89u8, 0x84u8, SCRATCH_B1_OFF);

    lemma_bf_zero(code, pos + 35);
    lemma_bf_cons(code, pos + 27, 8, pos + 35, 0nat);
    lemma_bf_cons(code, pos + 23, 4, pos + 35, 1nat);
    lemma_bf_cons(code, pos + 15, 8, pos + 35, 2nat);
    lemma_bf_cons(code, pos + 11, 4, pos + 35, 3nat);
    lemma_bf_cons(code, pos + 7, 4, pos + 35, 4nat);
    lemma_bf_cons(code, pos + 4, 3, pos + 35, 5nat);
    lemma_bf_cons(code, pos, 4, pos + 35, 6nat);
}

proof fn lemma_q16_part3_bf(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_q16_part3()),
    ensures
        spec_bf_steps(code, pos, pos + 37, 6nat),
{
    reveal(spec_q16_part3);
    let p1 = spec_emit_imul_stack(0x8Cu8, SCRATCH_A0_OFF);
    let p2 = seq![0x48u8, 0xC1u8, 0xE9u8, 16u8];
    let p3 = spec_emit_imul_stack(0x84u8, SCRATCH_A1_OFF);
    let p4 = seq![0x48u8, 0xC1u8, 0xE0u8, 48u8];
    let p5 = seq![0x48u8, 0x01u8, 0xC8u8];
    let p6 = spec_emit_stack_disp32(0x89u8, 0x84u8, SCRATCH_ACC_OFF);
    let c2 = p1 + p2;
    let c3 = c2 + p3;
    let c4 = c3 + p4;
    let c5 = c4 + p5;
    lemma_matches_split(code, pos, c5, p6);
    lemma_matches_split(code, pos, c4, p5);
    lemma_matches_split(code, pos, c3, p4);
    lemma_matches_split(code, pos, c2, p3);
    lemma_matches_split(code, pos, p1, p2);

    lemma_decode_imul_stack9(code, pos, 0x8Cu8, SCRATCH_A0_OFF);
    lemma_decode_shift_imm4(code, pos + 9, 0xE9u8, 16u8);
    lemma_decode_imul_stack9(code, pos + 13, 0x84u8, SCRATCH_A1_OFF);
    lemma_decode_shift_imm4(code, pos + 22, 0xE0u8, 48u8);
    lemma_decode_rex_reg3(code, pos + 26, 0x48u8, 0x01u8, 0xC8u8);
    lemma_decode_stack_disp32_8(code, pos + 29, 0x89u8, 0x84u8, SCRATCH_ACC_OFF);

    lemma_bf_zero(code, pos + 37);
    lemma_bf_cons(code, pos + 29, 8, pos + 37, 0nat);
    lemma_bf_cons(code, pos + 26, 3, pos + 37, 1nat);
    lemma_bf_cons(code, pos + 22, 4, pos + 37, 2nat);
    lemma_bf_cons(code, pos + 13, 9, pos + 37, 3nat);
    lemma_bf_cons(code, pos + 9, 4, pos + 37, 4nat);
    lemma_bf_cons(code, pos, 9, pos + 37, 5nat);
}

proof fn lemma_q16_part4_bf(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_q16_part4()),
    ensures
        spec_bf_steps(code, pos, pos + 53, 8nat),
{
    reveal(spec_q16_part4);
    let p1 = spec_emit_stack_disp32(0x8Bu8, 0x84u8, SCRATCH_A0_OFF);
    let p2 = spec_emit_imul_stack(0x84u8, SCRATCH_B1_OFF);
    let p3 = spec_emit_stack_disp32(0x8Bu8, 0x8Cu8, SCRATCH_A1_OFF);
    let p4 = spec_emit_imul_stack(0x8Cu8, SCRATCH_B0_OFF);
    let p5 = seq![0x48u8, 0x01u8, 0xC8u8];
    let p6 = seq![0x48u8, 0xC1u8, 0xE0u8, 16u8];
    let p7 = spec_emit_stack_disp32(0x03u8, 0x84u8, SCRATCH_ACC_OFF);
    let p8 = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let c2 = p1 + p2;
    let c3 = c2 + p3;
    let c4 = c3 + p4;
    let c5 = c4 + p5;
    let c6 = c5 + p6;
    let c7 = c6 + p7;
    lemma_matches_split(code, pos, c7, p8);
    lemma_matches_split(code, pos, c6, p7);
    lemma_matches_split(code, pos, c5, p6);
    lemma_matches_split(code, pos, c4, p5);
    lemma_matches_split(code, pos, c3, p4);
    lemma_matches_split(code, pos, c2, p3);
    lemma_matches_split(code, pos, p1, p2);

    lemma_decode_stack_disp32_8(code, pos, 0x8Bu8, 0x84u8, SCRATCH_A0_OFF);
    lemma_decode_imul_stack9(code, pos + 8, 0x84u8, SCRATCH_B1_OFF);
    lemma_decode_stack_disp32_8(code, pos + 17, 0x8Bu8, 0x8Cu8, SCRATCH_A1_OFF);
    lemma_decode_imul_stack9(code, pos + 25, 0x8Cu8, SCRATCH_B0_OFF);
    lemma_decode_rex_reg3(code, pos + 34, 0x48u8, 0x01u8, 0xC8u8);
    lemma_decode_shift_imm4(code, pos + 37, 0xE0u8, 16u8);
    lemma_decode_stack_disp32_8(code, pos + 41, 0x03u8, 0x84u8, SCRATCH_ACC_OFF);
    lemma_decode_rex_sib4(code, pos + 49, 0x4Bu8, 0x89u8, 0x04u8, 0xC1u8);

    lemma_bf_zero(code, pos + 53);
    lemma_bf_cons(code, pos + 49, 4, pos + 53, 0nat);
    lemma_bf_cons(code, pos + 41, 8, pos + 53, 1nat);
    lemma_bf_cons(code, pos + 37, 4, pos + 53, 2nat);
    lemma_bf_cons(code, pos + 34, 3, pos + 53, 3nat);
    lemma_bf_cons(code, pos + 25, 9, pos + 53, 4nat);
    lemma_bf_cons(code, pos + 17, 8, pos + 53, 5nat);
    lemma_bf_cons(code, pos + 8, 9, pos + 53, 6nat);
    lemma_bf_cons(code, pos, 8, pos + 53, 7nat);
}

proof fn lemma_q16_body_bf(code: Seq<u8>, pos: int)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_q16_mul_wide_body()),
    ensures
        spec_bf_steps(code, pos, pos + 160, 28nat),
{
    reveal(spec_emit_q16_mul_wide_body);
    lemma_q16_body_len();
    let q1 = spec_q16_part1();
    let q2 = spec_q16_part2();
    let q3 = spec_q16_part3();
    let q4 = spec_q16_part4();
    lemma_matches_split(code, pos, q1 + q2 + q3, q4);
    lemma_matches_split(code, pos, q1 + q2, q3);
    lemma_matches_split(code, pos, q1, q2);
    lemma_q16_part1_bf(code, pos);
    lemma_q16_part2_bf(code, pos + 35);
    lemma_q16_part3_bf(code, pos + 70);
    lemma_q16_part4_bf(code, pos + 107);
    lemma_bf_concat(code, pos, pos + 35, pos + 70, 7nat, 7nat);
    lemma_bf_concat(code, pos, pos + 70, pos + 107, 14nat, 6nat);
    lemma_bf_concat(code, pos, pos + 107, pos + 160, 20nat, 8nat);
}

proof fn lemma_op_q16_mul_wide_admit(
    code: Seq<u8>, pos: int, dst: u8, a: u8, b: u8, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide })),
        pos + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(
                code,
                pos + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }).len(),
            )
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }).len(), n),
        n == 38nat,
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    reveal(spec_emit_op);
    lemma_q16_body_len();
    let s0 = spec_emit_stack_disp32(0x89u8, 0x8Cu8, SCRATCH_RCX_OFF);
    let s1 = spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32);
    let s2 = spec_emit_load_ctx_ptr(0x91u8, ((a as int) * 8) as u32);
    let s3 = spec_emit_load_ctx_ptr(0x99u8, ((b as int) * 8) as u32);
    let s4 = seq![0x4Du8, 0x31u8, 0xC0u8];
    let body = spec_emit_q16_mul_wide_body();
    let lp = spec_emit_row_loop(body);
    let td = spec_emit_stack_disp32(0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF);
    let hdr = pos + 32;
    let loop_end = hdr + 177;
    let op_end = loop_end + 8;

    let c1 = s0 + s1;
    let c2 = c1 + s2;
    let c3 = c2 + s3;
    let c4 = c3 + s4;
    let c5 = c4 + lp;
    lemma_matches_split(code, pos, c5, td);
    lemma_matches_split(code, pos, c4, lp);
    lemma_matches_split(code, pos, c3, s4);
    lemma_matches_split(code, pos, c2, s3);
    lemma_matches_split(code, pos, c1, s2);
    lemma_matches_split(code, pos, s0, s1);

    lemma_decode_stack_disp32_8(code, pos, 0x89u8, 0x8Cu8, SCRATCH_RCX_OFF);
    lemma_decode_load_ctx_ptr(code, pos + 8, 0x89u8, ((dst as int) * 8) as u32);
    lemma_decode_load_ctx_ptr(code, pos + 15, 0x91u8, ((a as int) * 8) as u32);
    lemma_decode_load_ctx_ptr(code, pos + 22, 0x99u8, ((b as int) * 8) as u32);
    lemma_decode_rex_reg3(code, pos + 29, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_bf_zero(code, hdr);
    lemma_bf_cons(code, pos + 29, 3, hdr, 0nat);
    lemma_bf_cons(code, pos + 22, 7, hdr, 1nat);
    lemma_bf_cons(code, pos + 15, 7, hdr, 2nat);
    lemma_bf_cons(code, pos + 8, 7, hdr, 3nat);
    lemma_bf_cons(code, pos, 8, hdr, 4nat);
    lemma_bf_to_steps(code, pos, hdr, 5nat);

    lemma_split_row_loop(code, hdr, body);
    lemma_q16_body_bf(code, hdr + 9);
    lemma_row_loop_steps(code, hdr, body, 28nat);

    lemma_decode_stack_disp32_8(code, loop_end, 0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF);
    lemma_bf_one(code, loop_end, 8);
    lemma_bf_to_steps(code, loop_end, op_end, 1nat);

    lemma_steps_concat(code, pos, hdr, loop_end, 5nat, 32nat);
    lemma_steps_concat(code, pos, loop_end, op_end, 37nat, 1nat);
    if prove_aligned {
        lemma_steps_concat(code, 0, pos, hdr, n_before, 5nat);
        lemma_steps_concat(code, 0, hdr, loop_end, n_before + 5nat, 32nat);
        lemma_steps_implies_is_start(code, 0, hdr, n_before + 5nat);
        lemma_steps_implies_is_start(code, 0, loop_end, n_before + 37nat);
        lemma_bf_extend_aligned(code, loop_end, op_end, 1nat);
        lemma_row_loop_extend_aligned(code, hdr, body, 28nat);
        lemma_bf_extend_aligned(code, pos, hdr, 5nat);
    }
    38nat
}

proof fn lemma_op_mapbin_setup_bf(
    code: Seq<u8>, pos: int, dst: u8, a: u8, b: u8, bop: BinOpV1,
)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_binop_v1_supported(bop),
        !matches!(bop, BinOpV1::Q16MulWide),
        matches_at(code, pos, spec_emit_op(OpV1::MapBin { dst, a, b, op: bop })),
    ensures ({
        let ld = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
        let alu = spec_emit_binop_mem_r11(bop);
        let st = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
        let body = ld + alu + st;
        &&& spec_bf_steps(code, pos, pos + 24, 4nat)
        &&& matches_at(code, pos + 24, spec_emit_row_loop(body))
        &&& body.len() <= 26
    }),
{
    reveal(spec_emit_op);
    let s1 = spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32);
    let s2 = spec_emit_load_ctx_ptr(0x91u8, ((a as int) * 8) as u32);
    let s3 = spec_emit_load_ctx_ptr(0x99u8, ((b as int) * 8) as u32);
    let s4 = seq![0x4Du8, 0x31u8, 0xC0u8];
    let ld = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let alu = spec_emit_binop_mem_r11(bop);
    let st = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let body = ld + alu + st;
    let lp = spec_emit_row_loop(body);
    lemma_matches_split(code, pos, s1 + s2 + s3 + s4, lp);
    lemma_matches_split(code, pos, s1 + s2 + s3, s4);
    lemma_matches_split(code, pos, s1 + s2, s3);
    lemma_matches_split(code, pos, s1, s2);

    lemma_decode_load_ctx_ptr(code, pos, 0x89u8, ((dst as int) * 8) as u32);
    lemma_decode_load_ctx_ptr(code, pos + 7, 0x91u8, ((a as int) * 8) as u32);
    lemma_decode_load_ctx_ptr(code, pos + 14, 0x99u8, ((b as int) * 8) as u32);
    lemma_decode_rex_reg3(code, pos + 21, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_bf_zero(code, pos + 24);
    lemma_bf_cons(code, pos + 21, 3, pos + 24, 0nat);
    lemma_bf_cons(code, pos + 14, 7, pos + 24, 1nat);
    lemma_bf_cons(code, pos + 7, 7, pos + 24, 2nat);
    lemma_bf_cons(code, pos, 7, pos + 24, 3nat);
    reveal(spec_emit_binop_mem_r11);
}

proof fn lemma_op_mapbin_body_bf(code: Seq<u8>, pos: int, bop: BinOpV1) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_binop_v1_supported(bop),
        !matches!(bop, BinOpV1::Q16MulWide),
        matches_at(code, pos,
            seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
                + spec_emit_binop_mem_r11(bop)
                + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8]),
    ensures
        spec_bf_steps(code, pos, pos + 8 + spec_emit_binop_mem_r11(bop).len(), n),
        n == match bop {
            BinOpV1::Add | BinOpV1::Sub | BinOpV1::Mul | BinOpV1::And | BinOpV1::Or | BinOpV1::Xor => 3nat,
            BinOpV1::Eq | BinOpV1::LtS | BinOpV1::LtU => 5nat,
            _ => 0nat,
        },
{
    let ld = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let alu = spec_emit_binop_mem_r11(bop);
    let st = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    lemma_matches_split(code, pos, ld + alu, st);
    lemma_matches_split(code, pos, ld, alu);
    lemma_decode_rex_sib4(code, pos, 0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8);
    lemma_bf_one(code, pos, 4);
    let n_alu = lemma_binop_mem_bf(code, pos + 4, bop);
    lemma_decode_rex_sib4(code, pos + 4 + alu.len(), 0x4Bu8, 0x89u8, 0x04u8, 0xC1u8);
    lemma_bf_one(code, pos + 4 + alu.len(), 4);
    lemma_bf_concat(code, pos, pos + 4, pos + 4 + alu.len(), 1nat, n_alu);
    lemma_bf_concat(code, pos, pos + 4 + alu.len(), pos + 8 + alu.len(), 1nat + n_alu, 1nat);
    n_alu + 2nat
}

proof fn lemma_op_mapbin_admit(
    code: Seq<u8>, pos: int, dst: u8, a: u8, b: u8, bop: BinOpV1, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_binop_v1_supported(bop),
        matches_at(code, pos, spec_emit_op(OpV1::MapBin { dst, a, b, op: bop })),
        pos + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::MapBin { dst, a, b, op: bop }).len(), n),
        n == spec_op_insn_count(OpV1::MapBin { dst, a, b, op: bop }),
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    if matches!(bop, BinOpV1::Q16MulWide) {
        return lemma_op_q16_mul_wide_admit(code, pos, dst, a, b, n_before, prove_aligned);
    }
    reveal(spec_emit_op);
    let ld = seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8];
    let alu = spec_emit_binop_mem_r11(bop);
    let st = seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let body = ld + alu + st;
    let hdr = pos + 24;
    let op_end = hdr + spec_emit_row_loop(body).len();

    lemma_op_mapbin_setup_bf(code, pos, dst, a, b, bop);
    lemma_bf_to_steps(code, pos, hdr, 4nat);
    lemma_split_row_loop(code, hdr, body);
    let n_body = lemma_op_mapbin_body_bf(code, hdr + 9, bop);
    lemma_row_loop_steps(code, hdr, body, n_body);
    lemma_steps_concat(code, pos, hdr, op_end, 4nat, n_body + 4nat);
    if prove_aligned {
        lemma_steps_concat(code, 0, pos, hdr, n_before, 4nat);
        lemma_steps_concat(code, 0, hdr, op_end, n_before + 4nat, n_body + 4nat);
        lemma_steps_implies_is_start(code, 0, hdr, n_before + 4nat);
        lemma_steps_implies_is_start(code, 0, op_end, n_before + 4nat + n_body + 4nat);
        lemma_row_loop_extend_aligned(code, hdr, body, n_body);
        lemma_bf_extend_aligned(code, pos, hdr, 4nat);
    }
    n_body + 8nat
}

proof fn lemma_op_mapselect_admit(
    code: Seq<u8>, pos: int, dst: u8, cond: u8, t: u8, f: u8, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_op(OpV1::MapSelect { dst, cond, t, f })),
        pos + spec_emit_op(OpV1::MapSelect { dst, cond, t, f }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(OpV1::MapSelect { dst, cond, t, f }).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::MapSelect { dst, cond, t, f }).len(), n),
        n == 15nat,
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    reveal(spec_emit_op);
    let s1 = spec_emit_load_ctx_ptr(0x89u8, ((dst as int) * 8) as u32);
    let s2 = seq![0x4Du8, 0x31u8, 0xC0u8];
    let body = spec_emit_load_ctx_ptr(0x91u8, ((cond as int) * 8) as u32)
        + seq![0x4Fu8, 0x8Bu8, 0x1Cu8, 0xC2u8]
        + spec_emit_load_ctx_ptr(0x91u8, ((f as int) * 8) as u32)
        + seq![0x4Bu8, 0x8Bu8, 0x04u8, 0xC2u8]
        + spec_emit_load_ctx_ptr(0x91u8, ((t as int) * 8) as u32)
        + seq![0x4Fu8, 0x8Bu8, 0x14u8, 0xC2u8]
        + seq![0x49u8, 0x83u8, 0xFBu8, 0x00u8]
        + seq![0x49u8, 0x0Fu8, 0x45u8, 0xC2u8]
        + seq![0x4Bu8, 0x89u8, 0x04u8, 0xC1u8];
    let lp = spec_emit_row_loop(body);
    let hdr = pos + 10;
    let op_end = hdr + 62;
    lemma_matches_split(code, pos, s1 + s2, lp);
    lemma_matches_split(code, pos, s1, s2);
    lemma_split_row_loop(code, hdr, body);

    lemma_decode_load_ctx_ptr(code, pos, 0x89u8, ((dst as int) * 8) as u32);
    lemma_decode_rex_reg3(code, pos + 7, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_bf_zero(code, hdr);
    lemma_bf_cons(code, pos + 7, 3, hdr, 0nat);
    lemma_bf_cons(code, pos, 7, hdr, 1nat);
    lemma_bf_to_steps(code, pos, hdr, 2nat);

    lemma_map_select_body_bf(code, hdr + 9, cond, t, f);
    lemma_row_loop_steps(code, hdr, body, 9nat);
    lemma_steps_concat(code, pos, hdr, op_end, 2nat, 13nat);
    if prove_aligned {
        lemma_steps_concat(code, 0, pos, hdr, n_before, 2nat);
        lemma_steps_concat(code, 0, hdr, op_end, n_before + 2nat, 13nat);
        lemma_steps_implies_is_start(code, 0, hdr, n_before + 2nat);
        lemma_steps_implies_is_start(code, 0, op_end, n_before + 15nat);
        lemma_row_loop_extend_aligned(code, hdr, body, 9nat);
        lemma_bf_extend_aligned(code, pos, hdr, 2nat);
    }
    15nat
}

proof fn lemma_op_reduce_admit(
    code: Seq<u8>, pos: int, dst_reg: u8, src: u8, n_before: nat, prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add })),
        pos + spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add }).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add }).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(OpV1::Reduce { dst_reg, src, op: RedOp::Add }).len(), n),
        n == 9nat,
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    reveal(spec_emit_op);
    let s1 = spec_emit_load_ctx_ptr(0x91u8, ((src as int) * 8) as u32);
    let s2 = seq![0x48u8, 0x31u8, 0xC0u8];
    let s3 = seq![0x4Du8, 0x31u8, 0xC0u8];
    let body = seq![0x4Bu8, 0x03u8, 0x04u8, 0xC2u8];
    let lp = spec_emit_row_loop(body);
    let st = spec_emit_store_reg(dst_reg);
    let hdr = pos + 13;
    let loop_end = hdr + 21;
    let op_end = loop_end + 8;
    lemma_matches_split(code, pos, s1 + s2 + s3 + lp, st);
    lemma_matches_split(code, pos, s1 + s2 + s3, lp);
    lemma_matches_split(code, pos, s1 + s2, s3);
    lemma_matches_split(code, pos, s1, s2);
    lemma_split_row_loop(code, hdr, body);

    lemma_decode_load_ctx_ptr(code, pos, 0x91u8, ((src as int) * 8) as u32);
    lemma_decode_rex_reg3(code, pos + 7, 0x48u8, 0x31u8, 0xC0u8);
    lemma_decode_rex_reg3(code, pos + 10, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_bf_zero(code, hdr);
    lemma_bf_cons(code, pos + 10, 3, hdr, 0nat);
    lemma_bf_cons(code, pos + 7, 3, hdr, 1nat);
    lemma_bf_cons(code, pos, 7, hdr, 2nat);
    lemma_bf_to_steps(code, pos, hdr, 3nat);

    lemma_decode_rex_sib4(code, hdr + 9, 0x4Bu8, 0x03u8, 0x04u8, 0xC2u8);
    lemma_bf_one(code, hdr + 9, 4);
    lemma_row_loop_steps(code, hdr, body, 1nat);

    lemma_decode_stack_reg8(code, loop_end, 0x89u8, dst_reg);
    lemma_bf_one(code, loop_end, 8);
    lemma_bf_to_steps(code, loop_end, op_end, 1nat);

    lemma_steps_concat(code, pos, hdr, loop_end, 3nat, 5nat);
    lemma_steps_concat(code, pos, loop_end, op_end, 8nat, 1nat);
    if prove_aligned {
        lemma_steps_concat(code, 0, pos, hdr, n_before, 3nat);
        lemma_steps_concat(code, 0, hdr, loop_end, n_before + 3nat, 5nat);
        lemma_steps_implies_is_start(code, 0, hdr, n_before + 3nat);
        lemma_steps_implies_is_start(code, 0, loop_end, n_before + 8nat);
        lemma_bf_extend_aligned(code, loop_end, op_end, 1nat);
        lemma_row_loop_extend_aligned(code, hdr, body, 1nat);
        lemma_bf_extend_aligned(code, pos, hdr, 3nat);
    }
    9nat
}

/// Dispatcher over all 6 supported `OpV1` variants.
proof fn lemma_op_admit(
    code: Seq<u8>,
    pos: int,
    op: OpV1,
    n_before: nat,
    prove_aligned: bool,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        spec_op_v1_supported(op),
        matches_at(code, pos, spec_emit_op(op)),
        pos + spec_emit_op(op).len() < code.len(),
        prove_aligned ==> (
            spec_steps(code, 0, pos, n_before)
            && spec_admit_aligned(code, pos + spec_emit_op(op).len())
        ),
    ensures
        spec_steps(code, pos, pos + spec_emit_op(op).len(), n),
        n == spec_op_insn_count(op),
        prove_aligned ==> spec_admit_aligned(code, pos),
{
    match op {
        OpV1::SetConst { dst, val } => lemma_op_setconst_admit(code, pos, dst, val, n_before, prove_aligned),
        OpV1::Fill { dst, val_reg } => lemma_op_fill_admit(code, pos, dst, val_reg, n_before, prove_aligned),
        OpV1::MapUn { dst, src, op: uop } => lemma_op_mapun_admit(code, pos, dst, src, uop, n_before, prove_aligned),
        OpV1::MapBin { dst, a, b, op: bop } => lemma_op_mapbin_admit(code, pos, dst, a, b, bop, n_before, prove_aligned),
        OpV1::MapSelect { dst, cond, t, f } => lemma_op_mapselect_admit(code, pos, dst, cond, t, f, n_before, prove_aligned),
        OpV1::Reduce { dst_reg, src, op: RedOp::Add } => lemma_op_reduce_admit(code, pos, dst_reg, src, n_before, prove_aligned),
        _ => 0nat,
    }
}

proof fn lemma_ops_prefix_steps(code: Seq<u8>, prog: Seq<OpV1>, k: int, base: int) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        0 <= k <= prog.len(),
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
        matches_at(code, base, spec_emit_ops_prefix(prog, k)),
        base + spec_emit_ops_prefix(prog, k).len() < code.len(),
    ensures
        spec_steps(code, base, base + spec_emit_ops_prefix(prog, k).len(), n),
        n == spec_ops_prefix_insn_count(prog, k),
    decreases k,
{
    if k == 0 {
        lemma_steps_zero(code, base);
        0nat
    } else {
        let prev = spec_emit_ops_prefix(prog, k - 1);
        let cur = spec_emit_op(prog[k - 1]);
        lemma_matches_split(code, base, prev, cur);
        let n_prev = lemma_ops_prefix_steps(code, prog, k - 1, base);
        let n_cur = lemma_op_admit(code, base + prev.len(), prog[k - 1], 0nat, false);
        lemma_steps_concat(code, base, base + prev.len(), base + prev.len() + cur.len(), n_prev, n_cur);
        n_prev + n_cur
    }
}

proof fn lemma_ops_prefix_extend_aligned(
    code: Seq<u8>,
    prog: Seq<OpV1>,
    k: int,
    base: int,
    n_base: nat,
)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        0 <= k <= prog.len(),
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
        matches_at(code, base, spec_emit_ops_prefix(prog, k)),
        base + spec_emit_ops_prefix(prog, k).len() < code.len(),
        spec_steps(code, 0, base, n_base),
        spec_admit_aligned(code, base + spec_emit_ops_prefix(prog, k).len()),
    ensures
        spec_admit_aligned(code, base),
    decreases k,
{
    if k > 0 {
        let prev = spec_emit_ops_prefix(prog, k - 1);
        let cur = spec_emit_op(prog[k - 1]);
        lemma_matches_split(code, base, prev, cur);
        let n_prev = lemma_ops_prefix_steps(code, prog, k - 1, base);
        lemma_steps_concat(code, 0, base, base + prev.len(), n_base, n_prev);
        let _ = lemma_op_admit(code, base + prev.len(), prog[k - 1], n_base + n_prev, true);
        lemma_ops_prefix_extend_aligned(code, prog, k - 1, base, n_base);
    }
}

proof fn lemma_scalar_export_bf(
    code: Seq<u8>,
    pos: int,
    has_scalar_export: bool,
    export_scalar_reg: u8,
) -> (n: nat)
    requires
        code.len() <= MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_scalar_export(has_scalar_export, export_scalar_reg)),
    ensures
        spec_bf_steps(code, pos, pos + spec_emit_scalar_export(has_scalar_export, export_scalar_reg).len(), n),
        n == if has_scalar_export { 3nat } else { 0nat },
{
    if has_scalar_export {
        let e1 = spec_emit_load_ctx_ptr(0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF);
        let e2 = spec_emit_load_reg(export_scalar_reg);
        let e3 = seq![0x49u8, 0x89u8, 0x02u8];
        lemma_matches_split(code, pos, e1 + e2, e3);
        lemma_matches_split(code, pos, e1, e2);
        lemma_decode_load_ctx_ptr(code, pos, 0x91u8, ATTEMPT_CTX_SCALAR_OUT_OFF);
        lemma_decode_stack_reg8(code, pos + 7, 0x8Bu8, export_scalar_reg);
        lemma_decode_store_scalar_out(code, pos + 15);
        lemma_bf_zero(code, pos + 18);
        lemma_bf_cons(code, pos + 15, 3, pos + 18, 0nat);
        lemma_bf_cons(code, pos + 7, 8, pos + 18, 1nat);
        lemma_bf_cons(code, pos, 7, pos + 18, 2nat);
        3nat
    } else {
        lemma_bf_zero(code, pos);
        0nat
    }
}

proof fn lemma_split_prog_sections(
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
)
    ensures ({
        let b = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
        let prol = spec_emit_prologue();
        let ops = spec_emit_ops_prefix(prog, prog.len() as int);
        let exp = spec_emit_scalar_export(has_scalar_export, export_scalar_reg);
        let pos_ops: int = 7;
        let pos_exp: int = pos_ops + ops.len() as int;
        let pos_epil: int = pos_exp + exp.len() as int;
        let pos_ud2: int = pos_epil + 7;
        &&& b.len() == pos_ud2 + 2
        &&& matches_at(b, 0, prol)
        &&& matches_at(b, pos_ops, ops)
        &&& matches_at(b, pos_exp, exp)
        &&& matches_at(b, pos_epil, seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES))
        &&& matches_at(b, pos_ud2, seq![0x0Fu8, 0x0Bu8])
    }),
{
    let b = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
    let prol = spec_emit_prologue();
    let ops = spec_emit_ops_prefix(prog, prog.len() as int);
    let exp = spec_emit_scalar_export(has_scalar_export, export_scalar_reg);
    let epil = spec_emit_epilogue();
    let pos_epil: int = 7 + ops.len() as int + exp.len() as int;
    lemma_matches_self(b);
    lemma_matches_split(b, 0, prol + ops + exp, epil);
    lemma_matches_split(b, 0, prol + ops, exp);
    lemma_matches_split(b, 0, prol, ops);
    lemma_matches_split(b, pos_epil, seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES), seq![0x0Fu8, 0x0Bu8]);
}

proof fn lemma_prog_steps_from_sections(
    b: Seq<u8>,
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
) -> (total_before_ud2: nat)
    requires
        1 <= prog.len() <= MAX_V1_EMIT_OPS,
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
        spec_prog_insn_count(prog, has_scalar_export) <= MAX_BLOCK_INSNS as nat,
        b.len() <= MAX_BLOCK_BYTES,
        b.len() == 7 + spec_emit_ops_prefix(prog, prog.len() as int).len()
            + spec_emit_scalar_export(has_scalar_export, export_scalar_reg).len() + 9,
        matches_at(b, 0, spec_emit_prologue()),
        matches_at(b, 7, spec_emit_ops_prefix(prog, prog.len() as int)),
        matches_at(
            b,
            7 + spec_emit_ops_prefix(prog, prog.len() as int).len() as int,
            spec_emit_scalar_export(has_scalar_export, export_scalar_reg),
        ),
        matches_at(
            b,
            b.len() - 9,
            seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES),
        ),
    ensures
        spec_steps(b, 0, b.len() - 2, total_before_ud2),
        total_before_ud2 + 1nat == spec_prog_insn_count(prog, has_scalar_export),
        total_before_ud2 + 1nat <= MAX_V1_PROG_BOUND_INSNS as nat,
{
    let pos_ops: int = 7;
    let pos_exp: int = pos_ops + spec_emit_ops_prefix(prog, prog.len() as int).len() as int;
    let pos_epil: int = b.len() - 9;
    let pos_ud2: int = b.len() - 2;

    lemma_decode_sub_or_add_rsp(b, 0, 0xECu8);
    lemma_bf_one(b, 0, 7);
    lemma_bf_to_steps(b, 0, pos_ops, 1nat);

    let n_ops = lemma_ops_prefix_steps(b, prog, prog.len() as int, pos_ops);
    let n_exp = lemma_scalar_export_bf(b, pos_exp, has_scalar_export, export_scalar_reg);
    lemma_bf_to_steps(b, pos_exp, pos_epil, n_exp);

    lemma_decode_sub_or_add_rsp(b, pos_epil, 0xC4u8);
    lemma_bf_one(b, pos_epil, 7);
    lemma_bf_to_steps(b, pos_epil, pos_ud2, 1nat);

    lemma_steps_concat(b, 0, pos_ops, pos_exp, 1nat, n_ops);
    lemma_steps_concat(b, 0, pos_exp, pos_epil, 1nat + n_ops, n_exp);
    lemma_steps_concat(b, 0, pos_epil, pos_ud2, 1nat + n_ops + n_exp, 1nat);
    2nat + n_ops + n_exp
}

proof fn lemma_prog_aligned_from_sections(
    b: Seq<u8>,
    prog: Seq<OpV1>,
    has_scalar_export: bool,
    export_scalar_reg: u8,
)
    requires
        1 <= prog.len() <= MAX_V1_EMIT_OPS,
        forall|i: int| 0 <= i < prog.len() ==> spec_op_v1_supported(#[trigger] prog[i]),
        b.len() <= MAX_BLOCK_BYTES,
        b.len() == 7 + spec_emit_ops_prefix(prog, prog.len() as int).len()
            + spec_emit_scalar_export(has_scalar_export, export_scalar_reg).len() + 9,
        matches_at(b, 0, spec_emit_prologue()),
        matches_at(b, 7, spec_emit_ops_prefix(prog, prog.len() as int)),
        matches_at(
            b,
            7 + spec_emit_ops_prefix(prog, prog.len() as int).len() as int,
            spec_emit_scalar_export(has_scalar_export, export_scalar_reg),
        ),
        matches_at(
            b,
            b.len() - 9,
            seq![0x48u8, 0x81u8, 0xC4u8] + spec_le32(V1_FRAME_BYTES),
        ),
        matches_at(b, b.len() - 2, seq![0x0Fu8, 0x0Bu8]),
    ensures
        spec_admit_aligned(b, 0),
{
    let pos_ops: int = 7;
    let pos_exp: int = pos_ops + spec_emit_ops_prefix(prog, prog.len() as int).len() as int;
    let pos_epil: int = b.len() - 9;
    let pos_ud2: int = b.len() - 2;

    lemma_decode_sub_or_add_rsp(b, 0, 0xECu8);
    lemma_bf_one(b, 0, 7);
    lemma_bf_to_steps(b, 0, pos_ops, 1nat);

    let n_exp = lemma_scalar_export_bf(b, pos_exp, has_scalar_export, export_scalar_reg);
    lemma_decode_sub_or_add_rsp(b, pos_epil, 0xC4u8);
    lemma_bf_one(b, pos_epil, 7);
    lemma_ud2_end_aligned(b, pos_ud2);

    lemma_bf_extend_aligned(b, pos_epil, pos_ud2, 1nat);
    lemma_bf_extend_aligned(b, pos_exp, pos_epil, n_exp);
    lemma_ops_prefix_extend_aligned(b, prog, prog.len() as int, pos_ops, 1nat);
    lemma_bf_extend_aligned(b, 0, pos_ops, 1nat);
}

/// Universal Validator Admission Theorem for the Step 7 / Step 8A Ring-3 IR v1 Compiler:
/// For EVERY program accepted by `spec_prog_v1_subset_ok`, the deterministic emitted byte
/// stream `spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg)` satisfies ALL
/// mathematical admission predicates of `verified/validator.rs` (`spec_stream_valid` within
/// `<= 512` instructions, `spec_stream_branches_aligned`, `!spec_stream_uses_avx2`,
/// byte bound `<= 4,096`, and trailing `ud2` `0x0F 0x0B`).
pub proof fn lemma_emit_v1_universally_admitted(
    prog: Seq<OpV1>,
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
)
    requires
        spec_prog_v1_subset_ok(prog, ro_input_mask, has_scalar_export, export_scalar_reg),
    ensures ({
        let b = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
        &&& 2 <= b.len() <= MAX_V1_PROG_BOUND_BYTES
        &&& b.len() <= MAX_BLOCK_BYTES
        &&& spec_stream_valid(b, 0, MAX_BLOCK_INSNS as int)
        &&& spec_stream_branches_aligned(b, 0)
        &&& !spec_stream_uses_avx2(b, 0)
        &&& b[b.len() - 2] == 0x0Fu8 && b[b.len() - 1] == 0x0Bu8
    }),
{
    lemma_emit_prog_len_bound(prog, has_scalar_export, export_scalar_reg);
    lemma_split_prog_sections(prog, has_scalar_export, export_scalar_reg);
    let b = spec_emit_prog_v1(prog, has_scalar_export, export_scalar_reg);
    let total_before_ud2 = lemma_prog_steps_from_sections(b, prog, has_scalar_export, export_scalar_reg);
    lemma_prog_aligned_from_sections(b, prog, has_scalar_export, export_scalar_reg);
    lemma_admit_finish(b, total_before_ud2);
}

} // verus! (val_admit)
} // mod val_admit

pub use self::emit_core::*;
pub use self::refine_core::{
    spec_decode_le32_at, spec_decode_le64_at, spec_rel32_signed, spec_stack_matches_regs,
    spec_uniform_regions_wf, spec_v1_x86_run, spec_v1_x86_step, V1X86State, Val64,
};
pub use self::refine_q16::lemma_q16_mul_wide_limbs_exact;
pub use self::refine::*;
pub use self::refine_chunks::*;
pub use self::val_admit::*;
