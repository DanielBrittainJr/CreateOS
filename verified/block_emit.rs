//! CreateOS — Milestone 2 Stage 2 Formally Verified x86-64 Block Emitter,
//! Closed-CFG Validator Admission Proof & Byte-Level Machine-Code Semantic Refinement
//! (`verified/block_emit.rs`).
//!
//! Lowers any verified `block_ir::BlockIr` into real x86-64 machine code targeting
//! the CreateOS Ring-3 ABI (`RCX = col table base`, `RDX = nrows`, `RSP = downward stack`,
//! terminating with `ud2` (`0x0F 0x0B`)) and proves BOTH:
//!   1. **Validator Admission:** Every emitted byte stream satisfies
//!      `validator::spec_stream_valid`, `validator::spec_stream_branches_aligned`,
//!      `!validator::spec_stream_uses_avx2`, and carries its exact FNV-1a digest.
//!   2. **Bit-Exact Byte-Level Semantic Refinement:** Executing the raw emitted bytes under
//!      byte-decoding x86-64 subset operational semantics (`spec_step_x86`, with Intel SDM
//!      sign-extension, carry-flag updates, and `#UD` fault RIP = `len - 2`) from ANY
//!      arbitrary initial volatile registers & uninitialized stack scratch terminates cleanly
//!      at `ud2` with `RSP` restored, zero faults, exact bounded step count, and produces the
//!      bit-identical output table `block_ir::eval_block(b, s, nrows)`.
//!   3. **End-to-End Composition:** `compile_fused_adjacent_x86` chains
//!      `block_ir::fuse_and_optimize_adjacent_in_beat` directly into `emit_block_x86`, proving
//!      multi-beat `spec_exec_emitted_beat_n` observational equivalence in a single theorem.
//!
//! 100% `#![no_std]` pure Rust + Verus:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO `admit`, ZERO floats
//!   - 100% Gate 8 total `pub` exec API (ZERO `requires` on any `pub fn`, ZERO `pub` fields on
//!     `#[verifier::type_invariant]` structs)

#![no_std]

extern crate block_ir;
extern crate validator;

use vstd::prelude::*;
use block_ir::{
    BlockIr, ExprNode, FusionReject, MAX_COLS, MAX_NODES, MAX_ROWS,
    beat_adjacent_fusion_legal, block_args_wf, col_in_mask, contract_refines,
    eval_beat, eval_beat_n, eval_block, eval_block_cell, eval_node,
    fuse_and_optimize_adjacent_in_beat, observe_view, replace_adjacent_in_beat,
    table_eq_except, table_eq_on_mask, table_wf,
    u64_add, u64_and, u64_mul, u64_or, u64_sub, u64_xor,
};

verus! {

// ============================================================================
// Constants
// ============================================================================

/// Maximum byte length of an emitted scalar `CoreBlock` v0 x86-64 stream.
/// Exact worst-case bound for 32 `Mul` nodes:
///   22 (prologue) + 9 (loop hdr) + 32*28 (body) + 8 (store) + 9 (latch) + 9 (epilogue) = 953 <= 1024.
pub const MAX_EMITTED_BYTES: usize = 1024;

pub spec const PROLOGUE_LEN: int = 22;
pub spec const LOOP_HDR_POS: int = 22;
pub spec const LOOP_HDR_LEN: int = 9;
pub spec const BODY_START: int = 31;
pub spec const STORE_OUT_LEN: int = 8;
pub spec const LATCH_LEN: int = 9;
pub spec const EPILOGUE_LEN: int = 9;
pub spec const FRAME_BYTES: int = 256;

// ============================================================================
// Section 1: Little-Endian Byte Encoding, Pattern Matching & Bit-Vector Lemmas
// ============================================================================

pub open spec fn u32_b0(v: u32) -> u8 { (v & 0xFFu32) as u8 }
pub open spec fn u32_b1(v: u32) -> u8 { ((v >> 8u32) & 0xFFu32) as u8 }
pub open spec fn u32_b2(v: u32) -> u8 { ((v >> 16u32) & 0xFFu32) as u8 }
pub open spec fn u32_b3(v: u32) -> u8 { ((v >> 24u32) & 0xFFu32) as u8 }

pub open spec fn u64_b0(v: u64) -> u8 { (v & 0xFFu64) as u8 }
pub open spec fn u64_b1(v: u64) -> u8 { ((v >> 8u64) & 0xFFu64) as u8 }
pub open spec fn u64_b2(v: u64) -> u8 { ((v >> 16u64) & 0xFFu64) as u8 }
pub open spec fn u64_b3(v: u64) -> u8 { ((v >> 24u64) & 0xFFu64) as u8 }
pub open spec fn u64_b4(v: u64) -> u8 { ((v >> 32u64) & 0xFFu64) as u8 }
pub open spec fn u64_b5(v: u64) -> u8 { ((v >> 40u64) & 0xFFu64) as u8 }
pub open spec fn u64_b6(v: u64) -> u8 { ((v >> 48u64) & 0xFFu64) as u8 }
pub open spec fn u64_b7(v: u64) -> u8 { ((v >> 56u64) & 0xFFu64) as u8 }

pub open spec fn matches_at(code: Seq<u8>, pos: int, pat: Seq<u8>) -> bool {
    0 <= pos && pos + pat.len() <= code.len()
        && forall|k: int| 0 <= k < pat.len() ==> code[pos + k] == #[trigger] pat[k]
}

proof fn lemma_matches_at_concat(code: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>)
    requires
        matches_at(code, pos, a + b),
    ensures
        matches_at(code, pos, a),
        matches_at(code, pos + a.len(), b),
{
    assert forall|k: int| 0 <= k < a.len() implies code[pos + k] == a[k] by {
        assert((a + b)[k] == a[k]);
    };
    assert forall|k: int| 0 <= k < b.len() implies code[pos + a.len() + k] == b[k] by {
        assert((a + b)[a.len() + k] == b[k]);
    };
}

proof fn lemma_matches_at_join(code: Seq<u8>, pos: int, a: Seq<u8>, b: Seq<u8>)
    requires
        matches_at(code, pos, a),
        matches_at(code, pos + a.len(), b),
    ensures
        matches_at(code, pos, a + b),
{
    assert forall|k: int| 0 <= k < (a + b).len() implies code[pos + k] == (a + b)[k] by {
        if k < a.len() {
            assert((a + b)[k] == a[k]);
        } else {
            let j = k - a.len();
            assert((a + b)[k] == b[j]);
            assert(pos + k == pos + a.len() + j);
        }
    };
}

proof fn lemma_matches_at_trans(code: Seq<u8>, pos: int, mid: Seq<u8>, off: int, sub: Seq<u8>)
    requires
        matches_at(code, pos, mid),
        matches_at(mid, off, sub),
    ensures
        matches_at(code, pos + off, sub),
{
    assert forall|k: int| 0 <= k < sub.len() implies code[pos + off + k] == sub[k] by {
        assert(mid[off + k] == sub[k]);
        assert(code[pos + (off + k)] == mid[off + k]);
    };
}

pub open spec fn spec_read_u32_le(bytes: Seq<u8>, pos: int) -> u32 {
    (bytes[pos] as u32)
        | ((bytes[pos + 1] as u32) << 8u32)
        | ((bytes[pos + 2] as u32) << 16u32)
        | ((bytes[pos + 3] as u32) << 24u32)
}

pub open spec fn spec_read_u64_le(bytes: Seq<u8>, pos: int) -> u64 {
    (bytes[pos] as u64)
        | ((bytes[pos + 1] as u64) << 8u64)
        | ((bytes[pos + 2] as u64) << 16u64)
        | ((bytes[pos + 3] as u64) << 24u64)
        | ((bytes[pos + 4] as u64) << 32u64)
        | ((bytes[pos + 5] as u64) << 40u64)
        | ((bytes[pos + 6] as u64) << 48u64)
        | ((bytes[pos + 7] as u64) << 56u64)
}

proof fn lemma_u32_le_pack(v: u32)
    ensures
        (u32_b0(v) as u32)
            | ((u32_b1(v) as u32) << 8u32)
            | ((u32_b2(v) as u32) << 16u32)
            | ((u32_b3(v) as u32) << 24u32) == v,
{
    assert(
        ((((v & 0xFFu32) as u8) as u32)
            | ((((v >> 8u32) & 0xFFu32) as u8) as u32) << 8u32
            | ((((v >> 16u32) & 0xFFu32) as u8) as u32) << 16u32
            | ((((v >> 24u32) & 0xFFu32) as u8) as u32) << 24u32) == v
    ) by (bit_vector);
}

proof fn lemma_read_u32_le_bytes(bytes: Seq<u8>, pos: int, v: u32)
    requires
        0 <= pos,
        pos + 4 <= bytes.len(),
        bytes[pos] == u32_b0(v),
        bytes[pos + 1] == u32_b1(v),
        bytes[pos + 2] == u32_b2(v),
        bytes[pos + 3] == u32_b3(v),
    ensures
        spec_read_u32_le(bytes, pos) == v,
        validator::spec_decode_rel32_u32(bytes, pos) == v,
{
    lemma_u32_le_pack(v);
    validator::lemma_decode_rel32_u32_bytes(bytes, pos);
}

proof fn lemma_u64_le_pack(v: u64)
    ensures
        (u64_b0(v) as u64)
            | ((u64_b1(v) as u64) << 8u64)
            | ((u64_b2(v) as u64) << 16u64)
            | ((u64_b3(v) as u64) << 24u64)
            | ((u64_b4(v) as u64) << 32u64)
            | ((u64_b5(v) as u64) << 40u64)
            | ((u64_b6(v) as u64) << 48u64)
            | ((u64_b7(v) as u64) << 56u64) == v,
{
    assert(
        ((((v & 0xFFu64) as u8) as u64)
            | ((((v >> 8u64) & 0xFFu64) as u8) as u64) << 8u64
            | ((((v >> 16u64) & 0xFFu64) as u8) as u64) << 16u64
            | ((((v >> 24u64) & 0xFFu64) as u8) as u64) << 24u64
            | ((((v >> 32u64) & 0xFFu64) as u8) as u64) << 32u64
            | ((((v >> 40u64) & 0xFFu64) as u8) as u64) << 40u64
            | ((((v >> 48u64) & 0xFFu64) as u8) as u64) << 48u64
            | ((((v >> 56u64) & 0xFFu64) as u8) as u64) << 56u64) == v
    ) by (bit_vector);
}

proof fn lemma_read_u64_le_bytes(bytes: Seq<u8>, pos: int, v: u64)
    requires
        0 <= pos,
        pos + 8 <= bytes.len(),
        bytes[pos] == u64_b0(v),
        bytes[pos + 1] == u64_b1(v),
        bytes[pos + 2] == u64_b2(v),
        bytes[pos + 3] == u64_b3(v),
        bytes[pos + 4] == u64_b4(v),
        bytes[pos + 5] == u64_b5(v),
        bytes[pos + 6] == u64_b6(v),
        bytes[pos + 7] == u64_b7(v),
    ensures
        spec_read_u64_le(bytes, pos) == v,
{
    lemma_u64_le_pack(v);
}

// ============================================================================
// Section 2: Independent Byte-Level x86-64 Operational Semantics
// ============================================================================

/// Architectural Ring-3 machine state for executing raw emitted x86-64 bytes.
/// - `rsp` is measured relative to initial `RSP0` (`USER_STACK_VA + 4096 - 8`), growing downward.
/// - `scratch` models the 32 8-byte stack slots `[RSP0 - 256, RSP0)`.
/// - `table` models the 4096-byte 8x64 `u64` column table at `[RCX]`.
pub struct X86State {
    pub rip: nat,
    pub rax: u64,
    pub rdx: u64,
    pub r8: u64,
    pub r9: u64,
    pub r10: u64,
    pub rsp: int,
    pub cf: bool,
    pub halted: bool,
    pub faulted: bool,
    pub table: Seq<Seq<u64>>,
    pub scratch: Seq<u64>,
}

pub open spec fn init_x86_state_arb(
    s: Seq<Seq<u64>>,
    nrows: nat,
    rax0: u64,
    r8_0: u64,
    r9_0: u64,
    r10_0: u64,
    cf0: bool,
    scratch0: Seq<u64>,
) -> X86State {
    X86State {
        rip: 0nat,
        rax: rax0,
        rdx: nrows as u64,
        r8: r8_0,
        r9: r9_0,
        r10: r10_0,
        rsp: 0int,
        cf: cf0,
        halted: false,
        faulted: false,
        table: s,
        scratch: scratch0,
    }
}

pub open spec fn init_x86_state(s: Seq<Seq<u64>>, nrows: nat) -> X86State {
    init_x86_state_arb(
        s,
        nrows,
        0u64,
        0u64,
        0u64,
        0u64,
        false,
        Seq::new(MAX_NODES as nat, |_i: int| 0u64),
    )
}

pub open spec fn x86_fault(st: X86State) -> X86State {
    X86State { faulted: true, ..st }
}

pub open spec fn spec_sign_ext_i32(raw: u32) -> int {
    if raw < 0x8000_0000u32 {
        raw as int
    } else {
        (raw as int) - 0x1_0000_0000int
    }
}

pub open spec fn spec_sign_ext_i32_u64(raw: u32) -> u64 {
    if raw < 0x8000_0000u32 {
        raw as u64
    } else {
        (0xFFFF_FFFF_0000_0000u64 + raw as u64) as u64
    }
}

pub open spec fn spec_sign_ext_i8(raw: u8) -> int {
    if raw < 0x80u8 {
        raw as int
    } else {
        (raw as int) - 0x100int
    }
}

pub open spec fn spec_sign_ext_i8_u64(raw: u8) -> u64 {
    if raw < 0x80u8 {
        raw as u64
    } else {
        (0xFFFF_FFFF_FFFF_FF00u64 + raw as u64) as u64
    }
}

pub open spec fn spec_u64_mod(x: int) -> int {
    x % 0x1_0000_0000_0000_0000int
}

pub open spec fn spec_signed_i64(x: u64) -> int {
    if x < 0x8000_0000_0000_0000u64 {
        x as int
    } else {
        (x as int) - 0x1_0000_0000_0000_0000int
    }
}

pub open spec fn spec_add_cf(a: u64, b: u64) -> bool {
    (a as int) + (b as int) >= 0x1_0000_0000_0000_0000int
}

pub open spec fn spec_imul_cf(a: u64, b: u64) -> bool {
    let prod = spec_signed_i64(a) * spec_signed_i64(b);
    !(-0x8000_0000_0000_0000int <= prod && prod < 0x8000_0000_0000_0000int)
}

/// Decodes and executes a single raw x86-64 instruction at `code[st.rip..]`.
/// Any unrecognized encoding, out-of-bounds memory access, unaligned access,
/// or out-of-bounds branch target transitions to `faulted = true`.
#[verifier::opaque]
pub open spec fn spec_step_x86(code: Seq<u8>, st: X86State) -> X86State {
    if st.halted || st.faulted {
        st
    } else {
        let p = st.rip as int;
        if p >= code.len() {
            x86_fault(st)
        } else {
            let b0 = code[p];
            if b0 == 0x0Fu8 {
                if p + 2 <= code.len() && code[p + 1] == 0x0Bu8 {
                    X86State { rip: p as nat, halted: true, ..st }
                } else if p + 6 <= code.len() && code[p + 1] == 0x83u8 {
                    let next_ip = p + 6;
                    let tgt = next_ip + spec_sign_ext_i32(spec_read_u32_le(code, p + 2));
                    if !st.cf {
                        if 0 <= tgt < code.len() {
                            X86State { rip: tgt as nat, ..st }
                        } else {
                            x86_fault(st)
                        }
                    } else {
                        X86State { rip: next_ip as nat, ..st }
                    }
                } else {
                    x86_fault(st)
                }
            } else if b0 == 0xE9u8 {
                if p + 5 <= code.len() {
                    let next_ip = p + 5;
                    let tgt = next_ip + spec_sign_ext_i32(spec_read_u32_le(code, p + 1));
                    if 0 <= tgt < code.len() {
                        X86State { rip: tgt as nat, ..st }
                    } else {
                        x86_fault(st)
                    }
                } else {
                    x86_fault(st)
                }
            } else if b0 == 0x48u8 {
                if p + 1 >= code.len() {
                    x86_fault(st)
                } else {
                    let op = code[p + 1];
                    if op == 0x81u8 && p + 7 <= code.len() {
                        let modrm = code[p + 2];
                        let raw = spec_read_u32_le(code, p + 3);
                        let imm = spec_sign_ext_i32(raw);
                        let imm_u = spec_sign_ext_i32_u64(raw) as int;
                        if modrm == 0xECu8 {
                            X86State {
                                rip: (p + 7) as nat,
                                rsp: st.rsp - imm,
                                cf: spec_u64_mod(st.rsp) < imm_u,
                                ..st
                            }
                        } else if modrm == 0xC4u8 {
                            X86State {
                                rip: (p + 7) as nat,
                                rsp: st.rsp + imm,
                                cf: spec_u64_mod(st.rsp) + imm_u >= 0x1_0000_0000_0000_0000int,
                                ..st
                            }
                        } else {
                            x86_fault(st)
                        }
                    } else if op == 0xB8u8 && p + 10 <= code.len() {
                        let imm = spec_read_u64_le(code, p + 2);
                        X86State { rip: (p + 10) as nat, rax: imm, ..st }
                    } else if op == 0x89u8 && p + 8 <= code.len()
                        && code[p + 2] == 0x84u8 && code[p + 3] == 0x24u8
                    {
                        let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                        let off = st.rsp + disp;
                        if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                            && st.scratch.len() == MAX_NODES
                        {
                            let slot = (off + FRAME_BYTES) / 8;
                            X86State {
                                rip: (p + 8) as nat,
                                scratch: st.scratch.update(slot, st.rax),
                                ..st
                            }
                        } else {
                            x86_fault(st)
                        }
                    } else if op == 0x8Bu8 && p + 8 <= code.len()
                        && code[p + 2] == 0x84u8 && code[p + 3] == 0x24u8
                    {
                        let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                        let off = st.rsp + disp;
                        if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                            && st.scratch.len() == MAX_NODES
                        {
                            let slot = (off + FRAME_BYTES) / 8;
                            X86State {
                                rip: (p + 8) as nat,
                                rax: st.scratch[slot],
                                ..st
                            }
                        } else {
                            x86_fault(st)
                        }
                    } else {
                        x86_fault(st)
                    }
                }
            } else if b0 == 0x49u8 {
                if p + 3 <= code.len() && code[p + 1] == 0x89u8 && code[p + 2] == 0xD1u8 {
                    X86State { rip: (p + 3) as nat, r9: st.rdx, ..st }
                } else if p + 4 <= code.len() && code[p + 1] == 0x83u8 && code[p + 2] == 0xC0u8 {
                    let imm = spec_sign_ext_i8_u64(code[p + 3]);
                    X86State {
                        rip: (p + 4) as nat,
                        r8: u64_add(st.r8, imm),
                        cf: spec_add_cf(st.r8, imm),
                        ..st
                    }
                } else if p + 4 <= code.len()
                    && code[p + 1] == 0x0Fu8 && code[p + 2] == 0xAFu8 && code[p + 3] == 0xC2u8
                {
                    X86State {
                        rip: (p + 4) as nat,
                        rax: u64_mul(st.rax, st.r10),
                        cf: spec_imul_cf(st.rax, st.r10),
                        ..st
                    }
                } else {
                    x86_fault(st)
                }
            } else if b0 == 0x4Au8 {
                if p + 8 <= code.len() && code[p + 2] == 0x84u8 && code[p + 3] == 0x01u8 {
                    let op = code[p + 1];
                    let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                    let r8i = st.r8 as int;
                    if (op == 0x8Bu8 || op == 0x89u8)
                        && disp % 512 == 0
                        && 0 <= disp / 512 < MAX_COLS
                        && r8i % 8 == 0
                        && 0 <= r8i / 8 < MAX_ROWS
                        && st.table.len() == MAX_COLS
                        && st.table[disp / 512].len() == MAX_ROWS
                    {
                        let col = disp / 512;
                        let row = r8i / 8;
                        if op == 0x8Bu8 {
                            X86State {
                                rip: (p + 8) as nat,
                                rax: st.table[col][row],
                                ..st
                            }
                        } else {
                            let new_col = st.table[col].update(row, st.rax);
                            X86State {
                                rip: (p + 8) as nat,
                                table: st.table.update(col, new_col),
                                ..st
                            }
                        }
                    } else {
                        x86_fault(st)
                    }
                } else {
                    x86_fault(st)
                }
            } else if b0 == 0x4Cu8 {
                if p + 8 <= code.len()
                    && code[p + 1] == 0x8Bu8 && code[p + 2] == 0x94u8 && code[p + 3] == 0x24u8
                {
                    let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                    let off = st.rsp + disp;
                    if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                        && st.scratch.len() == MAX_NODES
                    {
                        let slot = (off + FRAME_BYTES) / 8;
                        X86State {
                            rip: (p + 8) as nat,
                            r10: st.scratch[slot],
                            ..st
                        }
                    } else {
                        x86_fault(st)
                    }
                } else if p + 3 <= code.len() && code[p + 2] == 0xD0u8 {
                    let op = code[p + 1];
                    if op == 0x01u8 {
                        X86State { rip: (p + 3) as nat, rax: u64_add(st.rax, st.r10), cf: spec_add_cf(st.rax, st.r10), ..st }
                    } else if op == 0x29u8 {
                        X86State { rip: (p + 3) as nat, rax: u64_sub(st.rax, st.r10), cf: st.rax < st.r10, ..st }
                    } else if op == 0x31u8 {
                        X86State { rip: (p + 3) as nat, rax: u64_xor(st.rax, st.r10), cf: false, ..st }
                    } else if op == 0x21u8 {
                        X86State { rip: (p + 3) as nat, rax: u64_and(st.rax, st.r10), cf: false, ..st }
                    } else if op == 0x09u8 {
                        X86State { rip: (p + 3) as nat, rax: u64_or(st.rax, st.r10), cf: false, ..st }
                    } else {
                        x86_fault(st)
                    }
                } else {
                    x86_fault(st)
                }
            } else if b0 == 0x4Du8 {
                if p + 3 <= code.len() {
                    let op = code[p + 1];
                    let modrm = code[p + 2];
                    if op == 0x01u8 && modrm == 0xC9u8 {
                        X86State { rip: (p + 3) as nat, r9: u64_add(st.r9, st.r9), cf: spec_add_cf(st.r9, st.r9), ..st }
                    } else if op == 0x31u8 && modrm == 0xC0u8 {
                        X86State { rip: (p + 3) as nat, r8: u64_xor(st.r8, st.r8), cf: false, ..st }
                    } else if op == 0x39u8 && modrm == 0xC8u8 {
                        X86State { rip: (p + 3) as nat, cf: st.r8 < st.r9, ..st }
                    } else {
                        x86_fault(st)
                    }
                } else {
                    x86_fault(st)
                }
            } else {
                x86_fault(st)
            }
        }
    }
}

pub open spec fn spec_exec_x86(code: Seq<u8>, st: X86State, steps: nat) -> X86State
    decreases steps,
{
    if steps == 0 {
        st
    } else {
        spec_exec_x86(code, spec_step_x86(code, st), (steps - 1) as nat)
    }
}

pub proof fn lemma_exec_add(code: Seq<u8>, st: X86State, s1: nat, s2: nat)
    ensures
        spec_exec_x86(code, st, s1 + s2)
            == spec_exec_x86(code, spec_exec_x86(code, st, s1), s2),
    decreases s1,
{
    if s1 > 0 {
        lemma_exec_add(code, spec_step_x86(code, st), (s1 - 1) as nat, s2);
    }
}

proof fn lemma_exec_step(code: Seq<u8>, st: X86State, k: nat)
    requires k > 0,
    ensures spec_exec_x86(code, st, k) == spec_exec_x86(code, spec_step_x86(code, st), (k - 1) as nat),
{
}

// ============================================================================
// Section 3: Flat Spec Instruction Encodings & Opaque Block Lowering
// ============================================================================

pub open spec fn insn_sub_rsp_256() -> Seq<u8> {
    seq![0x48u8, 0x81u8, 0xECu8, 0x00u8, 0x01u8, 0x00u8, 0x00u8]
}

pub open spec fn insn_mov_r9_rdx() -> Seq<u8> {
    seq![0x49u8, 0x89u8, 0xD1u8]
}

pub open spec fn insn_add_r9_r9() -> Seq<u8> {
    seq![0x4Du8, 0x01u8, 0xC9u8]
}

pub open spec fn insn_xor_r8_r8() -> Seq<u8> {
    seq![0x4Du8, 0x31u8, 0xC0u8]
}

pub open spec fn insn_cmp_r8_r9() -> Seq<u8> {
    seq![0x4Du8, 0x39u8, 0xC8u8]
}

pub open spec fn insn_jae_rel32(rel: u32) -> Seq<u8> {
    seq![0x0Fu8, 0x83u8, u32_b0(rel), u32_b1(rel), u32_b2(rel), u32_b3(rel)]
}

pub open spec fn insn_movabs_rax(v: u64) -> Seq<u8> {
    seq![
        0x48u8, 0xB8u8,
        u64_b0(v), u64_b1(v), u64_b2(v), u64_b3(v),
        u64_b4(v), u64_b5(v), u64_b6(v), u64_b7(v),
    ]
}

pub open spec fn insn_load_col(col: nat) -> Seq<u8> {
    let d = (col * 512) as u32;
    seq![0x4Au8, 0x8Bu8, 0x84u8, 0x01u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_store_col(col: nat) -> Seq<u8> {
    let d = (col * 512) as u32;
    seq![0x4Au8, 0x89u8, 0x84u8, 0x01u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_store_slot(slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![0x48u8, 0x89u8, 0x84u8, 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_load_rax_slot(slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![0x48u8, 0x8Bu8, 0x84u8, 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_load_r10_slot(slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![0x4Cu8, 0x8Bu8, 0x94u8, 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_alu_bin(op_byte: u8) -> Seq<u8> {
    seq![0x4Cu8, op_byte, 0xD0u8]
}

pub open spec fn insn_imul_rax_r10() -> Seq<u8> {
    seq![0x49u8, 0x0Fu8, 0xAFu8, 0xC2u8]
}

pub open spec fn insn_add_r8_8() -> Seq<u8> {
    seq![0x49u8, 0x83u8, 0xC0u8, 0x08u8]
}

pub open spec fn insn_jmp_rel32(rel: u32) -> Seq<u8> {
    seq![0xE9u8, u32_b0(rel), u32_b1(rel), u32_b2(rel), u32_b3(rel)]
}

pub open spec fn insn_add_rsp_256() -> Seq<u8> {
    seq![0x48u8, 0x81u8, 0xC4u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8]
}

pub open spec fn insn_ud2() -> Seq<u8> {
    seq![0x0Fu8, 0x0Bu8]
}

pub open spec fn spec_prologue() -> Seq<u8> {
    seq![
        0x48u8, 0x81u8, 0xECu8, 0x00u8, 0x01u8, 0x00u8, 0x00u8,
        0x49u8, 0x89u8, 0xD1u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x31u8, 0xC0u8,
    ]
}

pub open spec fn spec_emit_node(node: ExprNode, slot: nat) -> Seq<u8> {
    match node {
        ExprNode::Const(v) => insn_movabs_rax(v) + insn_store_slot(slot),
        ExprNode::ReadCol(c) => insn_load_col(c as nat) + insn_store_slot(slot),
        ExprNode::Add(a, b) => insn_load_rax_slot(a as nat) + insn_load_r10_slot(b as nat)
            + insn_alu_bin(0x01u8) + insn_store_slot(slot),
        ExprNode::Sub(a, b) => insn_load_rax_slot(a as nat) + insn_load_r10_slot(b as nat)
            + insn_alu_bin(0x29u8) + insn_store_slot(slot),
        ExprNode::Mul(a, b) => insn_load_rax_slot(a as nat) + insn_load_r10_slot(b as nat)
            + insn_imul_rax_r10() + insn_store_slot(slot),
        ExprNode::Xor(a, b) => insn_load_rax_slot(a as nat) + insn_load_r10_slot(b as nat)
            + insn_alu_bin(0x31u8) + insn_store_slot(slot),
        ExprNode::And(a, b) => insn_load_rax_slot(a as nat) + insn_load_r10_slot(b as nat)
            + insn_alu_bin(0x21u8) + insn_store_slot(slot),
        ExprNode::Or(a, b) => insn_load_rax_slot(a as nat) + insn_load_r10_slot(b as nat)
            + insn_alu_bin(0x09u8) + insn_store_slot(slot),
    }
}

pub open spec fn spec_node_insns(node: ExprNode) -> nat {
    match node {
        ExprNode::Const(_) => 2nat,
        ExprNode::ReadCol(_) => 2nat,
        _ => 4nat,
    }
}

pub open spec fn spec_emit_nodes(nodes: Seq<ExprNode>, k: int) -> Seq<u8>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        spec_emit_nodes(nodes, k - 1) + spec_emit_node(nodes[k - 1], (k - 1) as nat)
    }
}

pub open spec fn spec_nodes_insns(nodes: Seq<ExprNode>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0nat
    } else {
        spec_nodes_insns(nodes, k - 1) + spec_node_insns(nodes[k - 1])
    }
}

pub open spec fn spec_node_offset(nodes: Seq<ExprNode>, k: int) -> int {
    BODY_START + spec_emit_nodes(nodes, k).len()
}

pub open spec fn spec_store_out_pos(b: BlockIr) -> int {
    spec_node_offset(b.nodes_spec(), b.node_count_spec())
}

pub open spec fn spec_latch_pos(b: BlockIr) -> int {
    spec_store_out_pos(b) + STORE_OUT_LEN
}

pub open spec fn spec_epilogue_pos(b: BlockIr) -> int {
    spec_latch_pos(b) + LATCH_LEN
}

pub open spec fn spec_jae_rel(b: BlockIr) -> u32 {
    (spec_epilogue_pos(b) - BODY_START) as u32
}

pub open spec fn spec_jmp_rel(b: BlockIr) -> u32 {
    (0x1_0000_0000int + LOOP_HDR_POS - spec_epilogue_pos(b)) as u32
}

#[verifier::opaque]
pub open spec fn spec_emit_block(b: BlockIr) -> Seq<u8> {
    spec_prologue()
        + insn_cmp_r8_r9()
        + insn_jae_rel32(spec_jae_rel(b))
        + spec_emit_nodes(b.nodes_spec(), b.node_count_spec())
        + insn_store_col(b.write_col_spec() as nat)
        + insn_add_r8_8()
        + insn_jmp_rel32(spec_jmp_rel(b))
        + insn_add_rsp_256()
        + insn_ud2()
}

pub open spec fn spec_block_insn_count(b: BlockIr) -> nat {
    13nat + spec_nodes_insns(b.nodes_spec(), b.node_count_spec())
}

pub open spec fn spec_block_steps(b: BlockIr, nrows: nat) -> nat {
    10nat + nrows * (5nat + spec_nodes_insns(b.nodes_spec(), b.node_count_spec()))
}

// ============================================================================
// Section 3b: Layout Bounds & Clean `matches_at` Slice Lemmas
// ============================================================================

proof fn lemma_emit_node_bounds(node: ExprNode, slot: nat)
    ensures
        16 <= spec_emit_node(node, slot).len() <= 28,
        spec_node_insns(node) <= 4,
{
    match node {
        ExprNode::Const(_) => {},
        ExprNode::ReadCol(_) => {},
        ExprNode::Add(_, _) => {},
        ExprNode::Sub(_, _) => {},
        ExprNode::Mul(_, _) => {},
        ExprNode::Xor(_, _) => {},
        ExprNode::And(_, _) => {},
        ExprNode::Or(_, _) => {},
    }
}

proof fn lemma_emit_nodes_bounds(nodes: Seq<ExprNode>, k: int)
    requires 0 <= k <= nodes.len(),
    ensures
        spec_emit_nodes(nodes, k).len() <= k * 28,
        spec_nodes_insns(nodes, k) <= (k * 4) as nat,
    decreases k,
{
    if k > 0 {
        lemma_emit_nodes_bounds(nodes, k - 1);
        lemma_emit_node_bounds(nodes[k - 1], (k - 1) as nat);
    }
}

proof fn lemma_nodes_insns_mono(nodes: Seq<ExprNode>, j: int, k: int)
    requires 0 <= j <= k <= nodes.len(),
    ensures spec_nodes_insns(nodes, j) <= spec_nodes_insns(nodes, k),
    decreases k,
{
    if j < k {
        lemma_nodes_insns_mono(nodes, j, k - 1);
    }
}

proof fn lemma_emit_nodes_matches_node(nodes: Seq<ExprNode>, i: int, k: int)
    requires
        0 <= i < k <= nodes.len(),
    ensures
        matches_at(
            spec_emit_nodes(nodes, k),
            spec_emit_nodes(nodes, i).len() as int,
            spec_emit_node(nodes[i], i as nat),
        ),
    decreases k,
{
    let prev = spec_emit_nodes(nodes, k - 1);
    let last = spec_emit_node(nodes[k - 1], (k - 1) as nat);
    let cur = spec_emit_nodes(nodes, k);
    assert(cur == prev + last);
    if i == k - 1 {
        assert forall|m: int| 0 <= m < last.len() implies cur[prev.len() + m] == last[m] by {};
    } else {
        lemma_emit_nodes_matches_node(nodes, i, k - 1);
        let off = spec_emit_nodes(nodes, i).len() as int;
        let pat = spec_emit_node(nodes[i], i as nat);
        assert forall|m: int| 0 <= m < pat.len() implies cur[off + m] == pat[m] by {
            assert(prev[off + m] == pat[m]);
        };
    }
}

proof fn lemma_emit_nodes_len_mono(nodes: Seq<ExprNode>, j: int, k: int)
    requires 0 <= j <= k <= nodes.len(),
    ensures spec_emit_nodes(nodes, j).len() <= spec_emit_nodes(nodes, k).len(),
    decreases k,
{
    if j < k {
        lemma_emit_nodes_len_mono(nodes, j, k - 1);
    }
}

proof fn lemma_prologue_matches_sub(code: Seq<u8>)
    requires
        matches_at(code, 0, spec_prologue()),
    ensures
        matches_at(code, 0, insn_sub_rsp_256()),
        matches_at(code, 7, insn_mov_r9_rdx()),
        matches_at(code, 10, insn_add_r9_r9()),
        matches_at(code, 13, insn_add_r9_r9()),
        matches_at(code, 16, insn_add_r9_r9()),
        matches_at(code, 19, insn_xor_r8_r8()),
{
    let q0 = insn_sub_rsp_256();
    let q1 = q0 + insn_mov_r9_rdx();
    let q2 = q1 + insn_add_r9_r9();
    let q3 = q2 + insn_add_r9_r9();
    let q4 = q3 + insn_add_r9_r9();
    let p0 = q4 + insn_xor_r8_r8();
    assert(p0 == spec_prologue());
    lemma_matches_at_concat(code, 0, q4, insn_xor_r8_r8());
    lemma_matches_at_concat(code, 0, q3, insn_add_r9_r9());
    lemma_matches_at_concat(code, 0, q2, insn_add_r9_r9());
    lemma_matches_at_concat(code, 0, q1, insn_add_r9_r9());
    lemma_matches_at_concat(code, 0, q0, insn_mov_r9_rdx());
}

proof fn lemma_emit_block_layout(b: BlockIr)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
    ensures ({
        let code = spec_emit_block(b);
        let stp = spec_store_out_pos(b);
        let lp = spec_latch_pos(b);
        let ep = spec_epilogue_pos(b);
        &&& code.len() == ep + EPILOGUE_LEN
        &&& BODY_START < stp
        &&& ep + EPILOGUE_LEN <= MAX_EMITTED_BYTES
        &&& code.len() <= validator::MAX_BLOCK_BYTES
        &&& spec_block_insn_count(b) <= validator::MAX_BLOCK_INSNS
        &&& matches_at(code, 0, spec_prologue())
        &&& matches_at(code, 0, insn_sub_rsp_256())
        &&& matches_at(code, 7, insn_mov_r9_rdx())
        &&& matches_at(code, 10, insn_add_r9_r9())
        &&& matches_at(code, 13, insn_add_r9_r9())
        &&& matches_at(code, 16, insn_add_r9_r9())
        &&& matches_at(code, 19, insn_xor_r8_r8())
        &&& matches_at(code, 22, insn_cmp_r8_r9())
        &&& matches_at(code, 25, insn_jae_rel32(spec_jae_rel(b)))
        &&& matches_at(code, BODY_START, spec_emit_nodes(b.nodes_spec(), b.node_count_spec()))
        &&& matches_at(code, stp, insn_store_col(b.write_col_spec() as nat))
        &&& matches_at(code, lp, insn_add_r8_8())
        &&& matches_at(code, lp + 4, insn_jmp_rel32(spec_jmp_rel(b)))
        &&& matches_at(code, ep, insn_add_rsp_256())
        &&& matches_at(code, ep + 7, insn_ud2())
    }),
{
    reveal(spec_emit_block);
    lemma_emit_nodes_bounds(b.nodes_spec(), b.node_count_spec());
    lemma_emit_node_bounds(b.nodes_spec()[0], 0nat);
    lemma_emit_nodes_len_mono(b.nodes_spec(), 1, b.node_count_spec());

    let p0 = spec_prologue();
    let p1 = insn_cmp_r8_r9();
    let p2 = insn_jae_rel32(spec_jae_rel(b));
    let p3 = spec_emit_nodes(b.nodes_spec(), b.node_count_spec());
    let p4 = insn_store_col(b.write_col_spec() as nat);
    let p5 = insn_add_r8_8();
    let p6 = insn_jmp_rel32(spec_jmp_rel(b));
    let p7 = insn_add_rsp_256();
    let p8 = insn_ud2();

    let s1 = p0 + p1;
    let s2 = s1 + p2;
    let s3 = s2 + p3;
    let s4 = s3 + p4;
    let s5 = s4 + p5;
    let s6 = s5 + p6;
    let s7 = s6 + p7;
    let code = s7 + p8;
    assert(code == spec_emit_block(b));
    assert(matches_at(code, 0, code));

    lemma_matches_at_concat(code, 0, s7, p8);
    lemma_matches_at_concat(code, 0, s6, p7);
    lemma_matches_at_concat(code, 0, s5, p6);
    lemma_matches_at_concat(code, 0, s4, p5);
    lemma_matches_at_concat(code, 0, s3, p4);
    lemma_matches_at_concat(code, 0, s2, p3);
    lemma_matches_at_concat(code, 0, s1, p2);
    lemma_matches_at_concat(code, 0, p0, p1);

    lemma_prologue_matches_sub(code);
}

proof fn lemma_emit_block_node_slice(b: BlockIr, i: int)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        0 <= i < b.node_count_spec(),
    ensures ({
        let code = spec_emit_block(b);
        let p0 = spec_node_offset(b.nodes_spec(), i);
        let p1 = spec_node_offset(b.nodes_spec(), i + 1);
        &&& code.len() <= validator::MAX_BLOCK_BYTES
        &&& BODY_START <= p0 < p1 <= spec_store_out_pos(b)
        &&& p1 < code.len()
        &&& matches_at(code, p0, spec_emit_node(b.nodes_spec()[i], i as nat))
    }),
{
    lemma_emit_block_layout(b);
    lemma_emit_node_bounds(b.nodes_spec()[i], i as nat);
    lemma_emit_nodes_matches_node(b.nodes_spec(), i, b.node_count_spec());
    lemma_emit_nodes_len_mono(b.nodes_spec(), i + 1, b.node_count_spec());
    lemma_matches_at_trans(
        spec_emit_block(b),
        BODY_START,
        spec_emit_nodes(b.nodes_spec(), b.node_count_spec()),
        spec_emit_nodes(b.nodes_spec(), i).len() as int,
        spec_emit_node(b.nodes_spec()[i], i as nat),
    );
}

// ============================================================================
// Section 4: Validator Admission Proof (Per-Insn Decode + Whole Stream)
// ============================================================================

proof fn lemma_modrm_reg_tail(bytes: Seq<u8>, mp: int, modrm: u8)
    requires
        0 <= mp < bytes.len(),
        bytes[mp] == modrm,
        ((modrm >> 6u8) & 3u8) == 3u8,
    ensures
        validator::spec_decode_modrm_tail(bytes, mp) == Some(1int),
{
}

proof fn lemma_modrm_sib_disp32_tail(bytes: Seq<u8>, mp: int, modrm: u8)
    requires
        0 <= mp,
        mp + 6 <= bytes.len(),
        bytes[mp] == modrm,
        ((modrm >> 6u8) & 3u8) == 2u8,
        (modrm & 7u8) == 4u8,
    ensures
        validator::spec_decode_modrm_tail(bytes, mp) == Some(6int),
{
}

proof fn lemma_decode_sub_rsp_256(code: Seq<u8>, pos: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_sub_rsp_256()),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((7int, false, false, None)),
{
    let pat = insn_sub_rsp_256();
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0xECu8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    lemma_modrm_reg_tail(code, pos + 2, 0xECu8);
}

proof fn lemma_decode_add_rsp_256(code: Seq<u8>, pos: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_add_rsp_256()),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((7int, false, false, None)),
{
    let pat = insn_add_rsp_256();
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0xC4u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    lemma_modrm_reg_tail(code, pos + 2, 0xC4u8);
}

proof fn lemma_decode_reg3(code: Seq<u8>, pos: int, b0: u8, b1: u8, b2: u8)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![b0, b1, b2]),
        0x40u8 <= b0 <= 0x4Fu8,
        b1 == 0x01u8 || b1 == 0x09u8 || b1 == 0x21u8 || b1 == 0x29u8
            || b1 == 0x31u8 || b1 == 0x39u8 || b1 == 0x89u8,
        ((b2 >> 6u8) & 3u8) == 3u8,
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((3int, false, false, None)),
{
    let pat = seq![b0, b1, b2];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    lemma_modrm_reg_tail(code, pos + 2, b2);
}

proof fn lemma_decode_movabs_rax(code: Seq<u8>, pos: int, v: u64)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_movabs_rax(v)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((10int, false, false, None)),
{
    let pat = insn_movabs_rax(v);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
}

proof fn lemma_decode_mem8(code: Seq<u8>, pos: int, rex: u8, op: u8, modrm: u8, sib: u8, d: u32)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![rex, op, modrm, sib, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]),
        0x40u8 <= rex <= 0x4Fu8,
        op == 0x89u8 || op == 0x8Bu8,
        ((modrm >> 6u8) & 3u8) == 2u8,
        (modrm & 7u8) == 4u8,
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    let pat = seq![rex, op, modrm, sib, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    lemma_modrm_sib_disp32_tail(code, pos + 2, modrm);
}

proof fn lemma_decode_imul(code: Seq<u8>, pos: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_imul_rax_r10()),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    let pat = insn_imul_rax_r10();
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    assert(((0xC2u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    lemma_modrm_reg_tail(code, pos + 3, 0xC2u8);
}

proof fn lemma_decode_add_r8_8(code: Seq<u8>, pos: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_add_r8_8()),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    let pat = insn_add_r8_8();
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    assert(((0xC0u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    lemma_modrm_reg_tail(code, pos + 2, 0xC0u8);
}

proof fn lemma_decode_jae_rel32(code: Seq<u8>, pos: int, tgt: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        0 <= pos,
        pos + 6 < tgt < code.len(),
        tgt - (pos + 6) < 0x8000_0000int,
        matches_at(code, pos, insn_jae_rel32((tgt - (pos + 6)) as u32)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((6int, false, false, Some(tgt))),
{
    let rel = (tgt - (pos + 6)) as u32;
    let pat = insn_jae_rel32(rel);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]
        && code[pos + 4] == pat[4] && code[pos + 5] == pat[5]);
    lemma_read_u32_le_bytes(code, pos + 2, rel);
}

proof fn lemma_decode_jmp_rel32(code: Seq<u8>, pos: int, tgt: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        0 <= tgt < pos + 5 <= code.len(),
        (pos + 5) - tgt <= 0x8000_0000int,
        matches_at(code, pos, insn_jmp_rel32((0x1_0000_0000int + tgt - (pos + 5)) as u32)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((5int, false, false, Some(tgt))),
{
    let rel = (0x1_0000_0000int + tgt - (pos + 5)) as u32;
    let pat = insn_jmp_rel32(rel);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]
        && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]
        && code[pos + 4] == pat[4]);
    lemma_read_u32_le_bytes(code, pos + 1, rel);
}

proof fn lemma_decode_ud2(code: Seq<u8>, pos: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        0 <= pos,
        pos + 2 == code.len(),
        matches_at(code, pos, insn_ud2()),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((2int, true, false, None)),
{
    let pat = insn_ud2();
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
}

proof fn lemma_stream_step_plain(code: Seq<u8>, pos: int, len: int, max_rem: int, target: int)
    requires
        0 <= pos,
        len > 0,
        pos + len < code.len(),
        max_rem >= 1,
        validator::spec_decode_one_insn(code, pos) == Some((len, false, false, None)),
    ensures
        validator::spec_stream_valid(code, pos + len, max_rem - 1)
            ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + len)
            ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + len)
            ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + len, target)
            ==> validator::spec_stream_is_start(code, pos, target),
{
}

proof fn lemma_decode_bin_alu_chain(
    code: Seq<u8>,
    pos: int,
    a: nat,
    b: nat,
    op_byte: u8,
    slot: nat,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        a < MAX_NODES,
        b < MAX_NODES,
        slot < MAX_NODES,
        op_byte == 0x01u8 || op_byte == 0x29u8 || op_byte == 0x31u8 || op_byte == 0x21u8 || op_byte == 0x09u8,
        matches_at(
            code,
            pos,
            insn_load_rax_slot(a) + insn_load_r10_slot(b) + insn_alu_bin(op_byte) + insn_store_slot(slot),
        ),
        pos + 27 < code.len(),
        max_rem >= 4,
    ensures
        validator::spec_stream_valid(code, pos + 27, max_rem - 4)
            ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + 27)
            ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + 27)
            ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + 27, target)
            ==> validator::spec_stream_is_start(code, pos, target),
{
    assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8) by (bit_vector);
    assert(((0x94u8 >> 6u8) & 3u8) == 2u8 && (0x94u8 & 7u8) == 4u8) by (bit_vector);
    assert(((0xD0u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    let s1 = insn_load_rax_slot(a) + insn_load_r10_slot(b);
    let s2 = s1 + insn_alu_bin(op_byte);
    lemma_matches_at_concat(code, pos, s2, insn_store_slot(slot));
    lemma_matches_at_concat(code, pos, s1, insn_alu_bin(op_byte));
    lemma_matches_at_concat(code, pos, insn_load_rax_slot(a), insn_load_r10_slot(b));
    lemma_decode_mem8(code, pos, 0x48u8, 0x8Bu8, 0x84u8, 0x24u8, (a * 8) as u32);
    lemma_decode_mem8(code, pos + 8, 0x4Cu8, 0x8Bu8, 0x94u8, 0x24u8, (b * 8) as u32);
    lemma_decode_reg3(code, pos + 16, 0x4Cu8, op_byte, 0xD0u8);
    lemma_decode_mem8(code, pos + 19, 0x48u8, 0x89u8, 0x84u8, 0x24u8, (slot * 8) as u32);
    lemma_stream_step_plain(code, pos + 19, 8, max_rem - 3, target);
    lemma_stream_step_plain(code, pos + 16, 3, max_rem - 2, target);
    lemma_stream_step_plain(code, pos + 8, 8, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, 8, max_rem, target);
}

proof fn lemma_decode_const_chain(
    code: Seq<u8>,
    pos: int,
    v: u64,
    slot: nat,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        slot < MAX_NODES,
        matches_at(code, pos, insn_movabs_rax(v) + insn_store_slot(slot)),
        pos + 18 < code.len(),
        max_rem >= 2,
    ensures
        validator::spec_stream_valid(code, pos + 18, max_rem - 2)
            ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + 18)
            ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + 18)
            ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + 18, target)
            ==> validator::spec_stream_is_start(code, pos, target),
{
    assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8) by (bit_vector);
    lemma_matches_at_concat(code, pos, insn_movabs_rax(v), insn_store_slot(slot));
    lemma_decode_movabs_rax(code, pos, v);
    lemma_decode_mem8(code, pos + 10, 0x48u8, 0x89u8, 0x84u8, 0x24u8, (slot * 8) as u32);
    lemma_stream_step_plain(code, pos + 10, 8, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, 10, max_rem, target);
}

proof fn lemma_decode_readcol_chain(
    code: Seq<u8>,
    pos: int,
    c: nat,
    slot: nat,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        slot < MAX_NODES,
        matches_at(code, pos, insn_load_col(c) + insn_store_slot(slot)),
        pos + 16 < code.len(),
        max_rem >= 2,
    ensures
        validator::spec_stream_valid(code, pos + 16, max_rem - 2)
            ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + 16)
            ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + 16)
            ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + 16, target)
            ==> validator::spec_stream_is_start(code, pos, target),
{
    assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8) by (bit_vector);
    lemma_matches_at_concat(code, pos, insn_load_col(c), insn_store_slot(slot));
    lemma_decode_mem8(code, pos, 0x4Au8, 0x8Bu8, 0x84u8, 0x01u8, (c * 512) as u32);
    lemma_decode_mem8(code, pos + 8, 0x48u8, 0x89u8, 0x84u8, 0x24u8, (slot * 8) as u32);
    lemma_stream_step_plain(code, pos + 8, 8, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, 8, max_rem, target);
}

proof fn lemma_decode_mul_chain(
    code: Seq<u8>,
    pos: int,
    a: nat,
    b: nat,
    slot: nat,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        a < MAX_NODES,
        b < MAX_NODES,
        slot < MAX_NODES,
        matches_at(
            code,
            pos,
            insn_load_rax_slot(a) + insn_load_r10_slot(b) + insn_imul_rax_r10() + insn_store_slot(slot),
        ),
        pos + 28 < code.len(),
        max_rem >= 4,
    ensures
        validator::spec_stream_valid(code, pos + 28, max_rem - 4)
            ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + 28)
            ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + 28)
            ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + 28, target)
            ==> validator::spec_stream_is_start(code, pos, target),
{
    assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8) by (bit_vector);
    assert(((0x94u8 >> 6u8) & 3u8) == 2u8 && (0x94u8 & 7u8) == 4u8) by (bit_vector);
    let s1 = insn_load_rax_slot(a) + insn_load_r10_slot(b);
    let s2 = s1 + insn_imul_rax_r10();
    lemma_matches_at_concat(code, pos, s2, insn_store_slot(slot));
    lemma_matches_at_concat(code, pos, s1, insn_imul_rax_r10());
    lemma_matches_at_concat(code, pos, insn_load_rax_slot(a), insn_load_r10_slot(b));
    lemma_decode_mem8(code, pos, 0x48u8, 0x8Bu8, 0x84u8, 0x24u8, (a * 8) as u32);
    lemma_decode_mem8(code, pos + 8, 0x4Cu8, 0x8Bu8, 0x94u8, 0x24u8, (b * 8) as u32);
    lemma_decode_imul(code, pos + 16);
    lemma_decode_mem8(code, pos + 20, 0x48u8, 0x89u8, 0x84u8, 0x24u8, (slot * 8) as u32);
    lemma_stream_step_plain(code, pos + 20, 8, max_rem - 3, target);
    lemma_stream_step_plain(code, pos + 16, 4, max_rem - 2, target);
    lemma_stream_step_plain(code, pos + 8, 8, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, 8, max_rem, target);
}

proof fn lemma_decode_one_node_chain(
    code: Seq<u8>,
    pos: int,
    node: ExprNode,
    slot: nat,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        slot < MAX_NODES,
        match node {
            ExprNode::Add(a, b)
            | ExprNode::Sub(a, b)
            | ExprNode::Mul(a, b)
            | ExprNode::Xor(a, b)
            | ExprNode::And(a, b)
            | ExprNode::Or(a, b) => (a as int) < MAX_NODES && (b as int) < MAX_NODES,
            _ => true,
        },
        matches_at(code, pos, spec_emit_node(node, slot)),
        pos + spec_emit_node(node, slot).len() < code.len(),
        max_rem >= spec_node_insns(node) as int,
    ensures ({
        let next = pos + spec_emit_node(node, slot).len();
        let cnt = spec_node_insns(node) as int;
        &&& (validator::spec_stream_valid(code, next, max_rem - cnt)
            ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, next)
            ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, next)
            ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, next, target)
            ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match node {
        ExprNode::Const(v) => {
            lemma_decode_const_chain(code, pos, v, slot, max_rem, target);
        },
        ExprNode::ReadCol(c) => {
            lemma_decode_readcol_chain(code, pos, c as nat, slot, max_rem, target);
        },
        ExprNode::Mul(a, b) => {
            lemma_decode_mul_chain(code, pos, a as nat, b as nat, slot, max_rem, target);
        },
        ExprNode::Add(a, b) => {
            lemma_decode_bin_alu_chain(code, pos, a as nat, b as nat, 0x01u8, slot, max_rem, target);
        },
        ExprNode::Sub(a, b) => {
            lemma_decode_bin_alu_chain(code, pos, a as nat, b as nat, 0x29u8, slot, max_rem, target);
        },
        ExprNode::Xor(a, b) => {
            lemma_decode_bin_alu_chain(code, pos, a as nat, b as nat, 0x31u8, slot, max_rem, target);
        },
        ExprNode::And(a, b) => {
            lemma_decode_bin_alu_chain(code, pos, a as nat, b as nat, 0x21u8, slot, max_rem, target);
        },
        ExprNode::Or(a, b) => {
            lemma_decode_bin_alu_chain(code, pos, a as nat, b as nat, 0x09u8, slot, max_rem, target);
        },
    }
}

proof fn lemma_decode_nodes_suffix(b: BlockIr, k: int, max_rem_end: int, target: int)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        0 <= k <= b.node_count_spec(),
        max_rem_end >= 0,
    ensures ({
        let code = spec_emit_block(b);
        let p = spec_node_offset(b.nodes_spec(), k);
        let stp = spec_store_out_pos(b);
        let rem_insns = (spec_nodes_insns(b.nodes_spec(), b.node_count_spec())
            - spec_nodes_insns(b.nodes_spec(), k)) as int;
        &&& (validator::spec_stream_valid(code, stp, max_rem_end)
            ==> validator::spec_stream_valid(code, p, max_rem_end + rem_insns))
        &&& (validator::spec_stream_branches_aligned(code, stp)
            ==> validator::spec_stream_branches_aligned(code, p))
        &&& (!validator::spec_stream_uses_avx2(code, stp)
            ==> !validator::spec_stream_uses_avx2(code, p))
        &&& (validator::spec_stream_is_start(code, stp, target)
            ==> validator::spec_stream_is_start(code, p, target))
    }),
    decreases b.node_count_spec() - k,
{
    if k < b.node_count_spec() {
        lemma_decode_nodes_suffix(b, k + 1, max_rem_end, target);
        lemma_emit_block_node_slice(b, k);
        lemma_nodes_insns_mono(b.nodes_spec(), k + 1, b.node_count_spec());
        let code = spec_emit_block(b);
        let p = spec_node_offset(b.nodes_spec(), k);
        let rem_insns = (spec_nodes_insns(b.nodes_spec(), b.node_count_spec())
            - spec_nodes_insns(b.nodes_spec(), k)) as int;
        assert(block_ir::node_wf_at(b.nodes_spec()[k], k, b.read_mask_spec()));
        lemma_decode_one_node_chain(code, p, b.nodes_spec()[k], k as nat, max_rem_end + rem_insns, target);
    }
}

/// Proves that EVERY emitted `BlockIr` byte stream passes `validator`'s complete
/// closed-CFG Ring-3 allowlist (`spec_stream_valid`, `spec_stream_branches_aligned`,
/// `!spec_stream_uses_avx2`).
proof fn lemma_admit_walk_prologue(code: Seq<u8>, ep: int, max_rem_body: int)
    requires
        BODY_START < ep < code.len(),
        code.len() <= validator::MAX_BLOCK_BYTES,
        max_rem_body >= 1,
        validator::spec_decode_one_insn(code, 0) == Some((7int, false, false, None)),
        validator::spec_decode_one_insn(code, 7) == Some((3int, false, false, None)),
        validator::spec_decode_one_insn(code, 10) == Some((3int, false, false, None)),
        validator::spec_decode_one_insn(code, 13) == Some((3int, false, false, None)),
        validator::spec_decode_one_insn(code, 16) == Some((3int, false, false, None)),
        validator::spec_decode_one_insn(code, 19) == Some((3int, false, false, None)),
        validator::spec_decode_one_insn(code, 22) == Some((3int, false, false, None)),
        validator::spec_decode_one_insn(code, 25) == Some((6int, false, false, Some(ep))),
        validator::spec_stream_is_start(code, BODY_START, ep),
        validator::spec_stream_valid(code, BODY_START, max_rem_body),
        validator::spec_stream_branches_aligned(code, BODY_START),
        !validator::spec_stream_uses_avx2(code, BODY_START),
    ensures
        validator::spec_stream_is_start(code, 0, ep),
        validator::spec_stream_valid(code, 0, max_rem_body + 8),
        validator::spec_stream_branches_aligned(code, 0),
        !validator::spec_stream_uses_avx2(code, 0),
{
    assert(validator::spec_stream_is_start(code, 25, ep));
    lemma_stream_step_plain(code, 22, 3, max_rem_body + 2, ep);
    lemma_stream_step_plain(code, 19, 3, max_rem_body + 3, ep);
    lemma_stream_step_plain(code, 16, 3, max_rem_body + 4, ep);
    lemma_stream_step_plain(code, 13, 3, max_rem_body + 5, ep);
    lemma_stream_step_plain(code, 10, 3, max_rem_body + 6, ep);
    lemma_stream_step_plain(code, 7, 3, max_rem_body + 7, ep);
    lemma_stream_step_plain(code, 0, 7, max_rem_body + 8, ep);
    assert(validator::spec_stream_is_start(code, 0, ep));
    assert(validator::spec_stream_valid(code, 25, max_rem_body + 1));
    assert(validator::spec_stream_branches_aligned(code, 25));
    assert(!validator::spec_stream_uses_avx2(code, 25));
}

proof fn lemma_admit_tail_and_epilogue(code: Seq<u8>, stp: int, lp: int, ep: int, max_rem_end: int)
    requires
        BODY_START < stp,
        lp == stp + 8,
        ep == lp + 9,
        code.len() == ep + 9,
        max_rem_end >= 5,
        validator::spec_stream_is_start(code, 0, LOOP_HDR_POS),
        validator::spec_decode_one_insn(code, stp) == Some((8int, false, false, None)),
        validator::spec_decode_one_insn(code, lp) == Some((4int, false, false, None)),
        validator::spec_decode_one_insn(code, lp + 4) == Some((5int, false, false, Some(LOOP_HDR_POS))),
        validator::spec_decode_one_insn(code, ep) == Some((7int, false, false, None)),
        validator::spec_decode_one_insn(code, ep + 7) == Some((2int, true, false, None)),
    ensures
        validator::spec_stream_is_start(code, stp, ep),
        validator::spec_stream_valid(code, stp, max_rem_end),
        validator::spec_stream_branches_aligned(code, stp),
        !validator::spec_stream_uses_avx2(code, stp),
{
    assert(validator::spec_stream_is_start(code, ep, ep));
    assert(validator::spec_stream_is_start(code, lp + 4, ep));
    lemma_stream_step_plain(code, lp, 4, max_rem_end - 1, ep);
    lemma_stream_step_plain(code, stp, 8, max_rem_end, ep);

    assert(validator::spec_stream_valid(code, ep + 7, max_rem_end - 4));
    assert(validator::spec_stream_valid(code, ep, max_rem_end - 3));
    assert(validator::spec_stream_valid(code, lp + 4, max_rem_end - 2));

    assert(validator::spec_stream_branches_aligned(code, ep + 9));
    assert(validator::spec_stream_branches_aligned(code, ep + 7));
    assert(validator::spec_stream_branches_aligned(code, ep));
    assert(validator::spec_stream_branches_aligned(code, lp + 4));

    assert(!validator::spec_stream_uses_avx2(code, ep + 9));
    assert(!validator::spec_stream_uses_avx2(code, ep + 7));
    assert(!validator::spec_stream_uses_avx2(code, ep));
    assert(!validator::spec_stream_uses_avx2(code, lp + 4));
}

pub proof fn lemma_spec_emit_validator_admitted(b: BlockIr)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
    ensures ({
        let code = spec_emit_block(b);
        &&& 0 < code.len() <= MAX_EMITTED_BYTES
        &&& code.len() <= validator::MAX_BLOCK_BYTES
        &&& spec_block_insn_count(b) <= validator::MAX_BLOCK_INSNS
        &&& validator::spec_stream_valid(code, 0, validator::MAX_BLOCK_INSNS as int)
        &&& validator::spec_stream_branches_aligned(code, 0)
        &&& !validator::spec_stream_uses_avx2(code, 0)
    }),
{
    lemma_emit_block_layout(b);
    let code = spec_emit_block(b);
    let stp = spec_store_out_pos(b);
    let lp = spec_latch_pos(b);
    let ep = spec_epilogue_pos(b);
    let n_insns = spec_nodes_insns(b.nodes_spec(), b.node_count_spec()) as int;

    assert(((0xD1u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(((0xC9u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(((0xC0u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(((0xC8u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8) by (bit_vector);

    lemma_decode_sub_rsp_256(code, 0);
    lemma_decode_reg3(code, 7, 0x49u8, 0x89u8, 0xD1u8);
    lemma_decode_reg3(code, 10, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, 13, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, 16, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, 19, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_decode_reg3(code, 22, 0x4Du8, 0x39u8, 0xC8u8);
    lemma_decode_jae_rel32(code, 25, ep);

    lemma_decode_mem8(code, stp, 0x4Au8, 0x89u8, 0x84u8, 0x01u8, (b.write_col_spec() as nat * 512) as u32);
    lemma_decode_add_r8_8(code, lp);
    lemma_decode_jmp_rel32(code, lp + 4, LOOP_HDR_POS);
    lemma_decode_add_rsp_256(code, ep);
    lemma_decode_ud2(code, ep + 7);

    assert(validator::spec_stream_is_start(code, 22, 22));
    assert(validator::spec_stream_is_start(code, 19, 22));
    assert(validator::spec_stream_is_start(code, 16, 22));
    assert(validator::spec_stream_is_start(code, 13, 22));
    assert(validator::spec_stream_is_start(code, 10, 22));
    assert(validator::spec_stream_is_start(code, 7, 22));
    assert(validator::spec_stream_is_start(code, 0, 22));

    let max_rem_end: int = (validator::MAX_BLOCK_INSNS as int) - 8 - n_insns;
    assert(max_rem_end >= 5);
    lemma_admit_tail_and_epilogue(code, stp, lp, ep, max_rem_end);
    lemma_decode_nodes_suffix(b, 0, max_rem_end, ep);
    assert(spec_node_offset(b.nodes_spec(), 0) == BODY_START);
    lemma_admit_walk_prologue(code, ep, max_rem_end + n_insns);
}

// ============================================================================
// Section 5: Byte-Level Machine-Code Semantic Refinement Proof
// (Modular Per-Instruction Step Lemmas -> Zero Z3 Unfolding Overhead)
// ============================================================================

proof fn lemma_step_sub_rsp_256(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_sub_rsp_256()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 7, rsp: st.rsp - 256, cf: spec_u64_mod(st.rsp) < 256int, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_sub_rsp_256();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]
        && code[p + 3] == pat[3] && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6]);
    assert(u32_b0(256u32) == 0x00u8 && u32_b1(256u32) == 0x01u8
        && u32_b2(256u32) == 0x00u8 && u32_b3(256u32) == 0x00u8) by (bit_vector);
    lemma_read_u32_le_bytes(code, p + 3, 256u32);
}

proof fn lemma_step_add_rsp_256(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_add_rsp_256()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 7, rsp: st.rsp + 256, cf: spec_u64_mod(st.rsp) + 256int >= 0x1_0000_0000_0000_0000int, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_add_rsp_256();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]
        && code[p + 3] == pat[3] && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6]);
    assert(u32_b0(256u32) == 0x00u8 && u32_b1(256u32) == 0x01u8
        && u32_b2(256u32) == 0x00u8 && u32_b3(256u32) == 0x00u8) by (bit_vector);
    lemma_read_u32_le_bytes(code, p + 3, 256u32);
}

proof fn lemma_step_mov_r9_rdx(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_mov_r9_rdx()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 3, r9: st.rdx, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_mov_r9_rdx();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
}

proof fn lemma_step_add_r9_r9(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_add_r9_r9()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 3, r9: u64_add(st.r9, st.r9), cf: spec_add_cf(st.r9, st.r9), ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_add_r9_r9();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
}

proof fn lemma_step_xor_r8_r8(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_xor_r8_r8()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 3, r8: 0u64, cf: false, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_xor_r8_r8();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
    block_ir::lemma_bool_xor_self(st.r8);
}

proof fn lemma_step_cmp_r8_r9(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_cmp_r8_r9()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 3, cf: st.r8 < st.r9, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_cmp_r8_r9();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
}

proof fn lemma_step_jae_not_taken(code: Seq<u8>, st: X86State, rel: u32)
    requires
        !st.halted && !st.faulted && st.cf,
        matches_at(code, st.rip as int, insn_jae_rel32(rel)),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 6, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_jae_rel32(rel);
    assert(code[p] == pat[0] && code[p + 1] == pat[1]);
}

proof fn lemma_step_jae_taken(code: Seq<u8>, st: X86State, tgt: int)
    requires
        !st.halted && !st.faulted && !st.cf,
        st.rip as int + 6 < tgt < code.len(),
        tgt - (st.rip as int + 6) < 0x8000_0000int,
        matches_at(code, st.rip as int, insn_jae_rel32((tgt - (st.rip as int + 6)) as u32)),
    ensures
        spec_step_x86(code, st) == (X86State { rip: tgt as nat, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let rel = (tgt - (p + 6)) as u32;
    let pat = insn_jae_rel32(rel);
    assert(code[p] == pat[0] && code[p + 1] == pat[1]
        && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5]);
    lemma_read_u32_le_bytes(code, p + 2, rel);
}

proof fn lemma_step_movabs_rax(code: Seq<u8>, st: X86State, v: u64)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_movabs_rax(v)),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 10, rax: v, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_movabs_rax(v);
    assert(code[p] == pat[0] && code[p + 1] == pat[1]
        && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5]
        && code[p + 6] == pat[6] && code[p + 7] == pat[7]
        && code[p + 8] == pat[8] && code[p + 9] == pat[9]);
    lemma_read_u64_le_bytes(code, p + 2, v);
}

proof fn lemma_step_load_col(code: Seq<u8>, st: X86State, col: nat, row: int)
    requires
        !st.halted && !st.faulted,
        col < MAX_COLS,
        0 <= row < MAX_ROWS,
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        st.table[col as int].len() == MAX_ROWS,
        matches_at(code, st.rip as int, insn_load_col(col)),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 8, rax: st.table[col as int][row], ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_load_col(col);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (col * 512) as u32);
}

proof fn lemma_step_store_col(code: Seq<u8>, st: X86State, col: nat, row: int)
    requires
        !st.halted && !st.faulted,
        col < MAX_COLS,
        0 <= row < MAX_ROWS,
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        st.table[col as int].len() == MAX_ROWS,
        matches_at(code, st.rip as int, insn_store_col(col)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 8,
            table: st.table.update(col as int, st.table[col as int].update(row, st.rax)),
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_store_col(col);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (col * 512) as u32);
}

proof fn lemma_step_store_slot(code: Seq<u8>, st: X86State, slot: nat)
    requires
        slot < MAX_NODES,
        !st.halted && !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_store_slot(slot)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 8,
            scratch: st.scratch.update(slot as int, st.rax),
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_store_slot(slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (slot * 8) as u32);
}

proof fn lemma_step_load_rax_slot(code: Seq<u8>, st: X86State, slot: nat)
    requires
        slot < MAX_NODES,
        !st.halted && !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_load_rax_slot(slot)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 8,
            rax: st.scratch[slot as int],
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_load_rax_slot(slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (slot * 8) as u32);
}

proof fn lemma_step_load_r10_slot(code: Seq<u8>, st: X86State, slot: nat)
    requires
        slot < MAX_NODES,
        !st.halted && !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_load_r10_slot(slot)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 8,
            r10: st.scratch[slot as int],
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_load_r10_slot(slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (slot * 8) as u32);
}

proof fn lemma_step_imul(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_imul_rax_r10()),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 4,
            rax: u64_mul(st.rax, st.r10),
            cf: spec_imul_cf(st.rax, st.r10),
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_imul_rax_r10();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
}

proof fn lemma_step_alu_bin(code: Seq<u8>, st: X86State, op_byte: u8)
    requires
        !st.halted && !st.faulted,
        op_byte == 0x01u8 || op_byte == 0x29u8 || op_byte == 0x31u8 || op_byte == 0x21u8 || op_byte == 0x09u8,
        matches_at(code, st.rip as int, insn_alu_bin(op_byte)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 3,
            rax: if op_byte == 0x01u8 { u64_add(st.rax, st.r10) }
                 else if op_byte == 0x29u8 { u64_sub(st.rax, st.r10) }
                 else if op_byte == 0x31u8 { u64_xor(st.rax, st.r10) }
                 else if op_byte == 0x21u8 { u64_and(st.rax, st.r10) }
                 else { u64_or(st.rax, st.r10) },
            cf: if op_byte == 0x01u8 { spec_add_cf(st.rax, st.r10) }
                else if op_byte == 0x29u8 { st.rax < st.r10 }
                else { false },
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_alu_bin(op_byte);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
}

proof fn lemma_step_add_r8_8(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_add_r8_8()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 4, r8: u64_add(st.r8, 8u64), cf: spec_add_cf(st.r8, 8u64), ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_add_r8_8();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
}

proof fn lemma_step_jmp_rel32(code: Seq<u8>, st: X86State, tgt: int)
    requires
        !st.halted && !st.faulted,
        0 <= tgt < st.rip as int + 5 <= code.len(),
        (st.rip as int + 5) - tgt <= 0x8000_0000int,
        matches_at(code, st.rip as int, insn_jmp_rel32((0x1_0000_0000int + tgt - (st.rip as int + 5)) as u32)),
    ensures
        spec_step_x86(code, st) == (X86State { rip: tgt as nat, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let rel = (0x1_0000_0000int + tgt - (p + 5)) as u32;
    let pat = insn_jmp_rel32(rel);
    assert(code[p] == pat[0] && code[p + 1] == pat[1]
        && code[p + 2] == pat[2] && code[p + 3] == pat[3] && code[p + 4] == pat[4]);
    lemma_read_u32_le_bytes(code, p + 1, rel);
    assert(rel >= 0x8000_0000u32);
    assert((p + 5) + spec_sign_ext_i32(rel) == tgt);
}

proof fn lemma_step_ud2(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_ud2()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip, halted: true, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_ud2();
    assert(code[p] == pat[0] && code[p + 1] == pat[1]);
}

proof fn lemma_step_prologue(b: BlockIr, st0: X86State, nrows: nat)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        nrows <= MAX_ROWS,
        st0.rip == 0,
        st0.rdx == nrows as u64,
        st0.rsp == 0,
        !st0.halted,
        !st0.faulted,
    ensures ({
        let code = spec_emit_block(b);
        let st6 = spec_exec_x86(code, st0, 6nat);
        &&& st6.rip == LOOP_HDR_POS as nat
        &&& st6.r8 == 0u64
        &&& st6.r9 == (nrows * 8) as u64
        &&& st6.rsp == -FRAME_BYTES
        &&& !st6.halted
        &&& !st6.faulted
        &&& st6.table == st0.table
        &&& st6.scratch == st0.scratch
    }),
{
    lemma_emit_block_layout(b);
    let code = spec_emit_block(b);

    lemma_exec_step(code, st0, 6nat);
    lemma_step_sub_rsp_256(code, st0);
    let st1 = spec_step_x86(code, st0);

    lemma_exec_step(code, st1, 5nat);
    lemma_step_mov_r9_rdx(code, st1);
    let st2 = spec_step_x86(code, st1);

    lemma_exec_step(code, st2, 4nat);
    lemma_step_add_r9_r9(code, st2);
    let st3 = spec_step_x86(code, st2);
    assert(u64_add(nrows as u64, nrows as u64) == (nrows * 2) as u64) by (nonlinear_arith)
        requires nrows <= MAX_ROWS;

    lemma_exec_step(code, st3, 3nat);
    lemma_step_add_r9_r9(code, st3);
    let st4 = spec_step_x86(code, st3);
    assert(u64_add((nrows * 2) as u64, (nrows * 2) as u64) == (nrows * 4) as u64) by (nonlinear_arith)
        requires nrows <= MAX_ROWS;

    lemma_exec_step(code, st4, 2nat);
    lemma_step_add_r9_r9(code, st4);
    let st5 = spec_step_x86(code, st4);
    assert(u64_add((nrows * 4) as u64, (nrows * 4) as u64) == (nrows * 8) as u64) by (nonlinear_arith)
        requires nrows <= MAX_ROWS;

    lemma_exec_step(code, st5, 1nat);
    lemma_step_xor_r8_r8(code, st5);
    let st6 = spec_step_x86(code, st5);
    assert(spec_exec_x86(code, st6, 0nat) == st6);
}

proof fn lemma_step_bin_alu_node(
    code: Seq<u8>,
    st: X86State,
    a: nat,
    b_idx: nat,
    op_byte: u8,
    slot: nat,
)
    requires
        a < MAX_NODES,
        b_idx < MAX_NODES,
        slot < MAX_NODES,
        op_byte == 0x01u8 || op_byte == 0x29u8 || op_byte == 0x31u8 || op_byte == 0x21u8 || op_byte == 0x09u8,
        st.rsp == -FRAME_BYTES,
        !st.halted && !st.faulted,
        st.scratch.len() == MAX_NODES,
        matches_at(
            code,
            st.rip as int,
            insn_load_rax_slot(a) + insn_load_r10_slot(b_idx) + insn_alu_bin(op_byte) + insn_store_slot(slot),
        ),
    ensures ({
        let st4 = spec_exec_x86(code, st, 4nat);
        let lhs = st.scratch[a as int];
        let rhs = st.scratch[b_idx as int];
        let val = if op_byte == 0x01u8 { u64_add(lhs, rhs) }
                  else if op_byte == 0x29u8 { u64_sub(lhs, rhs) }
                  else if op_byte == 0x31u8 { u64_xor(lhs, rhs) }
                  else if op_byte == 0x21u8 { u64_and(lhs, rhs) }
                  else { u64_or(lhs, rhs) };
        &&& st4.rip == st.rip + 27
        &&& st4.rax == val
        &&& st4.r8 == st.r8
        &&& st4.r9 == st.r9
        &&& st4.rsp == -FRAME_BYTES
        &&& !st4.halted
        &&& !st4.faulted
        &&& st4.table == st.table
        &&& st4.scratch == st.scratch.update(slot as int, val)
    }),
{
    let p = st.rip as int;
    let s1 = insn_load_rax_slot(a) + insn_load_r10_slot(b_idx);
    let s2 = s1 + insn_alu_bin(op_byte);
    lemma_matches_at_concat(code, p, s2, insn_store_slot(slot));
    lemma_matches_at_concat(code, p, s1, insn_alu_bin(op_byte));
    lemma_matches_at_concat(code, p, insn_load_rax_slot(a), insn_load_r10_slot(b_idx));

    lemma_exec_step(code, st, 4nat);
    lemma_step_load_rax_slot(code, st, a);
    let st1 = spec_step_x86(code, st);

    lemma_exec_step(code, st1, 3nat);
    lemma_step_load_r10_slot(code, st1, b_idx);
    let st2 = spec_step_x86(code, st1);

    lemma_exec_step(code, st2, 2nat);
    lemma_step_alu_bin(code, st2, op_byte);
    let st3 = spec_step_x86(code, st2);

    lemma_exec_step(code, st3, 1nat);
    lemma_step_store_slot(code, st3, slot);
}

proof fn lemma_step_const_node(
    code: Seq<u8>,
    st: X86State,
    v: u64,
    slot: nat,
)
    requires
        slot < MAX_NODES,
        !st.halted,
        !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_movabs_rax(v) + insn_store_slot(slot)),
    ensures ({
        let st_next = spec_exec_x86(code, st, 2nat);
        &&& st_next.rip as int == st.rip as int + 18
        &&& st_next.rax == v
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.rsp == -FRAME_BYTES
        &&& !st_next.halted
        &&& !st_next.faulted
        &&& st_next.table == st.table
        &&& st_next.scratch == st.scratch.update(slot as int, v)
    }),
{
    lemma_matches_at_concat(code, st.rip as int, insn_movabs_rax(v), insn_store_slot(slot));
    lemma_exec_step(code, st, 2nat);
    lemma_step_movabs_rax(code, st, v);
    let st1 = spec_step_x86(code, st);
    lemma_exec_step(code, st1, 1nat);
    lemma_step_store_slot(code, st1, slot);
}

proof fn lemma_step_readcol_node(
    code: Seq<u8>,
    st: X86State,
    c: nat,
    row: int,
    slot: nat,
)
    requires
        c < MAX_COLS,
        slot < MAX_NODES,
        !st.halted,
        !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        st.table.len() == MAX_COLS,
        0 <= row < st.table[c as int].len(),
        st.table[c as int].len() == MAX_ROWS,
        st.r8 == (row * 8) as u64,
        matches_at(code, st.rip as int, insn_load_col(c) + insn_store_slot(slot)),
    ensures ({
        let st_next = spec_exec_x86(code, st, 2nat);
        let val = st.table[c as int][row];
        &&& st_next.rip as int == st.rip as int + 16
        &&& st_next.rax == val
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.rsp == -FRAME_BYTES
        &&& !st_next.halted
        &&& !st_next.faulted
        &&& st_next.table == st.table
        &&& st_next.scratch == st.scratch.update(slot as int, val)
    }),
{
    lemma_matches_at_concat(code, st.rip as int, insn_load_col(c), insn_store_slot(slot));
    lemma_exec_step(code, st, 2nat);
    lemma_step_load_col(code, st, c, row);
    let st1 = spec_step_x86(code, st);
    lemma_exec_step(code, st1, 1nat);
    lemma_step_store_slot(code, st1, slot);
}

proof fn lemma_step_mul_node(
    code: Seq<u8>,
    st: X86State,
    a: nat,
    b_idx: nat,
    slot: nat,
)
    requires
        a < MAX_NODES,
        b_idx < MAX_NODES,
        slot < MAX_NODES,
        !st.halted,
        !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(
            code,
            st.rip as int,
            insn_load_rax_slot(a) + insn_load_r10_slot(b_idx) + insn_imul_rax_r10() + insn_store_slot(slot),
        ),
    ensures ({
        let st_next = spec_exec_x86(code, st, 4nat);
        let val = u64_mul(st.scratch[a as int], st.scratch[b_idx as int]);
        &&& st_next.rip as int == st.rip as int + 28
        &&& st_next.rax == val
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.rsp == -FRAME_BYTES
        &&& !st_next.halted
        &&& !st_next.faulted
        &&& st_next.table == st.table
        &&& st_next.scratch == st.scratch.update(slot as int, val)
    }),
{
    let p = st.rip as int;
    let s1 = insn_load_rax_slot(a) + insn_load_r10_slot(b_idx);
    let s2 = s1 + insn_imul_rax_r10();
    lemma_matches_at_concat(code, p, s2, insn_store_slot(slot));
    lemma_matches_at_concat(code, p, s1, insn_imul_rax_r10());
    lemma_matches_at_concat(code, p, insn_load_rax_slot(a), insn_load_r10_slot(b_idx));

    lemma_exec_step(code, st, 4nat);
    lemma_step_load_rax_slot(code, st, a);
    let st1 = spec_step_x86(code, st);

    lemma_exec_step(code, st1, 3nat);
    lemma_step_load_r10_slot(code, st1, b_idx);
    let st2 = spec_step_x86(code, st1);

    lemma_exec_step(code, st2, 2nat);
    lemma_step_imul(code, st2);
    let st3 = spec_step_x86(code, st2);

    lemma_exec_step(code, st3, 1nat);
    lemma_step_store_slot(code, st3, slot);
}

pub open spec fn spec_eval_node_local(
    node: ExprNode,
    table: Seq<Seq<u64>>,
    scratch: Seq<u64>,
    row: int,
) -> u64 {
    match node {
        ExprNode::Const(v) => v,
        ExprNode::ReadCol(c) => table[c as int][row],
        ExprNode::Add(a, b) => u64_add(scratch[a as int], scratch[b as int]),
        ExprNode::Sub(a, b) => u64_sub(scratch[a as int], scratch[b as int]),
        ExprNode::Mul(a, b) => u64_mul(scratch[a as int], scratch[b as int]),
        ExprNode::Xor(a, b) => u64_xor(scratch[a as int], scratch[b as int]),
        ExprNode::And(a, b) => u64_and(scratch[a as int], scratch[b as int]),
        ExprNode::Or(a, b) => u64_or(scratch[a as int], scratch[b as int]),
    }
}

proof fn lemma_step_node_exec(
    code: Seq<u8>,
    st: X86State,
    node: ExprNode,
    slot: nat,
    row: int,
)
    requires
        slot < MAX_NODES,
        !st.halted,
        !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        st.table.len() == MAX_COLS,
        0 <= row < MAX_ROWS,
        st.r8 == (row * 8) as u64,
        match node {
            ExprNode::Const(_) => true,
            ExprNode::ReadCol(c) => (c as int) < MAX_COLS && st.table[c as int].len() == MAX_ROWS,
            ExprNode::Add(a, b)
            | ExprNode::Sub(a, b)
            | ExprNode::Mul(a, b)
            | ExprNode::Xor(a, b)
            | ExprNode::And(a, b)
            | ExprNode::Or(a, b) => (a as int) < MAX_NODES && (b as int) < MAX_NODES,
        },
        matches_at(code, st.rip as int, spec_emit_node(node, slot)),
    ensures ({
        let st_next = spec_exec_x86(code, st, spec_node_insns(node));
        let val = spec_eval_node_local(node, st.table, st.scratch, row);
        &&& st_next.rip as int == st.rip as int + spec_emit_node(node, slot).len()
        &&& st_next.rax == val
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.rsp == -FRAME_BYTES
        &&& !st_next.halted
        &&& !st_next.faulted
        &&& st_next.table == st.table
        &&& st_next.scratch == st.scratch.update(slot as int, val)
    }),
{
    match node {
        ExprNode::Const(v) => {
            lemma_step_const_node(code, st, v, slot);
        },
        ExprNode::ReadCol(c) => {
            lemma_step_readcol_node(code, st, c as nat, row, slot);
        },
        ExprNode::Mul(a, b_idx) => {
            lemma_step_mul_node(code, st, a as nat, b_idx as nat, slot);
        },
        ExprNode::Add(a, b_idx) => {
            lemma_step_bin_alu_node(code, st, a as nat, b_idx as nat, 0x01u8, slot);
        },
        ExprNode::Sub(a, b_idx) => {
            lemma_step_bin_alu_node(code, st, a as nat, b_idx as nat, 0x29u8, slot);
        },
        ExprNode::Xor(a, b_idx) => {
            lemma_step_bin_alu_node(code, st, a as nat, b_idx as nat, 0x31u8, slot);
        },
        ExprNode::And(a, b_idx) => {
            lemma_step_bin_alu_node(code, st, a as nat, b_idx as nat, 0x21u8, slot);
        },
        ExprNode::Or(a, b_idx) => {
            lemma_step_bin_alu_node(code, st, a as nat, b_idx as nat, 0x09u8, slot);
        },
    }
}

proof fn lemma_step_one_node(
    b: BlockIr,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    nrows: nat,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(orig_s, nrows as int),
        table_wf(st.table, nrows as int),
        0 <= row < nrows as int,
        0 <= i < b.node_count_spec(),
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.rip as int == spec_node_offset(b.nodes_spec(), i),
        st.r8 == (row * 8) as u64,
        st.rsp == -FRAME_BYTES,
        !st.halted,
        !st.faulted,
        st.scratch.len() == MAX_NODES,
        forall|j: int| 0 <= j < i ==> st.scratch[j] == eval_node(b.nodes_spec(), j, orig_s, row),
    ensures ({
        let code = spec_emit_block(b);
        let st_next = spec_exec_x86(code, st, spec_node_insns(b.nodes_spec()[i]));
        let val = eval_node(b.nodes_spec(), i, orig_s, row);
        &&& st_next.rip as int == spec_node_offset(b.nodes_spec(), i + 1)
        &&& st_next.rax == val
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.rsp == -FRAME_BYTES
        &&& !st_next.halted
        &&& !st_next.faulted
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& forall|j: int| 0 <= j <= i ==> st_next.scratch[j] == eval_node(b.nodes_spec(), j, orig_s, row)
    }),
{
    lemma_emit_block_node_slice(b, i);
    let code = spec_emit_block(b);
    let nodes = b.nodes_spec();
    let node = nodes[i];
    assert(block_ir::node_wf_at(node, i, b.read_mask_spec()));
    lemma_step_node_exec(code, st, node, i as nat, row);
    let st_next = spec_exec_x86(code, st, spec_node_insns(node));
    let val = eval_node(nodes, i, orig_s, row);
    assert(spec_eval_node_local(node, st.table, st.scratch, row) == val);
    assert forall|j: int| 0 <= j <= i implies st_next.scratch[j] == eval_node(nodes, j, orig_s, row) by {
        if j < i {
            assert(st_next.scratch[j] == st.scratch[j]);
        }
    };
}

proof fn lemma_step_nodes_prefix(
    b: BlockIr,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    nrows: nat,
    row: int,
    k: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(orig_s, nrows as int),
        table_wf(st.table, nrows as int),
        0 <= row < nrows as int,
        0 <= k <= b.node_count_spec(),
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.rip as int == BODY_START,
        st.r8 == (row * 8) as u64,
        st.rsp == -FRAME_BYTES,
        !st.halted,
        !st.faulted,
        st.scratch.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block(b);
        let st_k = spec_exec_x86(code, st, spec_nodes_insns(b.nodes_spec(), k));
        &&& st_k.rip as int == spec_node_offset(b.nodes_spec(), k)
        &&& st_k.r8 == st.r8
        &&& st_k.r9 == st.r9
        &&& st_k.rsp == -FRAME_BYTES
        &&& !st_k.halted
        &&& !st_k.faulted
        &&& st_k.table == st.table
        &&& st_k.scratch.len() == MAX_NODES
        &&& forall|j: int| 0 <= j < k ==> st_k.scratch[j] == eval_node(b.nodes_spec(), j, orig_s, row)
        &&& (k > 0 ==> st_k.rax == eval_node(b.nodes_spec(), k - 1, orig_s, row))
    }),
    decreases k,
{
    if k > 0 {
        lemma_step_nodes_prefix(b, st, orig_s, nrows, row, k - 1);
        let code = spec_emit_block(b);
        let s1 = spec_nodes_insns(b.nodes_spec(), k - 1);
        let s2 = spec_node_insns(b.nodes_spec()[k - 1]);
        let st_prev = spec_exec_x86(code, st, s1);
        lemma_step_one_node(b, st_prev, orig_s, nrows, row, k - 1);
        lemma_exec_add(code, st, s1, s2);
    }
}

pub open spec fn partial_eval_table(b: BlockIr, orig_s: Seq<Seq<u64>>, done_rows: int) -> Seq<Seq<u64>> {
    eval_block(b, orig_s, done_rows)
}

proof fn lemma_step_one_row_iter(
    b: BlockIr,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    nrows: nat,
    row: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(orig_s, nrows as int),
        0 <= row < nrows as int,
        st.rip as int == LOOP_HDR_POS,
        st.r8 == (row * 8) as u64,
        st.r9 == (nrows * 8) as u64,
        st.rsp == -FRAME_BYTES,
        !st.halted,
        !st.faulted,
        st.scratch.len() == MAX_NODES,
        st.table =~= partial_eval_table(b, orig_s, row),
    ensures ({
        let code = spec_emit_block(b);
        let row_steps = 5nat + spec_nodes_insns(b.nodes_spec(), b.node_count_spec());
        let st_next = spec_exec_x86(code, st, row_steps);
        &&& st_next.rip as int == LOOP_HDR_POS
        &&& st_next.r8 == ((row + 1) * 8) as u64
        &&& st_next.r9 == (nrows * 8) as u64
        &&& st_next.rsp == -FRAME_BYTES
        &&& !st_next.halted
        &&& !st_next.faulted
        &&& st_next.scratch.len() == MAX_NODES
        &&& st_next.table =~= partial_eval_table(b, orig_s, row + 1)
    }),
{
    lemma_emit_block_layout(b);
    let code = spec_emit_block(b);
    let n_steps = spec_nodes_insns(b.nodes_spec(), b.node_count_spec());
    let wcol = b.write_col_spec() as int;

    // 1. Loop header: `cmp r8, r9` + `jae ep` (not taken)
    lemma_exec_step(code, st, 2nat);
    lemma_step_cmp_r8_r9(code, st);
    let st1 = spec_step_x86(code, st);

    lemma_exec_step(code, st1, 1nat);
    lemma_step_jae_not_taken(code, st1, spec_jae_rel(b));
    let st2 = spec_step_x86(code, st1);
    assert(spec_exec_x86(code, st, 2nat) == st2);

    // 2. All nodes read only columns in read_mask (never write_col) -> match orig_s
    assert(table_wf(st2.table, nrows as int));
    assert forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
        implies st2.table[c][row] == orig_s[c][row]
    by {
        assert(c != wcol);
        assert(st2.table[c][row] == eval_block_cell(b, orig_s, row, c, row));
    };

    lemma_step_nodes_prefix(b, st2, orig_s, nrows, row, b.node_count_spec());
    let st3 = spec_exec_x86(code, st2, n_steps);
    let root_val = eval_node(b.nodes_spec(), b.node_count_spec() - 1, orig_s, row);

    // 3. Store output column + latch (`add r8, 8` + `jmp LOOP_HDR_POS`)
    lemma_exec_step(code, st3, 3nat);
    lemma_step_store_col(code, st3, wcol as nat, row);
    let st4 = spec_step_x86(code, st3);

    let expected_tab = partial_eval_table(b, orig_s, row + 1);
    assert forall|c: int| 0 <= c < MAX_COLS implies st4.table[c] =~= expected_tab[c] by {
        assert forall|r: int| 0 <= r < MAX_ROWS implies st4.table[c][r] == expected_tab[c][r] by {
            if c == wcol && r == row {
                assert(st4.table[wcol][row] == root_val);
            } else {
                assert(st4.table[c][r] == st.table[c][r]);
                assert(st.table[c][r] == eval_block_cell(b, orig_s, row, c, r));
            }
        };
    };
    assert(st4.table =~= expected_tab);

    lemma_exec_step(code, st4, 2nat);
    lemma_step_add_r8_8(code, st4);
    let st5 = spec_step_x86(code, st4);
    assert(u64_add((row * 8) as u64, 8u64) == ((row + 1) * 8) as u64) by (nonlinear_arith)
        requires 0 <= row < MAX_ROWS;

    lemma_exec_step(code, st5, 1nat);
    lemma_step_jmp_rel32(code, st5, LOOP_HDR_POS);
    let st6 = spec_step_x86(code, st5);
    assert(spec_exec_x86(code, st3, 3nat) == st6);

    lemma_exec_add(code, st, 2nat, n_steps);
    lemma_exec_add(code, st, 2nat + n_steps, 3nat);
    assert((2nat + n_steps) + 3nat == 5nat + n_steps);
}

proof fn lemma_step_loop_rows(
    b: BlockIr,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    nrows: nat,
    done: nat,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(orig_s, nrows as int),
        done <= nrows,
        st.rip as int == LOOP_HDR_POS,
        st.r8 == 0u64,
        st.r9 == (nrows * 8) as u64,
        st.rsp == -FRAME_BYTES,
        !st.halted,
        !st.faulted,
        st.scratch.len() == MAX_NODES,
        st.table =~= orig_s,
    ensures ({
        let code = spec_emit_block(b);
        let row_steps = 5nat + spec_nodes_insns(b.nodes_spec(), b.node_count_spec());
        let st_d = spec_exec_x86(code, st, done * row_steps);
        &&& st_d.rip as int == LOOP_HDR_POS
        &&& st_d.r8 == (done * 8) as u64
        &&& st_d.r9 == (nrows * 8) as u64
        &&& st_d.rsp == -FRAME_BYTES
        &&& !st_d.halted
        &&& !st_d.faulted
        &&& st_d.scratch.len() == MAX_NODES
        &&& st_d.table =~= partial_eval_table(b, orig_s, done as int)
    }),
    decreases done,
{
    let code = spec_emit_block(b);
    let row_steps = 5nat + spec_nodes_insns(b.nodes_spec(), b.node_count_spec());
    if done == 0 {
        let p0 = partial_eval_table(b, orig_s, 0);
        assert forall|c: int| 0 <= c < MAX_COLS implies orig_s[c] =~= p0[c] by {
            assert forall|r: int| 0 <= r < MAX_ROWS implies orig_s[c][r] == p0[c][r] by {};
        };
        assert(st.table =~= p0);
    } else {
        let prev = (done - 1) as nat;
        lemma_step_loop_rows(b, st, orig_s, nrows, prev);
        let st_prev = spec_exec_x86(code, st, prev * row_steps);
        lemma_step_one_row_iter(b, st_prev, orig_s, nrows, prev as int);
        lemma_exec_add(code, st, prev * row_steps, row_steps);
        assert(prev * row_steps + row_steps == done * row_steps) by (nonlinear_arith)
            requires done == prev + 1;
    }
}

proof fn lemma_step_exit_and_epilogue(b: BlockIr, st: X86State, nrows: nat)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        nrows <= MAX_ROWS,
        st.rip as int == LOOP_HDR_POS,
        st.r8 == (nrows * 8) as u64,
        st.r9 == (nrows * 8) as u64,
        st.rsp == -FRAME_BYTES,
        !st.halted,
        !st.faulted,
    ensures ({
        let code = spec_emit_block(b);
        let fin = spec_exec_x86(code, st, 4nat);
        &&& fin.halted
        &&& !fin.faulted
        &&& fin.rip == code.len() - 2
        &&& fin.rsp == 0
        &&& fin.table == st.table
    }),
{
    lemma_emit_block_layout(b);
    let code = spec_emit_block(b);
    let ep = spec_epilogue_pos(b);

    lemma_exec_step(code, st, 4nat);
    lemma_step_cmp_r8_r9(code, st);
    let st1 = spec_step_x86(code, st);

    lemma_exec_step(code, st1, 3nat);
    lemma_step_jae_taken(code, st1, ep);
    let st2 = spec_step_x86(code, st1);

    lemma_exec_step(code, st2, 2nat);
    lemma_step_add_rsp_256(code, st2);
    let st3 = spec_step_x86(code, st2);

    lemma_exec_step(code, st3, 1nat);
    lemma_step_ud2(code, st3);
}

/// **Master Byte-Level Machine-Code Semantic Refinement Theorem (Arbitrary Initial Scratch & Regs):**
pub proof fn lemma_spec_emit_exec_refines_ir_arb(
    b: BlockIr,
    s: Seq<Seq<u64>>,
    nrows: nat,
    rax0: u64,
    r8_0: u64,
    r9_0: u64,
    r10_0: u64,
    cf0: bool,
    scratch0: Seq<u64>,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(s, nrows as int),
        scratch0.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block(b);
        let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, cf0, scratch0);
        let fin = spec_exec_x86(code, st0, spec_block_steps(b, nrows));
        &&& fin.halted
        &&& !fin.faulted
        &&& fin.rip == code.len() - 2
        &&& fin.rsp == 0
        &&& fin.table =~= eval_block(b, s, nrows as int)
    }),
{
    let code = spec_emit_block(b);
    let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, cf0, scratch0);
    let row_steps = 5nat + spec_nodes_insns(b.nodes_spec(), b.node_count_spec());

    lemma_step_prologue(b, st0, nrows);
    let st_hdr = spec_exec_x86(code, st0, 6nat);

    lemma_step_loop_rows(b, st_hdr, s, nrows, nrows);
    let st_done = spec_exec_x86(code, st_hdr, nrows * row_steps);

    lemma_step_exit_and_epilogue(b, st_done, nrows);
    lemma_exec_add(code, st0, 6nat, nrows * row_steps);
    lemma_exec_add(code, st0, 6nat + nrows * row_steps, 4nat);
    assert((6nat + nrows * row_steps) + 4nat == spec_block_steps(b, nrows));
}

pub proof fn lemma_spec_emit_exec_refines_ir(b: BlockIr, s: Seq<Seq<u64>>, nrows: nat)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(s, nrows as int),
    ensures ({
        let code = spec_emit_block(b);
        let fin = spec_exec_x86(code, init_x86_state(s, nrows), spec_block_steps(b, nrows));
        &&& fin.halted
        &&& !fin.faulted
        &&& fin.rip == code.len() - 2
        &&& fin.rsp == 0
        &&& fin.table =~= eval_block(b, s, nrows as int)
    }),
{
    lemma_spec_emit_exec_refines_ir_arb(
        b,
        s,
        nrows,
        0u64,
        0u64,
        0u64,
        0u64,
        false,
        Seq::new(MAX_NODES as nat, |_i: int| 0u64),
    );
}

// --- End-to-End Whole-Beat & Multi-Beat Machine-Code Composition ---

pub open spec fn spec_exec_emitted_block_table(b: BlockIr, s: Seq<Seq<u64>>, nrows: nat) -> Seq<Seq<u64>> {
    spec_exec_x86(spec_emit_block(b), init_x86_state(s, nrows), spec_block_steps(b, nrows)).table
}

pub open spec fn spec_exec_emitted_beat(blocks: Seq<BlockIr>, s: Seq<Seq<u64>>, nrows: nat) -> Seq<Seq<u64>>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        s
    } else {
        let prev = spec_exec_emitted_beat(blocks.drop_last(), s, nrows);
        spec_exec_emitted_block_table(blocks.last(), prev, nrows)
    }
}

pub open spec fn spec_exec_emitted_beat_n(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: nat,
    beats: nat,
) -> Seq<Seq<u64>>
    decreases beats,
{
    if beats == 0 {
        s
    } else {
        spec_exec_emitted_beat(blocks, spec_exec_emitted_beat_n(blocks, s, nrows, (beats - 1) as nat), nrows)
    }
}

pub proof fn lemma_eval_beat_emitted_equivalence(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: nat,
)
    requires
        table_wf(s, nrows as int),
        forall|i: int| 0 <= i < blocks.len() ==> block_args_wf(
            blocks[i].nodes_spec(),
            blocks[i].node_count_spec(),
            blocks[i].read_mask_spec(),
            blocks[i].write_col_spec(),
            blocks[i].cap_mask_spec(),
        ),
    ensures
        spec_exec_emitted_beat(blocks, s, nrows) =~= eval_beat(blocks, s, nrows as int),
        table_wf(spec_exec_emitted_beat(blocks, s, nrows), nrows as int),
    decreases blocks.len(),
{
    if blocks.len() > 0 {
        let prefix = blocks.drop_last();
        lemma_eval_beat_emitted_equivalence(prefix, s, nrows);
        let prev = spec_exec_emitted_beat(prefix, s, nrows);
        let last_b = blocks.last();
        assert(last_b == blocks[blocks.len() - 1]);
        lemma_spec_emit_exec_refines_ir(last_b, prev, nrows);
        assert(prev =~= eval_beat(prefix, s, nrows as int));
        assert(eval_block(last_b, prev, nrows as int) =~= eval_block(last_b, eval_beat(prefix, s, nrows as int), nrows as int));
    }
}

proof fn lemma_eval_beat_n_table_wf(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: nat,
    beats: nat,
)
    requires
        table_wf(s, nrows as int),
        forall|i: int| 0 <= i < blocks.len() ==> block_args_wf(
            blocks[i].nodes_spec(),
            blocks[i].node_count_spec(),
            blocks[i].read_mask_spec(),
            blocks[i].write_col_spec(),
            blocks[i].cap_mask_spec(),
        ),
    ensures
        table_wf(spec_exec_emitted_beat_n(blocks, s, nrows, beats), nrows as int),
    decreases beats,
{
    if beats > 0 {
        lemma_eval_beat_n_table_wf(blocks, s, nrows, (beats - 1) as nat);
        let prev = spec_exec_emitted_beat_n(blocks, s, nrows, (beats - 1) as nat);
        lemma_eval_beat_emitted_equivalence(blocks, prev, nrows);
    }
}

pub proof fn lemma_eval_beat_n_emitted_equivalence(
    blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: nat,
    beats: nat,
)
    requires
        table_wf(s, nrows as int),
        forall|i: int| 0 <= i < blocks.len() ==> block_args_wf(
            blocks[i].nodes_spec(),
            blocks[i].node_count_spec(),
            blocks[i].read_mask_spec(),
            blocks[i].write_col_spec(),
            blocks[i].cap_mask_spec(),
        ),
    ensures
        spec_exec_emitted_beat_n(blocks, s, nrows, beats) =~= eval_beat_n(blocks, s, nrows as int, beats),
    decreases beats,
{
    if beats > 0 {
        lemma_eval_beat_n_emitted_equivalence(blocks, s, nrows, (beats - 1) as nat);
        let prev = spec_exec_emitted_beat_n(blocks, s, nrows, (beats - 1) as nat);
        let prev_ir = eval_beat_n(blocks, s, nrows as int, (beats - 1) as nat);
        assert(prev =~= prev_ir);
        lemma_eval_beat_n_table_wf(blocks, s, nrows, (beats - 1) as nat);
        lemma_eval_beat_emitted_equivalence(blocks, prev, nrows);
    }
}

pub proof fn lemma_fused_beat_emitted_observational_equivalence(
    orig_blocks: Seq<BlockIr>,
    fused_blocks: Seq<BlockIr>,
    s: Seq<Seq<u64>>,
    nrows: nat,
    beats: nat,
    hidden_col: int,
    obs_mask: u8,
)
    requires
        table_wf(s, nrows as int),
        forall|i: int| 0 <= i < orig_blocks.len() ==> block_args_wf(
            orig_blocks[i].nodes_spec(),
            orig_blocks[i].node_count_spec(),
            orig_blocks[i].read_mask_spec(),
            orig_blocks[i].write_col_spec(),
            orig_blocks[i].cap_mask_spec(),
        ),
        forall|i: int| 0 <= i < fused_blocks.len() ==> block_args_wf(
            fused_blocks[i].nodes_spec(),
            fused_blocks[i].node_count_spec(),
            fused_blocks[i].read_mask_spec(),
            fused_blocks[i].write_col_spec(),
            fused_blocks[i].cap_mask_spec(),
        ),
        table_eq_except(
            eval_beat_n(orig_blocks, s, nrows as int, beats),
            eval_beat_n(fused_blocks, s, nrows as int, beats),
            hidden_col,
        ),
        table_eq_on_mask(
            eval_beat_n(orig_blocks, s, nrows as int, beats),
            eval_beat_n(fused_blocks, s, nrows as int, beats),
            obs_mask,
            nrows as int,
        ),
    ensures
        table_eq_except(
            spec_exec_emitted_beat_n(orig_blocks, s, nrows, beats),
            spec_exec_emitted_beat_n(fused_blocks, s, nrows, beats),
            hidden_col,
        ),
        table_eq_on_mask(
            spec_exec_emitted_beat_n(orig_blocks, s, nrows, beats),
            spec_exec_emitted_beat_n(fused_blocks, s, nrows, beats),
            obs_mask,
            nrows as int,
        ),
{
    lemma_eval_beat_n_emitted_equivalence(orig_blocks, s, nrows, beats);
    lemma_eval_beat_n_emitted_equivalence(fused_blocks, s, nrows, beats);
}

// ============================================================================
// Section 6: Gate 8 Total Exec Emitter & Verified `EmittedBlock` Artifact
// ============================================================================

#[derive(Copy, Clone)]
pub struct EmittedBlock {
    code: [u8; MAX_EMITTED_BYTES],
    len: usize,
    insn_count: usize,
    digest: u64,
    write_col: u8,
}

impl EmittedBlock {
    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        &&& 0 < self.len <= MAX_EMITTED_BYTES
        &&& 0 < self.insn_count <= validator::MAX_BLOCK_INSNS
        &&& (self.write_col as int) < MAX_COLS
        &&& validator::spec_stream_valid(
            self.code@.subrange(0, self.len as int),
            0,
            validator::MAX_BLOCK_INSNS as int,
        )
        &&& validator::spec_stream_branches_aligned(
            self.code@.subrange(0, self.len as int),
            0,
        )
        &&& !validator::spec_stream_uses_avx2(
            self.code@.subrange(0, self.len as int),
            0,
        )
        &&& self.digest == validator::spec_block_digest(self.code@.subrange(0, self.len as int))
    }

    pub closed spec fn bytes_spec(&self) -> Seq<u8> {
        self.code@.subrange(0, self.len as int)
    }

    pub closed spec fn len_spec(&self) -> int {
        self.len as int
    }

    pub closed spec fn insn_count_spec(&self) -> int {
        self.insn_count as int
    }

    pub closed spec fn digest_spec(&self) -> u64 {
        self.digest
    }

    pub closed spec fn write_col_spec(&self) -> u8 {
        self.write_col
    }

    pub proof fn lemma_emitted_wf(tracked &self)
        ensures
            0 < self.len_spec() <= MAX_EMITTED_BYTES,
            self.bytes_spec().len() == self.len_spec(),
            0 < self.insn_count_spec() <= validator::MAX_BLOCK_INSNS,
            (self.write_col_spec() as int) < MAX_COLS,
            validator::spec_stream_valid(self.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int),
            validator::spec_stream_branches_aligned(self.bytes_spec(), 0),
            !validator::spec_stream_uses_avx2(self.bytes_spec(), 0),
            self.digest_spec() == validator::spec_block_digest(self.bytes_spec()),
    {
        use_type_invariant(self);
    }

    pub fn as_bytes(&self) -> (s: &[u8])
        ensures
            s@ == self.bytes_spec(),
            0 < s.len() <= MAX_EMITTED_BYTES,
            validator::spec_stream_valid(s@, 0, validator::MAX_BLOCK_INSNS as int),
            validator::spec_stream_branches_aligned(s@, 0),
            !validator::spec_stream_uses_avx2(s@, 0),
            validator::spec_block_digest(s@) == self.digest_spec(),
    {
        proof { use_type_invariant(self); }
        let full: &[u8] = &self.code;
        vstd::slice::slice_subrange(full, 0, self.len)
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n as int == self.len_spec(),
            0 < n <= MAX_EMITTED_BYTES,
    {
        proof { use_type_invariant(self); }
        self.len
    }

    pub fn insn_count(&self) -> (n: usize)
        ensures
            n as int == self.insn_count_spec(),
            0 < n <= validator::MAX_BLOCK_INSNS,
    {
        proof { use_type_invariant(self); }
        self.insn_count
    }

    pub fn digest(&self) -> (h: u64)
        ensures
            h == self.digest_spec(),
            h == validator::spec_block_digest(self.bytes_spec()),
    {
        proof { use_type_invariant(self); }
        self.digest
    }

    pub fn write_col(&self) -> (c: u8)
        ensures
            c == self.write_col_spec(),
            (c as int) < MAX_COLS,
    {
        proof { use_type_invariant(self); }
        self.write_col
    }
}

fn push_byte(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, b: u8)
    requires
        *old(pos) < MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 1,
        final(buf)@[*old(pos) as int] == b,
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let p = *pos;
    buf[p] = b;
    *pos = p + 1;
}

fn push_u32_le(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, v: u32)
    requires
        *old(pos) + 4 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 4,
        final(buf)@[*old(pos) as int] == u32_b0(v),
        final(buf)@[*old(pos) as int + 1] == u32_b1(v),
        final(buf)@[*old(pos) as int + 2] == u32_b2(v),
        final(buf)@[*old(pos) as int + 3] == u32_b3(v),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, (v & 0xFFu32) as u8);
    push_byte(buf, pos, ((v >> 8u32) & 0xFFu32) as u8);
    push_byte(buf, pos, ((v >> 16u32) & 0xFFu32) as u8);
    push_byte(buf, pos, ((v >> 24u32) & 0xFFu32) as u8);
}

fn push_u64_le(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, v: u64)
    requires
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        final(buf)@[*old(pos) as int] == u64_b0(v),
        final(buf)@[*old(pos) as int + 1] == u64_b1(v),
        final(buf)@[*old(pos) as int + 2] == u64_b2(v),
        final(buf)@[*old(pos) as int + 3] == u64_b3(v),
        final(buf)@[*old(pos) as int + 4] == u64_b4(v),
        final(buf)@[*old(pos) as int + 5] == u64_b5(v),
        final(buf)@[*old(pos) as int + 6] == u64_b6(v),
        final(buf)@[*old(pos) as int + 7] == u64_b7(v),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, (v & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 8u64) & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 16u64) & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 24u64) & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 32u64) & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 40u64) & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 48u64) & 0xFFu64) as u8);
    push_byte(buf, pos, ((v >> 56u64) & 0xFFu64) as u8);
}

fn write_u32_le_at(buf: &mut [u8; MAX_EMITTED_BYTES], at: usize, v: u32)
    requires
        at + 4 <= MAX_EMITTED_BYTES,
    ensures
        final(buf)@[at as int] == u32_b0(v),
        final(buf)@[at as int + 1] == u32_b1(v),
        final(buf)@[at as int + 2] == u32_b2(v),
        final(buf)@[at as int + 3] == u32_b3(v),
        forall|i: int| 0 <= i < MAX_EMITTED_BYTES && (i < at as int || i >= at as int + 4)
            ==> final(buf)@[i] == old(buf)@[i],
{
    buf[at] = (v & 0xFFu32) as u8;
    buf[at + 1] = ((v >> 8u32) & 0xFFu32) as u8;
    buf[at + 2] = ((v >> 16u32) & 0xFFu32) as u8;
    buf[at + 3] = ((v >> 24u32) & 0xFFu32) as u8;
}

fn emit_prologue_and_hdr(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize)
    requires
        *old(pos) == 0,
    ensures
        *final(pos) == 31,
        matches_at(final(buf)@, 0, spec_prologue()),
        matches_at(final(buf)@, 22, insn_cmp_r8_r9()),
        final(buf)@[25] == 0x0Fu8 && final(buf)@[26] == 0x83u8,
{
    buf[0] = 0x48u8; buf[1] = 0x81u8; buf[2] = 0xECu8;
    buf[3] = 0x00u8; buf[4] = 0x01u8; buf[5] = 0x00u8; buf[6] = 0x00u8;
    buf[7] = 0x49u8; buf[8] = 0x89u8; buf[9] = 0xD1u8;
    buf[10] = 0x4Du8; buf[11] = 0x01u8; buf[12] = 0xC9u8;
    buf[13] = 0x4Du8; buf[14] = 0x01u8; buf[15] = 0xC9u8;
    buf[16] = 0x4Du8; buf[17] = 0x01u8; buf[18] = 0xC9u8;
    buf[19] = 0x4Du8; buf[20] = 0x31u8; buf[21] = 0xC0u8;
    buf[22] = 0x4Du8; buf[23] = 0x39u8; buf[24] = 0xC8u8;
    buf[25] = 0x0Fu8; buf[26] = 0x83u8;
    buf[27] = 0u8; buf[28] = 0u8; buf[29] = 0u8; buf[30] = 0u8;
    *pos = 31;
}

fn emit_store_slot(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, slot: usize)
    requires
        slot < MAX_NODES,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_store_slot(slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, 0x48u8);
    push_byte(buf, pos, 0x89u8);
    push_byte(buf, pos, 0x84u8);
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, (slot * 8) as u32);
}

fn emit_load_rax_slot(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, slot: usize)
    requires
        slot < MAX_NODES,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_load_rax_slot(slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, 0x48u8);
    push_byte(buf, pos, 0x8Bu8);
    push_byte(buf, pos, 0x84u8);
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, (slot * 8) as u32);
}

fn emit_load_r10_slot(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, slot: usize)
    requires
        slot < MAX_NODES,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_load_r10_slot(slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, 0x4Cu8);
    push_byte(buf, pos, 0x8Bu8);
    push_byte(buf, pos, 0x94u8);
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, (slot * 8) as u32);
}

fn emit_bin_alu_node(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    a: usize,
    b_idx: usize,
    op_byte: u8,
    slot: usize,
)
    requires
        a < MAX_NODES,
        b_idx < MAX_NODES,
        slot < MAX_NODES,
        *old(pos) + 27 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 27,
        matches_at(
            final(buf)@,
            *old(pos) as int,
            insn_load_rax_slot(a as nat)
                + insn_load_r10_slot(b_idx as nat)
                + insn_alu_bin(op_byte)
                + insn_store_slot(slot as nat),
        ),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    emit_load_rax_slot(buf, pos, a);
    emit_load_r10_slot(buf, pos, b_idx);
    push_byte(buf, pos, 0x4Cu8);
    push_byte(buf, pos, op_byte);
    push_byte(buf, pos, 0xD0u8);
    emit_store_slot(buf, pos, slot);
    proof {
        let p1 = insn_load_rax_slot(a as nat);
        let p2 = insn_load_r10_slot(b_idx as nat);
        let p3 = insn_alu_bin(op_byte);
        let p4 = insn_store_slot(slot as nat);
        assert(matches_at(buf@, start as int, p1));
        assert(matches_at(buf@, start as int + 8, p2));
        assert(matches_at(buf@, start as int + 16, p3));
        assert(matches_at(buf@, start as int + 19, p4));
        lemma_matches_at_join(buf@, start as int, p1, p2);
        lemma_matches_at_join(buf@, start as int, p1 + p2, p3);
        lemma_matches_at_join(buf@, start as int, (p1 + p2) + p3, p4);
    }
}

fn emit_one_node(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    node: ExprNode,
    slot: usize,
) -> (insns: usize)
    requires
        slot < MAX_NODES,
        *old(pos) + 28 <= MAX_EMITTED_BYTES,
        match node {
            ExprNode::ReadCol(c) => (c as usize) < MAX_COLS,
            ExprNode::Add(a, b)
            | ExprNode::Sub(a, b)
            | ExprNode::Mul(a, b)
            | ExprNode::Xor(a, b)
            | ExprNode::And(a, b)
            | ExprNode::Or(a, b) => (a as usize) < MAX_NODES && (b as usize) < MAX_NODES,
            ExprNode::Const(_) => true,
        },
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_node(node, slot as nat).len(),
        insns as nat == spec_node_insns(node),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_node(node, slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    match node {
        ExprNode::Const(v) => {
            push_byte(buf, pos, 0x48u8);
            push_byte(buf, pos, 0xB8u8);
            push_u64_le(buf, pos, v);
            emit_store_slot(buf, pos, slot);
            proof {
                assert(matches_at(buf@, start as int, insn_movabs_rax(v)));
                lemma_matches_at_join(buf@, start as int, insn_movabs_rax(v), insn_store_slot(slot as nat));
            }
            2usize
        },
        ExprNode::ReadCol(c) => {
            push_byte(buf, pos, 0x4Au8);
            push_byte(buf, pos, 0x8Bu8);
            push_byte(buf, pos, 0x84u8);
            push_byte(buf, pos, 0x01u8);
            push_u32_le(buf, pos, ((c as usize) * 512) as u32);
            emit_store_slot(buf, pos, slot);
            proof {
                assert(matches_at(buf@, start as int, insn_load_col(c as nat)));
                lemma_matches_at_join(buf@, start as int, insn_load_col(c as nat), insn_store_slot(slot as nat));
            }
            2usize
        },
        ExprNode::Mul(a, b_idx) => {
            emit_load_rax_slot(buf, pos, a as usize);
            emit_load_r10_slot(buf, pos, b_idx as usize);
            push_byte(buf, pos, 0x49u8);
            push_byte(buf, pos, 0x0Fu8);
            push_byte(buf, pos, 0xAFu8);
            push_byte(buf, pos, 0xC2u8);
            emit_store_slot(buf, pos, slot);
            proof {
                let p1 = insn_load_rax_slot(a as nat);
                let p2 = insn_load_r10_slot(b_idx as nat);
                let p3 = insn_imul_rax_r10();
                let p4 = insn_store_slot(slot as nat);
                assert(matches_at(buf@, start as int, p1));
                assert(matches_at(buf@, start as int + 8, p2));
                assert(matches_at(buf@, start as int + 16, p3));
                assert(matches_at(buf@, start as int + 20, p4));
                lemma_matches_at_join(buf@, start as int, p1, p2);
                lemma_matches_at_join(buf@, start as int, p1 + p2, p3);
                lemma_matches_at_join(buf@, start as int, (p1 + p2) + p3, p4);
            }
            4usize
        },
        ExprNode::Add(a, b_idx) => {
            emit_bin_alu_node(buf, pos, a as usize, b_idx as usize, 0x01u8, slot);
            4usize
        },
        ExprNode::Sub(a, b_idx) => {
            emit_bin_alu_node(buf, pos, a as usize, b_idx as usize, 0x29u8, slot);
            4usize
        },
        ExprNode::Xor(a, b_idx) => {
            emit_bin_alu_node(buf, pos, a as usize, b_idx as usize, 0x31u8, slot);
            4usize
        },
        ExprNode::And(a, b_idx) => {
            emit_bin_alu_node(buf, pos, a as usize, b_idx as usize, 0x21u8, slot);
            4usize
        },
        ExprNode::Or(a, b_idx) => {
            emit_bin_alu_node(buf, pos, a as usize, b_idx as usize, 0x09u8, slot);
            4usize
        },
    }
}

fn emit_tail_and_epilogue(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    wcol: u8,
)
    requires
        (wcol as usize) < MAX_COLS,
        31 <= *old(pos),
        *old(pos) + 26 <= MAX_EMITTED_BYTES,
        old(buf)@[25] == 0x0Fu8 && old(buf)@[26] == 0x83u8,
    ensures ({
        let stp = *old(pos) as int;
        let lp = stp + 8;
        let ep = lp + 9;
        let jae_rel = (ep - 31) as u32;
        let jmp_rel = (0x1_0000_0000int + 22 - ep) as u32;
        &&& *final(pos) as int == ep + 9
        &&& matches_at(final(buf)@, 25, insn_jae_rel32(jae_rel))
        &&& matches_at(final(buf)@, stp, insn_store_col(wcol as nat))
        &&& matches_at(final(buf)@, lp, insn_add_r8_8())
        &&& matches_at(final(buf)@, lp + 4, insn_jmp_rel32(jmp_rel))
        &&& matches_at(final(buf)@, ep, insn_add_rsp_256())
        &&& matches_at(final(buf)@, ep + 7, insn_ud2())
        &&& forall|k: int| 0 <= k < stp && (k < 27 || k >= 31) ==> final(buf)@[k] == old(buf)@[k]
    }),
{
    let stp = *pos;
    // 1. Store output column: `mov [rcx + r8 + wcol*512], rax` (8B)
    push_byte(buf, pos, 0x4Au8);
    push_byte(buf, pos, 0x89u8);
    push_byte(buf, pos, 0x84u8);
    push_byte(buf, pos, 0x01u8);
    push_u32_le(buf, pos, ((wcol as usize) * 512) as u32);

    // 2. Latch: `add r8, 8` (4B) + `jmp loop_hdr` (5B)
    push_byte(buf, pos, 0x49u8);
    push_byte(buf, pos, 0x83u8);
    push_byte(buf, pos, 0xC0u8);
    push_byte(buf, pos, 0x08u8);
    let ep_pos: usize = *pos + 5;
    let jmp_back: u32 = (ep_pos - 22usize) as u32;
    let jmp_rel: u32 = 0u32.wrapping_sub(jmp_back);
    push_byte(buf, pos, 0xE9u8);
    push_u32_le(buf, pos, jmp_rel);

    // 3. Patch forward `jae` rel32 displacement at offset 27
    let jae_rel: u32 = (ep_pos - 31usize) as u32;
    write_u32_le_at(buf, 27usize, jae_rel);

    // 4. Epilogue: `add rsp, 256` (7B) + `ud2` (2B)
    let ep = *pos;
    buf[ep] = 0x48u8; buf[ep + 1] = 0x81u8; buf[ep + 2] = 0xC4u8;
    buf[ep + 3] = 0x00u8; buf[ep + 4] = 0x01u8; buf[ep + 5] = 0x00u8; buf[ep + 6] = 0x00u8;
    buf[ep + 7] = 0x0Fu8; buf[ep + 8] = 0x0Bu8;
    *pos = ep + 9;

    proof {
        assert(ep == ep_pos);
        assert(jmp_rel == (0x1_0000_0000int + 22 - ep_pos as int) as u32) by (nonlinear_arith)
            requires
                jmp_back as int == ep_pos as int - 22,
                0 < jmp_back < 1024,
                jmp_rel == 0u32.wrapping_sub(jmp_back);
    }
}

proof fn lemma_buf_matches_spec_emit_block(buf: Seq<u8>, b: BlockIr)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        buf.len() == MAX_EMITTED_BYTES,
        matches_at(buf, 0, spec_prologue()),
        matches_at(buf, 22, insn_cmp_r8_r9()),
        matches_at(buf, 25, insn_jae_rel32(spec_jae_rel(b))),
        matches_at(buf, BODY_START, spec_emit_nodes(b.nodes_spec(), b.node_count_spec())),
        matches_at(buf, spec_store_out_pos(b), insn_store_col(b.write_col_spec() as nat)),
        matches_at(buf, spec_latch_pos(b), insn_add_r8_8()),
        matches_at(buf, spec_latch_pos(b) + 4, insn_jmp_rel32(spec_jmp_rel(b))),
        matches_at(buf, spec_epilogue_pos(b), insn_add_rsp_256()),
        matches_at(buf, spec_epilogue_pos(b) + 7, insn_ud2()),
    ensures
        buf.subrange(0, spec_emit_block(b).len() as int) =~= spec_emit_block(b),
{
    reveal(spec_emit_block);
    let p0 = spec_prologue();
    let p1 = insn_cmp_r8_r9();
    let p2 = insn_jae_rel32(spec_jae_rel(b));
    let p3 = spec_emit_nodes(b.nodes_spec(), b.node_count_spec());
    let p4 = insn_store_col(b.write_col_spec() as nat);
    let p5 = insn_add_r8_8();
    let p6 = insn_jmp_rel32(spec_jmp_rel(b));
    let p7 = insn_add_rsp_256();
    let p8 = insn_ud2();

    lemma_matches_at_join(buf, 0, p0, p1);
    lemma_matches_at_join(buf, 0, p0 + p1, p2);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2, p3);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3, p4);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4, p5);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4 + p5, p6);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4 + p5 + p6, p7);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7, p8);
    let target = spec_emit_block(b);
    assert(matches_at(buf, 0, target));
    assert forall|k: int| 0 <= k < target.len() implies buf.subrange(0, target.len() as int)[k] == target[k] by {};
}

/// Gate 8 total x86-64 verified compiler: lowers ANY `BlockIr` into real Ring-3
/// x86-64 machine code with BOTH validator admission AND bit-exact byte-level
/// machine-code semantic refinement proved for all tables and row counts.
pub fn emit_block_x86(b: &BlockIr) -> (eb: EmittedBlock)
    ensures
        eb.bytes_spec() =~= spec_emit_block(*b),
        eb.insn_count_spec() == spec_block_insn_count(*b) as int,
        eb.write_col_spec() == b.write_col_spec(),
        validator::spec_stream_valid(eb.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int),
        validator::spec_stream_branches_aligned(eb.bytes_spec(), 0),
        !validator::spec_stream_uses_avx2(eb.bytes_spec(), 0),
        eb.digest_spec() == validator::spec_block_digest(eb.bytes_spec()),
        forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, cf0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES ==> ({
                let fin = spec_exec_x86(
                    eb.bytes_spec(),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, cf0, scratch0),
                    spec_block_steps(*b, nrows),
                );
                &&& fin.halted
                &&& !fin.faulted
                &&& fin.rip == eb.bytes_spec().len() - 2
                &&& fin.rsp == 0
                &&& fin.table =~= eval_block(*b, s, nrows as int)
            }),
{
    proof {
        b.lemma_block_wf();
        lemma_emit_block_layout(*b);
        lemma_spec_emit_validator_admitted(*b);
    }

    let mut buf: [u8; MAX_EMITTED_BYTES] = [0u8; MAX_EMITTED_BYTES];
    let mut pos: usize = 0;

    emit_prologue_and_hdr(&mut buf, &mut pos);
    proof {
        assert(matches_at(buf@, BODY_START, spec_emit_nodes(b.nodes_spec(), 0)));
    }

    let n = b.node_count();
    let mut i: usize = 0;
    let mut insns: usize = 8;
    while i < n
        invariant
            0 <= i <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
            pos as int == spec_node_offset(b.nodes_spec(), i as int),
            pos as int <= BODY_START + (i as int) * 28,
            insns as nat == 8nat + spec_nodes_insns(b.nodes_spec(), i as int),
            insns <= 8 + i * 4,
            matches_at(buf@, 0, spec_prologue()),
            matches_at(buf@, 22, insn_cmp_r8_r9()),
            buf@[25] == 0x0Fu8 && buf@[26] == 0x83u8,
            matches_at(buf@, BODY_START, spec_emit_nodes(b.nodes_spec(), i as int)),
        decreases n - i,
    {
        let node = match b.node_at(i) {
            Some(nd) => nd,
            None => ExprNode::Const(0u64),
        };
        proof {
            assert(node == b.nodes_spec()[i as int]);
            assert(block_ir::node_wf_at(node, i as int, b.read_mask_spec()));
            lemma_emit_node_bounds(node, i as nat);
        }
        let added = emit_one_node(&mut buf, &mut pos, node, i);
        proof {
            lemma_matches_at_join(
                buf@,
                BODY_START,
                spec_emit_nodes(b.nodes_spec(), i as int),
                spec_emit_node(node, i as nat),
            );
        }
        insns = insns + added;
        i = i + 1;
    }

    let wcol = b.write_col();
    emit_tail_and_epilogue(&mut buf, &mut pos, wcol);
    insns = insns + 5;

    proof {
        lemma_buf_matches_spec_emit_block(buf@, *b);
        assert(pos as int == spec_emit_block(*b).len());
        assert(buf@.subrange(0, pos as int) =~= spec_emit_block(*b));
        assert forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, cf0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES implies ({
                let fin = spec_exec_x86(
                    buf@.subrange(0, pos as int),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, cf0, scratch0),
                    spec_block_steps(*b, nrows),
                );
                &&& fin.halted
                &&& !fin.faulted
                &&& fin.rip == buf@.subrange(0, pos as int).len() - 2
                &&& fin.rsp == 0
                &&& fin.table =~= eval_block(*b, s, nrows as int)
            }) by {
            lemma_spec_emit_exec_refines_ir_arb(*b, s, nrows, rax0, r8_0, r9_0, r10_0, cf0, scratch0);
        };
    }

    let full_slice: &[u8] = &buf;
    let code_slice = vstd::slice::slice_subrange(full_slice, 0, pos);
    let digest = validator::block_digest(code_slice);

    EmittedBlock {
        code: buf,
        len: pos,
        insn_count: insns,
        digest,
        write_col: wcol,
    }
}

/// Gate 8 total end-to-end verified compiler pipeline:
/// `fuse_and_optimize_adjacent_in_beat` -> `emit_block_x86`.
/// Proves in a SINGLE theorem:
///   1. Complete legality `res.is_ok() <==> beat_adjacent_fusion_legal(...)`.
///   2. Validator admission + arbitrary-initial-state x86-64 byte refinement of the emitted fused+optimized block.
///   3. Multi-beat `spec_exec_emitted_beat_n` observational equivalence across ALL `beats: nat` on
///      every column `c != blocks[a_idx].write_col` and on `observe_view(..., exported_mask | pre_mask, nrows)`.
pub fn compile_fused_adjacent_x86(
    blocks: &[BlockIr],
    a_idx: usize,
    exported_mask: u8,
    pre_mask: u8,
) -> (res: Result<(BlockIr, EmittedBlock), FusionReject>)
    ensures
        res.is_ok() <==> beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask),
        match res {
            Ok((opt_fused, eb)) => {
                let a = blocks@[a_idx as int];
                let b = blocks@[a_idx as int + 1];
                let rep = replace_adjacent_in_beat(blocks@, a_idx as int, opt_fused);
                &&& contract_refines(opt_fused, a, b)
                &&& eb.bytes_spec() =~= spec_emit_block(opt_fused)
                &&& validator::spec_stream_valid(eb.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int)
                &&& validator::spec_stream_branches_aligned(eb.bytes_spec(), 0)
                &&& !validator::spec_stream_uses_avx2(eb.bytes_spec(), 0)
                &&& eb.digest_spec() == validator::spec_block_digest(eb.bytes_spec())
                &&& forall|s: Seq<Seq<u64>>, nrows: nat, beats: nat|
                    table_wf(s, nrows as int) ==> (
                        table_eq_except(
                            spec_exec_emitted_beat_n(rep, s, nrows, beats),
                            spec_exec_emitted_beat_n(blocks@, s, nrows, beats),
                            a.write_col_spec() as int,
                        )
                        && observe_view(
                            spec_exec_emitted_beat_n(rep, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows as int,
                        ) =~= observe_view(
                            spec_exec_emitted_beat_n(blocks@, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows as int,
                        )
                    )
            },
            Err(_) => !beat_adjacent_fusion_legal(blocks@, a_idx as int, exported_mask, pre_mask),
        },
{
    match fuse_and_optimize_adjacent_in_beat(blocks, a_idx, exported_mask, pre_mask) {
        Ok(opt_fused) => {
            let eb = emit_block_x86(&opt_fused);
            let mut idx: usize = 0;
            while idx < blocks.len()
                invariant
                    0 <= idx <= blocks.len(),
                    forall|i: int| 0 <= i < idx as int ==> block_args_wf(
                        blocks@[i].nodes_spec(),
                        blocks@[i].node_count_spec(),
                        blocks@[i].read_mask_spec(),
                        blocks@[i].write_col_spec(),
                        blocks@[i].cap_mask_spec(),
                    ),
                decreases blocks.len() - idx,
            {
                let bi = &blocks[idx];
                proof { bi.lemma_block_wf(); }
                idx = idx + 1;
            }
            proof {
                opt_fused.lemma_block_wf();
                let a = blocks@[a_idx as int];
                let wcol = a.write_col_spec() as int;
                let rep = replace_adjacent_in_beat(blocks@, a_idx as int, opt_fused);
                assert(forall|i: int| 0 <= i < rep.len() ==> block_args_wf(
                    rep[i].nodes_spec(),
                    rep[i].node_count_spec(),
                    rep[i].read_mask_spec(),
                    rep[i].write_col_spec(),
                    rep[i].cap_mask_spec(),
                )) by {
                    assert forall|i: int| 0 <= i < rep.len() implies block_args_wf(
                        rep[i].nodes_spec(),
                        rep[i].node_count_spec(),
                        rep[i].read_mask_spec(),
                        rep[i].write_col_spec(),
                        rep[i].cap_mask_spec(),
                    ) by {
                        if i < a_idx as int {
                            assert(rep[i] == blocks@[i]);
                        } else if i == a_idx as int {
                            assert(rep[i] == opt_fused);
                        } else {
                            assert(rep[i] == blocks@[i + 1]);
                        }
                    };
                };
                assert forall|s: Seq<Seq<u64>>, nrows: nat, beats: nat|
                    table_wf(s, nrows as int) implies (
                        table_eq_except(
                            spec_exec_emitted_beat_n(rep, s, nrows, beats),
                            spec_exec_emitted_beat_n(blocks@, s, nrows, beats),
                            wcol,
                        )
                        && observe_view(
                            spec_exec_emitted_beat_n(rep, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows as int,
                        ) =~= observe_view(
                            spec_exec_emitted_beat_n(blocks@, s, nrows, beats),
                            exported_mask | pre_mask,
                            nrows as int,
                        )
                    )
                by {
                    lemma_eval_beat_n_emitted_equivalence(rep, s, nrows, beats);
                    lemma_eval_beat_n_emitted_equivalence(blocks@, s, nrows, beats);
                };
            }
            Ok((opt_fused, eb))
        },
        Err(e) => Err(e),
    }
}

} // verus!
