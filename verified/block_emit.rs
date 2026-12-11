//! Verus-Verified Scalar x86-64 Block Code Generator with Stage B1 Verified
//! Register Allocation (`verified/block_emit.rs`).
//!
//! CompCert-style translation-validated register allocation & machine-code lowering:
//!   - **Untrusted Linear-Scan Planner (`plan_registers`)**: allocates IR SSA values
//!     into Tier-1 Windows x64 / System V volatile GPRs (`RAX`, `RDX`, `R11`) with
//!     in-place destination coalescing (`dst == a` or commutative `dst == b`),
//!     reusable stack spill slots `[rsp + slot*8]` when >3 values are live, and
//!     0-byte stack frame leaf functions (omitting `sub rsp`/`add rsp`) whenever
//!     `num_spills == 0`. `R10` is reserved as fixed scratch for spill/anti-dep
//!     legalization.
//!   - **Verus-Verified Plan Validator (`validate_reg_plan`)**: total Gate 8 checker
//!     proving exact SSA liveness non-interference (`0 <= j < i < k < n &&
//!     node_uses(nodes[k], j) ==> loc[j] != loc[i]`) and spill-slot bounds.
//!     Soundness depends ONLY on `spec_validate_reg_plan`, never on planner heuristics.
//!   - **Theorem 1 (`lemma_spec_emit_validator_admitted`)**: emitted bytes are 100%
//!     admitted by `validator.rs` with zero TCB / allowlist expansion.
//!   - **Theorem 2 (`lemma_spec_emit_exec_refines_ir_arb`)**: executing the raw
//!     emitted bytes from ANY arbitrary volatile registers (`RAX, R8, R9, R10, R11`),
//!     flags (`CF`), and 256-byte stack scratch (`scratch0`) terminates cleanly at
//!     `ud2` with `rsp == 0` and bit-exact `table == block_ir::eval_block(b, s, nrows)`.
//!   - **End-to-End Composition (`compile_fused_adjacent_x86`)**: chains
//!     `block_ir::fuse_and_optimize_adjacent_in_beat` directly into `emit_block_x86`.
//!
//! Zero `assume`, zero `admit`, zero `external_body`, 100% Gate 8 total `pub` API.

#![no_std]

extern crate block_ir;
extern crate validator;

use vstd::prelude::*;
use block_ir::{
    BlockIr, ExprNode, FusionReject, MAX_COLS, MAX_NODES, MAX_ROWS,
    beat_adjacent_fusion_legal, block_args_wf, col_in_mask, contract_refines,
    eval_beat, eval_beat_n, eval_block, eval_block_cell, eval_node,
    fuse_and_optimize_adjacent_in_beat, mask_subset, observe_view, optimize_block,
    replace_adjacent_in_beat, table_eq_except, table_eq_on_mask, table_wf,
    u64_add, u64_and, u64_eq, u64_lt, u64_mul, u64_or, u64_sar, u64_select,
    u64_shl, u64_shr, u64_slt, u64_sub, u64_xor,
};

verus! {

// ============================================================================
// Constants
// ============================================================================

/// Maximum byte length of an emitted scalar `CoreBlock` v0 x86-64 stream.
/// Worst-case bound for 32 spilled `Cmp` nodes (Stage B2 fixed-point core):
///   22 (prologue) + 9 (loop hdr) + 32*38 (body) + 16 (store) + 9 (latch) + 9 (epilogue) = 1281 <= 2048.
pub const MAX_EMITTED_BYTES: usize = 2048;

pub spec const LOOP_HDR_LEN: int = 9;
pub spec const LATCH_LEN: int = 9;
pub spec const FRAME_BYTES: int = 256;

// ============================================================================
// Section 0: Stage B1 Register Allocation Types, Validator & Linear-Scan Planner
// ============================================================================

/// Tier-1 Windows x64 / System V volatile allocatable GPRs (never callee-saved).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RegId {
    Rax,
    Rdx,
    R11,
}

/// Physical volatile GPRs used by the emitter (`R10` is reserved fixed scratch).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PhysReg {
    Rax,
    Rdx,
    R10,
    R11,
}

/// Storage location assigned to a single IR SSA node.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AllocLoc {
    Reg(RegId),
    Spill(u8),
}

/// Complete register allocation plan for a `BlockIr` (`0..node_count`).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RegPlan {
    pub loc: [AllocLoc; MAX_NODES],
    pub num_spills: u8,
}

/// Binary ALU operations supported by `ExprNode`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BinAluOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
}

/// Immediate shift operations supported by `ExprNode` (Stage B2).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ShiftOp {
    Shl,
    Shr,
    Sar,
}

/// Comparison operations supported by `ExprNode` (Stage B2).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Lt,
    Slt,
}

/// Conditional-move condition codes used for branchless `Select` (Stage B2).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CmovCc {
    E,
    Ne,
}

pub open spec fn to_phys(r: RegId) -> PhysReg {
    match r {
        RegId::Rax => PhysReg::Rax,
        RegId::Rdx => PhysReg::Rdx,
        RegId::R11 => PhysReg::R11,
    }
}

fn to_phys_exec(r: RegId) -> (p: PhysReg)
    ensures p == to_phys(r),
{
    match r {
        RegId::Rax => PhysReg::Rax,
        RegId::Rdx => PhysReg::Rdx,
        RegId::R11 => PhysReg::R11,
    }
}

fn reg_id_eq(a: RegId, b: RegId) -> (eq: bool)
    ensures eq <==> (a == b),
{
    match (a, b) {
        (RegId::Rax, RegId::Rax) => true,
        (RegId::Rdx, RegId::Rdx) => true,
        (RegId::R11, RegId::R11) => true,
        _ => false,
    }
}

fn alloc_loc_eq(a: AllocLoc, b: AllocLoc) -> (eq: bool)
    ensures eq <==> (a == b),
{
    match (a, b) {
        (AllocLoc::Reg(r1), AllocLoc::Reg(r2)) => reg_id_eq(r1, r2),
        (AllocLoc::Spill(s1), AllocLoc::Spill(s2)) => s1 == s2,
        _ => false,
    }
}

pub open spec fn phys_reg_ext(r: PhysReg) -> u8 {
    match r {
        PhysReg::Rax | PhysReg::Rdx => 0u8,
        PhysReg::R10 | PhysReg::R11 => 1u8,
    }
}

pub open spec fn phys_reg_low(r: PhysReg) -> u8 {
    match r {
        PhysReg::Rax => 0u8,
        PhysReg::Rdx => 2u8,
        PhysReg::R10 => 2u8,
        PhysReg::R11 => 3u8,
    }
}

pub open spec fn decode_phys_reg(ext: u8, low3: u8) -> Option<PhysReg> {
    if ext == 0u8 && low3 == 0u8 {
        Some(PhysReg::Rax)
    } else if ext == 0u8 && low3 == 2u8 {
        Some(PhysReg::Rdx)
    } else if ext == 1u8 && low3 == 2u8 {
        Some(PhysReg::R10)
    } else if ext == 1u8 && low3 == 3u8 {
        Some(PhysReg::R11)
    } else {
        None
    }
}

/// REX.W + REX.R(r) + REX.B(b) (X = 0).
pub open spec fn rex_w_rb(r: PhysReg, b: PhysReg) -> u8 {
    match (r, b) {
        (PhysReg::Rax | PhysReg::Rdx, PhysReg::Rax | PhysReg::Rdx) => 0x48u8,
        (PhysReg::Rax | PhysReg::Rdx, PhysReg::R10 | PhysReg::R11) => 0x49u8,
        (PhysReg::R10 | PhysReg::R11, PhysReg::Rax | PhysReg::Rdx) => 0x4Cu8,
        (PhysReg::R10 | PhysReg::R11, PhysReg::R10 | PhysReg::R11) => 0x4Du8,
    }
}

fn rex_w_rb_exec(r: PhysReg, b: PhysReg) -> (out: u8)
    ensures out == rex_w_rb(r, b),
{
    match (r, b) {
        (PhysReg::Rax | PhysReg::Rdx, PhysReg::Rax | PhysReg::Rdx) => 0x48u8,
        (PhysReg::Rax | PhysReg::Rdx, PhysReg::R10 | PhysReg::R11) => 0x49u8,
        (PhysReg::R10 | PhysReg::R11, PhysReg::Rax | PhysReg::Rdx) => 0x4Cu8,
        (PhysReg::R10 | PhysReg::R11, PhysReg::R10 | PhysReg::R11) => 0x4Du8,
    }
}

/// REX.W + REX.R(r) (X = 0, B = 0) — for `[rsp + disp32]` memory ops.
pub open spec fn rex_w_r(r: PhysReg) -> u8 {
    match r {
        PhysReg::Rax | PhysReg::Rdx => 0x48u8,
        PhysReg::R10 | PhysReg::R11 => 0x4Cu8,
    }
}

fn rex_w_r_exec(r: PhysReg) -> (out: u8)
    ensures out == rex_w_r(r),
{
    match r {
        PhysReg::Rax | PhysReg::Rdx => 0x48u8,
        PhysReg::R10 | PhysReg::R11 => 0x4Cu8,
    }
}

/// REX.W + REX.R(r) + REX.X(1) (B = 0) — for `[rcx + r8 + col*512]` memory ops.
pub open spec fn rex_w_r_x(r: PhysReg) -> u8 {
    match r {
        PhysReg::Rax | PhysReg::Rdx => 0x4Au8,
        PhysReg::R10 | PhysReg::R11 => 0x4Eu8,
    }
}

fn rex_w_r_x_exec(r: PhysReg) -> (out: u8)
    ensures out == rex_w_r_x(r),
{
    match r {
        PhysReg::Rax | PhysReg::Rdx => 0x4Au8,
        PhysReg::R10 | PhysReg::R11 => 0x4Eu8,
    }
}

/// REX.W + REX.B(b) (R = 0, X = 0) — for `movabs r64, imm64`.
pub open spec fn rex_w_b(b: PhysReg) -> u8 {
    match b {
        PhysReg::Rax | PhysReg::Rdx => 0x48u8,
        PhysReg::R10 | PhysReg::R11 => 0x49u8,
    }
}

fn rex_w_b_exec(b: PhysReg) -> (out: u8)
    ensures out == rex_w_b(b),
{
    match b {
        PhysReg::Rax | PhysReg::Rdx => 0x48u8,
        PhysReg::R10 | PhysReg::R11 => 0x49u8,
    }
}

/// REX prefix without W (0x40 / 0x41) for 8-bit register-only `SETcc`.
pub open spec fn rex_b_no_w(b: PhysReg) -> u8 {
    if phys_reg_ext(b) == 1u8 { 0x41u8 } else { 0x40u8 }
}

fn rex_b_no_w_exec(b: PhysReg) -> (out: u8)
    ensures out == rex_b_no_w(b),
{
    match b {
        PhysReg::Rax | PhysReg::Rdx => 0x40u8,
        PhysReg::R10 | PhysReg::R11 => 0x41u8,
    }
}

pub open spec fn shift_op_modrm(op: ShiftOp, dst: PhysReg) -> u8 {
    let base: u8 = match op {
        ShiftOp::Shl => 0xE0u8,
        ShiftOp::Shr => 0xE8u8,
        ShiftOp::Sar => 0xF8u8,
    };
    (base + phys_reg_low(dst)) as u8
}

fn shift_op_modrm_exec(op: ShiftOp, dst: PhysReg) -> (out: u8)
    ensures out == shift_op_modrm(op, dst),
{
    let base: u8 = match op {
        ShiftOp::Shl => 0xE0u8,
        ShiftOp::Shr => 0xE8u8,
        ShiftOp::Sar => 0xF8u8,
    };
    let low: u8 = match dst {
        PhysReg::Rax => 0u8,
        PhysReg::Rdx => 2u8,
        PhysReg::R10 => 2u8,
        PhysReg::R11 => 3u8,
    };
    base + low
}

pub open spec fn cmp_op_setcc(op: CmpOp) -> u8 {
    match op {
        CmpOp::Eq => 0x94u8,
        CmpOp::Lt => 0x92u8,
        CmpOp::Slt => 0x9Cu8,
    }
}

fn cmp_op_setcc_exec(op: CmpOp) -> (out: u8)
    ensures out == cmp_op_setcc(op),
{
    match op {
        CmpOp::Eq => 0x94u8,
        CmpOp::Lt => 0x92u8,
        CmpOp::Slt => 0x9Cu8,
    }
}

pub open spec fn cmov_cc_op(cc: CmovCc) -> u8 {
    match cc {
        CmovCc::E => 0x44u8,
        CmovCc::Ne => 0x45u8,
    }
}

fn cmov_cc_op_exec(cc: CmovCc) -> (out: u8)
    ensures out == cmov_cc_op(cc),
{
    match cc {
        CmovCc::E => 0x44u8,
        CmovCc::Ne => 0x45u8,
    }
}

pub open spec fn eval_shift_op(op: ShiftOp, x: u64, imm: u8) -> u64 {
    match op {
        ShiftOp::Shl => u64_shl(x, imm),
        ShiftOp::Shr => u64_shr(x, imm),
        ShiftOp::Sar => u64_sar(x, imm),
    }
}

pub open spec fn eval_cmp_op(op: CmpOp, x: u64, y: u64) -> u64 {
    match op {
        CmpOp::Eq => u64_eq(x, y),
        CmpOp::Lt => u64_lt(x, y),
        CmpOp::Slt => u64_slt(x, y),
    }
}

/// `movabs` opcode byte (`0xB8 + reg_low`).
pub open spec fn movabs_op(r: PhysReg) -> u8 {
    match r {
        PhysReg::Rax => 0xB8u8,
        PhysReg::Rdx => 0xBAu8,
        PhysReg::R10 => 0xBAu8,
        PhysReg::R11 => 0xBBu8,
    }
}

fn movabs_op_exec(r: PhysReg) -> (out: u8)
    ensures out == movabs_op(r),
{
    match r {
        PhysReg::Rax => 0xB8u8,
        PhysReg::Rdx => 0xBAu8,
        PhysReg::R10 => 0xBAu8,
        PhysReg::R11 => 0xBBu8,
    }
}

/// ModR/M byte for `mod=11` (register-register): `0xC0 | (reg_low << 3) | rm_low`.
pub open spec fn modrm_reg_rm(reg: PhysReg, rm: PhysReg) -> u8 {
    match (reg, rm) {
        (PhysReg::Rax, PhysReg::Rax) => 0xC0u8,
        (PhysReg::Rax, PhysReg::Rdx | PhysReg::R10) => 0xC2u8,
        (PhysReg::Rax, PhysReg::R11) => 0xC3u8,
        (PhysReg::Rdx | PhysReg::R10, PhysReg::Rax) => 0xD0u8,
        (PhysReg::Rdx | PhysReg::R10, PhysReg::Rdx | PhysReg::R10) => 0xD2u8,
        (PhysReg::Rdx | PhysReg::R10, PhysReg::R11) => 0xD3u8,
        (PhysReg::R11, PhysReg::Rax) => 0xD8u8,
        (PhysReg::R11, PhysReg::Rdx | PhysReg::R10) => 0xDAu8,
        (PhysReg::R11, PhysReg::R11) => 0xDBu8,
    }
}

fn modrm_reg_rm_exec(reg: PhysReg, rm: PhysReg) -> (out: u8)
    ensures out == modrm_reg_rm(reg, rm),
{
    match (reg, rm) {
        (PhysReg::Rax, PhysReg::Rax) => 0xC0u8,
        (PhysReg::Rax, PhysReg::Rdx | PhysReg::R10) => 0xC2u8,
        (PhysReg::Rax, PhysReg::R11) => 0xC3u8,
        (PhysReg::Rdx | PhysReg::R10, PhysReg::Rax) => 0xD0u8,
        (PhysReg::Rdx | PhysReg::R10, PhysReg::Rdx | PhysReg::R10) => 0xD2u8,
        (PhysReg::Rdx | PhysReg::R10, PhysReg::R11) => 0xD3u8,
        (PhysReg::R11, PhysReg::Rax) => 0xD8u8,
        (PhysReg::R11, PhysReg::Rdx | PhysReg::R10) => 0xDAu8,
        (PhysReg::R11, PhysReg::R11) => 0xDBu8,
    }
}

/// ModR/M byte for `mod=10, rm=100` (SIB + disp32): `0x84 | (reg_low << 3)`.
pub open spec fn modrm_sib_disp32(r: PhysReg) -> u8 {
    match r {
        PhysReg::Rax => 0x84u8,
        PhysReg::Rdx | PhysReg::R10 => 0x94u8,
        PhysReg::R11 => 0x9Cu8,
    }
}

fn modrm_sib_disp32_exec(r: PhysReg) -> (out: u8)
    ensures out == modrm_sib_disp32(r),
{
    match r {
        PhysReg::Rax => 0x84u8,
        PhysReg::Rdx | PhysReg::R10 => 0x94u8,
        PhysReg::R11 => 0x9Cu8,
    }
}

pub open spec fn bin_op_comm(op: BinAluOp) -> bool {
    match op {
        BinAluOp::Sub => false,
        _ => true,
    }
}

fn bin_op_comm_exec(op: BinAluOp) -> (c: bool)
    ensures c == bin_op_comm(op),
{
    match op {
        BinAluOp::Sub => false,
        _ => true,
    }
}

/// Opcode byte for `OP r/m64, r64` (register-register: `rm = dst, reg = src`).
pub open spec fn bin_op_r_to_rm(op: BinAluOp) -> u8 {
    match op {
        BinAluOp::Add => 0x01u8,
        BinAluOp::Sub => 0x29u8,
        BinAluOp::Xor => 0x31u8,
        BinAluOp::And => 0x21u8,
        BinAluOp::Or => 0x09u8,
        BinAluOp::Mul => 0xAFu8, // sentinel (Mul uses 0F AF)
    }
}

fn bin_op_r_to_rm_exec(op: BinAluOp) -> (b: u8)
    ensures b == bin_op_r_to_rm(op),
{
    match op {
        BinAluOp::Add => 0x01u8,
        BinAluOp::Sub => 0x29u8,
        BinAluOp::Xor => 0x31u8,
        BinAluOp::And => 0x21u8,
        BinAluOp::Or => 0x09u8,
        BinAluOp::Mul => 0xAFu8,
    }
}

/// Opcode byte for `OP r64, r/m64` (memory-to-register: `reg = dst, rm = [rsp+slot*8]`).
pub open spec fn bin_op_rm_to_r(op: BinAluOp) -> u8 {
    match op {
        BinAluOp::Add => 0x03u8,
        BinAluOp::Sub => 0x2Bu8,
        BinAluOp::Xor => 0x33u8,
        BinAluOp::And => 0x23u8,
        BinAluOp::Or => 0x0Bu8,
        BinAluOp::Mul => 0xAFu8, // sentinel (Mul uses 0F AF)
    }
}

fn bin_op_rm_to_r_exec(op: BinAluOp) -> (b: u8)
    ensures b == bin_op_rm_to_r(op),
{
    match op {
        BinAluOp::Add => 0x03u8,
        BinAluOp::Sub => 0x2Bu8,
        BinAluOp::Xor => 0x33u8,
        BinAluOp::And => 0x23u8,
        BinAluOp::Or => 0x0Bu8,
        BinAluOp::Mul => 0xAFu8,
    }
}

pub open spec fn eval_bin_op(op: BinAluOp, x: u64, y: u64) -> u64 {
    match op {
        BinAluOp::Add => u64_add(x, y),
        BinAluOp::Sub => u64_sub(x, y),
        BinAluOp::Mul => u64_mul(x, y),
        BinAluOp::Xor => u64_xor(x, y),
        BinAluOp::And => u64_and(x, y),
        BinAluOp::Or => u64_or(x, y),
    }
}

pub open spec fn eval_bin_op_cf(op: BinAluOp, x: u64, y: u64) -> bool {
    match op {
        BinAluOp::Add => spec_add_cf(x, y),
        BinAluOp::Sub => x < y,
        BinAluOp::Mul => spec_imul_cf(x, y),
        BinAluOp::Xor | BinAluOp::And | BinAluOp::Or => false,
    }
}

proof fn lemma_bin_op_comm(op: BinAluOp, x: u64, y: u64)
    requires bin_op_comm(op),
    ensures eval_bin_op(op, x, y) == eval_bin_op(op, y, x),
{
    match op {
        BinAluOp::Add => {}
        BinAluOp::Mul => {
            assert((x as int) * (y as int) == (y as int) * (x as int)) by (nonlinear_arith);
        }
        BinAluOp::Xor => {
            assert((x ^ y) == (y ^ x)) by (bit_vector);
        }
        BinAluOp::And => {
            assert((x & y) == (y & x)) by (bit_vector);
        }
        BinAluOp::Or => {
            assert((x | y) == (y | x)) by (bit_vector);
        }
        BinAluOp::Sub => {}
    }
}

/// Extract `(op, a, b)` from binary `ExprNode`.
pub open spec fn node_bin_parts(node: ExprNode) -> Option<(BinAluOp, nat, nat)> {
    match node {
        ExprNode::Add(a, b) => Some((BinAluOp::Add, a as nat, b as nat)),
        ExprNode::Sub(a, b) => Some((BinAluOp::Sub, a as nat, b as nat)),
        ExprNode::Mul(a, b) => Some((BinAluOp::Mul, a as nat, b as nat)),
        ExprNode::Xor(a, b) => Some((BinAluOp::Xor, a as nat, b as nat)),
        ExprNode::And(a, b) => Some((BinAluOp::And, a as nat, b as nat)),
        ExprNode::Or(a, b) => Some((BinAluOp::Or, a as nat, b as nat)),
        _ => None,
    }
}

fn node_bin_parts_exec(node: ExprNode) -> (res: Option<(BinAluOp, usize, usize)>)
    ensures
        match (res, node_bin_parts(node)) {
            (Some((op1, a1, b1)), Some((op2, a2, b2))) =>
                op1 == op2 && a1 as nat == a2 && b1 as nat == b2,
            (None, None) => true,
            _ => false,
        },
{
    match node {
        ExprNode::Add(a, b) => Some((BinAluOp::Add, a as usize, b as usize)),
        ExprNode::Sub(a, b) => Some((BinAluOp::Sub, a as usize, b as usize)),
        ExprNode::Mul(a, b) => Some((BinAluOp::Mul, a as usize, b as usize)),
        ExprNode::Xor(a, b) => Some((BinAluOp::Xor, a as usize, b as usize)),
        ExprNode::And(a, b) => Some((BinAluOp::And, a as usize, b as usize)),
        ExprNode::Or(a, b) => Some((BinAluOp::Or, a as usize, b as usize)),
        _ => None,
    }
}

pub open spec fn node_shift_parts(node: ExprNode) -> Option<(ShiftOp, nat, u8)> {
    match node {
        ExprNode::Shl(a, imm) => Some((ShiftOp::Shl, a as nat, imm)),
        ExprNode::Shr(a, imm) => Some((ShiftOp::Shr, a as nat, imm)),
        ExprNode::Sar(a, imm) => Some((ShiftOp::Sar, a as nat, imm)),
        _ => None,
    }
}

fn node_shift_parts_exec(node: ExprNode) -> (res: Option<(ShiftOp, usize, u8)>)
    ensures
        match (res, node_shift_parts(node)) {
            (Some((op1, a1, im1)), Some((op2, a2, im2))) =>
                op1 == op2 && a1 as nat == a2 && im1 == im2,
            (None, None) => true,
            _ => false,
        },
{
    match node {
        ExprNode::Shl(a, imm) => Some((ShiftOp::Shl, a as usize, imm)),
        ExprNode::Shr(a, imm) => Some((ShiftOp::Shr, a as usize, imm)),
        ExprNode::Sar(a, imm) => Some((ShiftOp::Sar, a as usize, imm)),
        _ => None,
    }
}

pub open spec fn node_cmp_parts(node: ExprNode) -> Option<(CmpOp, nat, nat)> {
    match node {
        ExprNode::Eq(a, b) => Some((CmpOp::Eq, a as nat, b as nat)),
        ExprNode::Lt(a, b) => Some((CmpOp::Lt, a as nat, b as nat)),
        ExprNode::Slt(a, b) => Some((CmpOp::Slt, a as nat, b as nat)),
        _ => None,
    }
}

fn node_cmp_parts_exec(node: ExprNode) -> (res: Option<(CmpOp, usize, usize)>)
    ensures
        match (res, node_cmp_parts(node)) {
            (Some((op1, a1, b1)), Some((op2, a2, b2))) =>
                op1 == op2 && a1 as nat == a2 && b1 as nat == b2,
            (None, None) => true,
            _ => false,
        },
{
    match node {
        ExprNode::Eq(a, b) => Some((CmpOp::Eq, a as usize, b as usize)),
        ExprNode::Lt(a, b) => Some((CmpOp::Lt, a as usize, b as usize)),
        ExprNode::Slt(a, b) => Some((CmpOp::Slt, a as usize, b as usize)),
        _ => None,
    }
}

/// Coalescing operand preference for linear-scan register allocation.
pub open spec fn spec_pref_operands(node: ExprNode) -> (Option<nat>, Option<nat>) {
    match node_bin_parts(node) {
        Some((op, a, b)) => (Some(a), if bin_op_comm(op) { Some(b) } else { None }),
        None => match node {
            ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => (Some(a as nat), None),
            ExprNode::Select(_, t, f) => (Some(t as nat), Some(f as nat)),
            _ => (None, None),
        },
    }
}

fn pref_operands_exec(node: ExprNode) -> (res: (Option<usize>, Option<usize>))
    ensures
        match (res.0, spec_pref_operands(node).0) {
            (Some(a1), Some(a2)) => a1 as nat == a2,
            (None, None) => true,
            _ => false,
        },
        match (res.1, spec_pref_operands(node).1) {
            (Some(b1), Some(b2)) => b1 as nat == b2,
            (None, None) => true,
            _ => false,
        },
{
    match node_bin_parts_exec(node) {
        Some((op, a, b)) => (Some(a), if bin_op_comm_exec(op) { Some(b) } else { None }),
        None => match node {
            ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => (Some(a as usize), None),
            ExprNode::Select(_, t, f) => (Some(t as usize), Some(f as usize)),
            _ => (None, None),
        },
    }
}

/// True iff `node` directly reads SSA node index `j`.
pub open spec fn node_uses(node: ExprNode, j: int) -> bool {
    match node {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => false,
        ExprNode::Add(a, b) | ExprNode::Sub(a, b) | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b) | ExprNode::And(a, b) | ExprNode::Or(a, b)
        | ExprNode::Eq(a, b) | ExprNode::Lt(a, b) | ExprNode::Slt(a, b) =>
            (a as int) == j || (b as int) == j,
        ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) =>
            (a as int) == j,
        ExprNode::Select(c, t, f) =>
            (c as int) == j || (t as int) == j || (f as int) == j,
    }
}

fn node_uses_exec(node: ExprNode, j: usize) -> (u: bool)
    ensures u == node_uses(node, j as int),
{
    match node {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => false,
        ExprNode::Add(a, b) | ExprNode::Sub(a, b) | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b) | ExprNode::And(a, b) | ExprNode::Or(a, b)
        | ExprNode::Eq(a, b) | ExprNode::Lt(a, b) | ExprNode::Slt(a, b) =>
            (a as usize) == j || (b as usize) == j,
        ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) =>
            (a as usize) == j,
        ExprNode::Select(c, t, f) =>
            (c as usize) == j || (t as usize) == j || (f as usize) == j,
    }
}

/// True iff SSA value `j` is live immediately after executing node `i`.
pub open spec fn spec_live_after(b: BlockIr, j: int, i: int) -> bool {
    let n = b.node_count_spec();
    0 <= j <= i < n && (
        j == n - 1
        || exists|k: int| i < k < n && node_uses(b.nodes_spec()[k], j)
    )
}

/// **CompCert-Style Translation Validation Specification** for a `RegPlan`.
/// Completely independent of planner heuristics:
///   1. `num_spills <= MAX_NODES`.
///   2. Every `Spill(s)` assigned to `0 <= i < n` satisfies `s < num_spills`.
///   3. Non-interference: whenever `j < i` is still used by some `k > i`,
///      `plan.loc[j] != plan.loc[i]` (node `i` cannot overwrite a live value).
pub open spec fn spec_validate_reg_plan(b: BlockIr, plan: RegPlan) -> bool {
    let n = b.node_count_spec();
    &&& (plan.num_spills as int) <= MAX_NODES
    &&& forall|i: int| 0 <= i < n ==> match #[trigger] plan.loc@[i] {
        AllocLoc::Reg(_) => true,
        AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
    }
    &&& forall|j: int, i: int, k: int|
        0 <= j < i < k < n && node_uses(b.nodes_spec()[k], j)
            ==> plan.loc@[j] != plan.loc@[i]
}

/// Pure spec computation of `last_use[j]` = largest `k in (j+1)..n` using `j`, or `j` if unused.
pub open spec fn spec_last_use_scan(nodes: Seq<ExprNode>, n: int, j: int, k: int) -> int
    decreases k - j,
{
    if k <= j || k > n {
        j
    } else if node_uses(nodes[k - 1], j) {
        k - 1
    } else {
        spec_last_use_scan(nodes, n, j, k - 1)
    }
}

pub open spec fn spec_last_use(b: BlockIr, j: int) -> int {
    spec_last_use_scan(b.nodes_spec(), b.node_count_spec(), j, b.node_count_spec())
}

proof fn lemma_last_use_scan_props(nodes: Seq<ExprNode>, n: int, j: int, hi: int)
    requires
        0 <= j <= hi <= n <= nodes.len(),
    ensures
        j <= spec_last_use_scan(nodes, n, j, hi) <= hi,
        spec_last_use_scan(nodes, n, j, hi) < hi || hi == j,
        spec_last_use_scan(nodes, n, j, hi) > j ==> (
            spec_last_use_scan(nodes, n, j, hi) < hi
            && node_uses(nodes[spec_last_use_scan(nodes, n, j, hi)], j)
        ),
        forall|k: int| j < k < hi && node_uses(nodes[k], j)
            ==> spec_last_use_scan(nodes, n, j, hi) >= k,
    decreases hi - j,
{
    if hi > j {
        if node_uses(nodes[hi - 1], j) {
        } else {
            lemma_last_use_scan_props(nodes, n, j, hi - 1);
        }
    }
}

/// Gate 8 total Verus-verified register-plan validator.
pub fn validate_reg_plan(b: &BlockIr, plan: &RegPlan) -> (ok: bool)
    ensures
        ok <==> spec_validate_reg_plan(*b, *plan),
{
    proof { b.lemma_block_wf(); }
    if plan.num_spills as usize > MAX_NODES {
        return false;
    }
    let n = b.node_count();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            (plan.num_spills as int) <= MAX_NODES,
            forall|t: int| 0 <= t < i as int ==> match #[trigger] plan.loc@[t] {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
            },
        decreases n - i,
    {
        match plan.loc[i] {
            AllocLoc::Reg(_) => {}
            AllocLoc::Spill(s) => {
                if s >= plan.num_spills {
                    assert(!match plan.loc@[i as int] {
                        AllocLoc::Reg(_) => true,
                        AllocLoc::Spill(sv) => (sv as int) < (plan.num_spills as int),
                    });
                    return false;
                }
            }
        }
        i = i + 1;
    }

    // Compute exact `last_use[0..n]` in a single linear pass.
    let mut last_use: [usize; MAX_NODES] = [0usize; MAX_NODES];
    let mut j0: usize = 0;
    while j0 < n
        invariant
            0 <= j0 <= n <= MAX_NODES,
            forall|t: int| 0 <= t < j0 as int ==> last_use@[t] as int == t,
        decreases n - j0,
    {
        last_use[j0] = j0;
        j0 = j0 + 1;
    }

    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
            forall|j: int| 0 <= j < n as int ==> j <= (last_use@[j] as int) && (last_use@[j] as int) < (n as int),
            forall|j: int| 0 <= j < n as int && (last_use@[j] as int) > j
                ==> node_uses(b.nodes_spec()[last_use@[j] as int], j),
            forall|j: int, kk: int| 0 <= j < kk < k as int && node_uses(b.nodes_spec()[kk], j)
                ==> (last_use@[j] as int) >= kk,
        decreases n - k,
    {
        let nd = match b.node_at(k) {
            Some(x) => x,
            None => ExprNode::Const(0u64),
        };
        proof {
            assert(nd == b.nodes_spec()[k as int]);
            assert(block_ir::node_wf_at(nd, k as int, b.read_mask_spec()));
        }
        proof {
            assert(block_ir::node_wf_at(nd, k as int, b.read_mask_spec()));
        }
        match nd {
            ExprNode::Const(_) | ExprNode::ReadCol(_) => {}
            ExprNode::Add(a, b_idx) | ExprNode::Sub(a, b_idx) | ExprNode::Mul(a, b_idx)
            | ExprNode::Xor(a, b_idx) | ExprNode::And(a, b_idx) | ExprNode::Or(a, b_idx)
            | ExprNode::Eq(a, b_idx) | ExprNode::Lt(a, b_idx) | ExprNode::Slt(a, b_idx) => {
                let au = a as usize;
                let bu = b_idx as usize;
                proof {
                    assert(au < k && bu < k);
                    assert(node_uses(b.nodes_spec()[k as int], au as int));
                    assert(node_uses(b.nodes_spec()[k as int], bu as int));
                }
                if k > last_use[au] {
                    last_use[au] = k;
                }
                if k > last_use[bu] {
                    last_use[bu] = k;
                }
            }
            ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => {
                let au = a as usize;
                proof {
                    assert(au < k);
                    assert(node_uses(b.nodes_spec()[k as int], au as int));
                }
                if k > last_use[au] {
                    last_use[au] = k;
                }
            }
            ExprNode::Select(c, t, f) => {
                let cu = c as usize;
                let tu = t as usize;
                let fu = f as usize;
                proof {
                    assert(cu < k && tu < k && fu < k);
                    assert(node_uses(b.nodes_spec()[k as int], cu as int));
                    assert(node_uses(b.nodes_spec()[k as int], tu as int));
                    assert(node_uses(b.nodes_spec()[k as int], fu as int));
                }
                if k > last_use[cu] {
                    last_use[cu] = k;
                }
                if k > last_use[tu] {
                    last_use[tu] = k;
                }
                if k > last_use[fu] {
                    last_use[fu] = k;
                }
            }
        }
        k = k + 1;
    }

    // Check pairwise non-interference against `last_use`.
    let mut j: usize = 0;
    while j < n
        invariant
            0 <= j <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            (plan.num_spills as int) <= MAX_NODES,
            forall|t: int| 0 <= t < n as int ==> match #[trigger] plan.loc@[t] {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
            },
            forall|t: int| 0 <= t < n as int ==> t <= (last_use@[t] as int) && (last_use@[t] as int) < (n as int),
            forall|t: int| 0 <= t < n as int && (last_use@[t] as int) > t
                ==> node_uses(b.nodes_spec()[last_use@[t] as int], t),
            forall|t: int, kk: int| 0 <= t < kk < n as int && node_uses(b.nodes_spec()[kk], t)
                ==> (last_use@[t] as int) >= kk,
            forall|jj: int, ii: int, kk: int|
                0 <= jj < j as int && jj < ii < kk < n as int && node_uses(b.nodes_spec()[kk], jj)
                    ==> plan.loc@[jj] != plan.loc@[ii],
        decreases n - j,
    {
        let mut ii: usize = j + 1;
        while ii < n
            invariant
                0 <= j < n <= MAX_NODES,
                j + 1 <= ii <= n,
                n as int == b.node_count_spec(),
                (plan.num_spills as int) <= MAX_NODES,
                forall|t: int| 0 <= t < n as int ==> match #[trigger] plan.loc@[t] {
                    AllocLoc::Reg(_) => true,
                    AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
                },
                forall|t: int| 0 <= t < n as int ==> t <= (last_use@[t] as int) && (last_use@[t] as int) < (n as int),
                forall|t: int| 0 <= t < n as int && (last_use@[t] as int) > t
                    ==> node_uses(b.nodes_spec()[last_use@[t] as int], t),
                forall|t: int, kk: int| 0 <= t < kk < n as int && node_uses(b.nodes_spec()[kk], t)
                    ==> (last_use@[t] as int) >= kk,
                forall|jj: int, i2: int, kk: int|
                    0 <= jj < j as int && jj < i2 < kk < n as int && node_uses(b.nodes_spec()[kk], jj)
                        ==> plan.loc@[jj] != plan.loc@[i2],
                forall|i2: int, kk: int|
                    (j as int) < i2 < ii as int && i2 < kk < n as int && node_uses(b.nodes_spec()[kk], j as int)
                        ==> plan.loc@[j as int] != plan.loc@[i2],
            decreases n - ii,
        {
            if last_use[j] > ii && alloc_loc_eq(plan.loc[j], plan.loc[ii]) {
                proof {
                    let kw = last_use@[j as int] as int;
                    assert((j as int) < (ii as int) && (ii as int) < kw && kw < (n as int));
                    assert(node_uses(b.nodes_spec()[kw], j as int));
                    assert(plan.loc@[j as int] == plan.loc@[ii as int]);
                }
                return false;
            }
            ii = ii + 1;
        }
        j = j + 1;
    }
    true
}

/// Trivially valid all-spill identity plan (`loc[i] = Spill(i)`, `num_spills = node_count`).
pub open spec fn spec_fallback_plan(b: BlockIr) -> RegPlan {
    RegPlan {
        loc: [
            AllocLoc::Spill(0), AllocLoc::Spill(1), AllocLoc::Spill(2), AllocLoc::Spill(3),
            AllocLoc::Spill(4), AllocLoc::Spill(5), AllocLoc::Spill(6), AllocLoc::Spill(7),
            AllocLoc::Spill(8), AllocLoc::Spill(9), AllocLoc::Spill(10), AllocLoc::Spill(11),
            AllocLoc::Spill(12), AllocLoc::Spill(13), AllocLoc::Spill(14), AllocLoc::Spill(15),
            AllocLoc::Spill(16), AllocLoc::Spill(17), AllocLoc::Spill(18), AllocLoc::Spill(19),
            AllocLoc::Spill(20), AllocLoc::Spill(21), AllocLoc::Spill(22), AllocLoc::Spill(23),
            AllocLoc::Spill(24), AllocLoc::Spill(25), AllocLoc::Spill(26), AllocLoc::Spill(27),
            AllocLoc::Spill(28), AllocLoc::Spill(29), AllocLoc::Spill(30), AllocLoc::Spill(31),
        ],
        num_spills: b.node_count_spec() as u8,
    }
}

pub fn fallback_plan(b: &BlockIr) -> (plan: RegPlan)
    ensures
        plan == spec_fallback_plan(*b),
        spec_validate_reg_plan(*b, plan),
{
    proof {
        b.lemma_block_wf();
        lemma_fallback_plan_valid(*b);
    }
    let n = b.node_count();
    RegPlan {
        loc: [
            AllocLoc::Spill(0), AllocLoc::Spill(1), AllocLoc::Spill(2), AllocLoc::Spill(3),
            AllocLoc::Spill(4), AllocLoc::Spill(5), AllocLoc::Spill(6), AllocLoc::Spill(7),
            AllocLoc::Spill(8), AllocLoc::Spill(9), AllocLoc::Spill(10), AllocLoc::Spill(11),
            AllocLoc::Spill(12), AllocLoc::Spill(13), AllocLoc::Spill(14), AllocLoc::Spill(15),
            AllocLoc::Spill(16), AllocLoc::Spill(17), AllocLoc::Spill(18), AllocLoc::Spill(19),
            AllocLoc::Spill(20), AllocLoc::Spill(21), AllocLoc::Spill(22), AllocLoc::Spill(23),
            AllocLoc::Spill(24), AllocLoc::Spill(25), AllocLoc::Spill(26), AllocLoc::Spill(27),
            AllocLoc::Spill(28), AllocLoc::Spill(29), AllocLoc::Spill(30), AllocLoc::Spill(31),
        ],
        num_spills: n as u8,
    }
}

proof fn lemma_fallback_plan_valid(b: BlockIr)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
    ensures
        spec_validate_reg_plan(b, spec_fallback_plan(b)),
{
    let p = spec_fallback_plan(b);
    assert forall|i: int| 0 <= i < MAX_NODES implies p.loc@[i] == AllocLoc::Spill(i as u8) by {
        // Constant 32-element array lookup.
    };
}

/// True iff `loc` is not held by any earlier node `j < i` whose `last_use > i`.
pub open spec fn spec_loc_free_at(
    b: BlockIr,
    locs: Seq<AllocLoc>,
    i: int,
    cand: AllocLoc,
) -> bool {
    forall|j: int| 0 <= j < i ==> !(locs[j] == cand && spec_last_use(b, j) > i)
}

/// Find smallest spill slot `s < num_spills` free at `i`, or `num_spills` if none.
pub open spec fn spec_first_free_spill(
    b: BlockIr,
    locs: Seq<AllocLoc>,
    i: int,
    num_spills: int,
    s: int,
) -> int
    decreases num_spills - s,
{
    if s >= num_spills {
        num_spills
    } else if spec_loc_free_at(b, locs, i, AllocLoc::Spill(s as u8)) {
        s
    } else {
        spec_first_free_spill(b, locs, i, num_spills, s + 1)
    }
}

/// Linear-scan + destination-coalescing heuristic for node `i`.
pub open spec fn spec_pick_loc_at(
    b: BlockIr,
    locs: Seq<AllocLoc>,
    i: int,
    num_spills: u8,
) -> (AllocLoc, u8) {
    let nd = b.nodes_spec()[i];
    let (pa_opt, pb_opt) = spec_pref_operands(nd);
    let pref_a: Option<RegId> = match pa_opt {
        Some(a) => if (a as int) < i {
            match locs[a as int] {
                AllocLoc::Reg(r) =>
                    if spec_loc_free_at(b, locs, i, AllocLoc::Reg(r)) { Some(r) } else { None },
                AllocLoc::Spill(_) => None,
            }
        } else { None },
        None => None,
    };
    let pref_b: Option<RegId> = match pb_opt {
        Some(b_idx) => if (b_idx as int) < i {
            match locs[b_idx as int] {
                AllocLoc::Reg(r) =>
                    if spec_loc_free_at(b, locs, i, AllocLoc::Reg(r)) { Some(r) } else { None },
                AllocLoc::Spill(_) => None,
            }
        } else { None },
        None => None,
    };
    match pref_a {
        Some(r) => (AllocLoc::Reg(r), num_spills),
        None => match pref_b {
            Some(r) => (AllocLoc::Reg(r), num_spills),
            None => if spec_loc_free_at(b, locs, i, AllocLoc::Reg(RegId::Rax)) {
                (AllocLoc::Reg(RegId::Rax), num_spills)
            } else if spec_loc_free_at(b, locs, i, AllocLoc::Reg(RegId::Rdx)) {
                (AllocLoc::Reg(RegId::Rdx), num_spills)
            } else if spec_loc_free_at(b, locs, i, AllocLoc::Reg(RegId::R11)) {
                (AllocLoc::Reg(RegId::R11), num_spills)
            } else {
                let s = spec_first_free_spill(b, locs, i, num_spills as int, 0);
                if s < (num_spills as int) {
                    (AllocLoc::Spill(s as u8), num_spills)
                } else if (num_spills as int) < MAX_NODES {
                    (AllocLoc::Spill(num_spills), (num_spills + 1) as u8)
                } else {
                    (AllocLoc::Spill(0u8), num_spills)
                }
            }
        }
    }
}

pub open spec fn spec_plan_prefix(b: BlockIr, k: int) -> (Seq<AllocLoc>, u8)
    decreases k,
{
    if k <= 0 {
        (Seq::new(MAX_NODES as nat, |_i: int| AllocLoc::Reg(RegId::Rax)), 0u8)
    } else {
        let (prev_locs, prev_spills) = spec_plan_prefix(b, k - 1);
        let (chosen, next_spills) = spec_pick_loc_at(b, prev_locs, k - 1, prev_spills);
        (prev_locs.update(k - 1, chosen), next_spills)
    }
}

pub open spec fn spec_plan_registers(b: BlockIr) -> RegPlan {
    let (locs, sp) = spec_plan_prefix(b, b.node_count_spec());
    RegPlan {
        loc: [
            locs[0], locs[1], locs[2], locs[3], locs[4], locs[5], locs[6], locs[7],
            locs[8], locs[9], locs[10], locs[11], locs[12], locs[13], locs[14], locs[15],
            locs[16], locs[17], locs[18], locs[19], locs[20], locs[21], locs[22], locs[23],
            locs[24], locs[25], locs[26], locs[27], locs[28], locs[29], locs[30], locs[31],
        ],
        num_spills: sp,
    }
}

/// Effective validated plan used by `spec_emit_block` and `emit_block_x86`:
/// CompCert translation-validation gate — uses `spec_plan_registers(b)` when
/// validated, otherwise falls back to the trivially valid all-spill plan.
pub open spec fn spec_effective_plan(b: BlockIr) -> RegPlan {
    let p = spec_plan_registers(b);
    if spec_validate_reg_plan(b, p) { p } else { spec_fallback_plan(b) }
}

proof fn lemma_effective_plan_valid(b: BlockIr)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
    ensures
        spec_validate_reg_plan(b, spec_effective_plan(b)),
{
    lemma_fallback_plan_valid(b);
}

fn is_loc_free_exec(
    locs: &[AllocLoc; MAX_NODES],
    last_use: &[usize; MAX_NODES],
    i: usize,
    cand: AllocLoc,
    Ghost(b): Ghost<BlockIr>,
) -> (free: bool)
    requires
        i <= MAX_NODES,
        forall|j: int| 0 <= j < i as int ==> last_use@[j] as int == spec_last_use(b, j),
    ensures
        free == spec_loc_free_at(b, locs@, i as int, cand),
{
    let mut j: usize = 0;
    while j < i
        invariant
            0 <= j <= i <= MAX_NODES,
            forall|t: int| 0 <= t < i as int ==> last_use@[t] as int == spec_last_use(b, t),
            forall|t: int| 0 <= t < j as int ==> !(locs@[t] == cand && spec_last_use(b, t) > i as int),
        decreases i - j,
    {
        if alloc_loc_eq(locs[j], cand) && last_use[j] > i {
            return false;
        }
        j = j + 1;
    }
    true
}

/// Gate 8 total linear-scan + coalescing register planner (matches `spec_plan_registers`).
pub fn plan_registers(b: &BlockIr) -> (plan: RegPlan)
    ensures
        plan.loc@ =~= spec_plan_registers(*b).loc@,
        plan.num_spills == spec_plan_registers(*b).num_spills,
{
    proof { b.lemma_block_wf(); }
    let n = b.node_count();

    // Compute exact `last_use[0..n]` matching `spec_last_use(*b, j)`.
    let mut last_use: [usize; MAX_NODES] = [0usize; MAX_NODES];
    let mut j0: usize = 0;
    while j0 < n
        invariant
            0 <= j0 <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
            forall|t: int| 0 <= t < j0 as int ==> last_use@[t] as int == spec_last_use(*b, t),
        decreases n - j0,
    {
        let mut lu: usize = j0;
        let mut found: bool = false;
        let mut k: usize = n;
        while k > j0 && !found
            invariant
                j0 <= k <= n <= MAX_NODES,
                n as int == b.node_count_spec(),
                block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
                !found ==> lu == j0 && spec_last_use_scan(b.nodes_spec(), n as int, j0 as int, k as int)
                    == spec_last_use(*b, j0 as int),
                found ==> lu as int == spec_last_use(*b, j0 as int),
            decreases (if found { 0int } else { k as int - j0 as int + 1 }),
        {
            let km1 = k - 1;
            let nd = match b.node_at(km1) {
                Some(x) => x,
                None => ExprNode::Const(0u64),
            };
            proof { assert(nd == b.nodes_spec()[km1 as int]); }
            let uses = node_uses_exec(nd, j0);
            if uses {
                lu = km1;
                found = true;
                proof {
                    assert(node_uses(b.nodes_spec()[km1 as int], j0 as int));
                    assert(spec_last_use_scan(b.nodes_spec(), n as int, j0 as int, k as int) == km1 as int);
                }
            } else {
                proof {
                    assert(!node_uses(b.nodes_spec()[km1 as int], j0 as int));
                }
                k = km1;
            }
        }
        proof {
            if !found {
                assert(k == j0);
                assert(spec_last_use_scan(b.nodes_spec(), n as int, j0 as int, k as int) == j0 as int);
            }
            assert(lu as int == spec_last_use(*b, j0 as int));
        }
        last_use[j0] = lu;
        j0 = j0 + 1;
    }

    let mut locs: [AllocLoc; MAX_NODES] = [AllocLoc::Reg(RegId::Rax); MAX_NODES];
    let mut num_spills: u8 = 0u8;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
            forall|t: int| 0 <= t < n as int ==> last_use@[t] as int == spec_last_use(*b, t),
            locs@ =~= spec_plan_prefix(*b, i as int).0,
            num_spills == spec_plan_prefix(*b, i as int).1,
            (num_spills as int) <= MAX_NODES,
        decreases n - i,
    {
        let nd = match b.node_at(i) {
            Some(x) => x,
            None => ExprNode::Const(0u64),
        };
        proof { assert(nd == b.nodes_spec()[i as int]); }

        let (pa_opt, pb_opt) = pref_operands_exec(nd);
        let pref_a: Option<RegId> = match pa_opt {
            Some(a) => if a < i {
                match locs[a] {
                    AllocLoc::Reg(r) =>
                        if is_loc_free_exec(&locs, &last_use, i, AllocLoc::Reg(r), Ghost(*b)) {
                            Some(r)
                        } else { None },
                    AllocLoc::Spill(_) => None,
                }
            } else { None },
            None => None,
        };
        let pref_b: Option<RegId> = match pb_opt {
            Some(b_idx) => if b_idx < i {
                match locs[b_idx] {
                    AllocLoc::Reg(r) =>
                        if is_loc_free_exec(&locs, &last_use, i, AllocLoc::Reg(r), Ghost(*b)) {
                            Some(r)
                        } else { None },
                    AllocLoc::Spill(_) => None,
                }
            } else { None },
            None => None,
        };

        let (chosen, next_spills): (AllocLoc, u8) = match pref_a {
            Some(r) => (AllocLoc::Reg(r), num_spills),
            None => match pref_b {
                Some(r) => (AllocLoc::Reg(r), num_spills),
                None => if is_loc_free_exec(&locs, &last_use, i, AllocLoc::Reg(RegId::Rax), Ghost(*b)) {
                    (AllocLoc::Reg(RegId::Rax), num_spills)
                } else if is_loc_free_exec(&locs, &last_use, i, AllocLoc::Reg(RegId::Rdx), Ghost(*b)) {
                    (AllocLoc::Reg(RegId::Rdx), num_spills)
                } else if is_loc_free_exec(&locs, &last_use, i, AllocLoc::Reg(RegId::R11), Ghost(*b)) {
                    (AllocLoc::Reg(RegId::R11), num_spills)
                } else {
                    let mut s: u8 = 0u8;
                    let mut s_found: bool = false;
                    while s < num_spills && !s_found
                        invariant
                            0 <= i < n <= MAX_NODES,
                            0 <= s <= num_spills <= MAX_NODES,
                            forall|t: int| 0 <= t < n as int ==> last_use@[t] as int == spec_last_use(*b, t),
                            !s_found ==> spec_first_free_spill(*b, locs@, i as int, num_spills as int, s as int)
                                == spec_first_free_spill(*b, locs@, i as int, num_spills as int, 0),
                            s_found ==> (s as int) < (num_spills as int)
                                && (s as int) == spec_first_free_spill(*b, locs@, i as int, num_spills as int, 0),
                        decreases (if s_found { 0int } else { num_spills as int - s as int + 1 }),
                    {
                        if is_loc_free_exec(&locs, &last_use, i, AllocLoc::Spill(s), Ghost(*b)) {
                            s_found = true;
                        } else {
                            s = s + 1;
                        }
                    }
                    proof {
                        if !s_found {
                            assert(s == num_spills);
                            assert(spec_first_free_spill(*b, locs@, i as int, num_spills as int, 0) == num_spills as int);
                        }
                    }
                    if s < num_spills {
                        (AllocLoc::Spill(s), num_spills)
                    } else if (num_spills as usize) < MAX_NODES {
                        (AllocLoc::Spill(num_spills), num_spills + 1)
                    } else {
                        (AllocLoc::Spill(0u8), num_spills)
                    }
                }
            }
        };

        proof {
            let sp_res = spec_pick_loc_at(*b, locs@, i as int, num_spills);
            assert(chosen == sp_res.0);
            assert(next_spills == sp_res.1);
        }
        locs[i] = chosen;
        num_spills = next_spills;
        proof {
            assert(locs@ =~= spec_plan_prefix(*b, i as int + 1).0);
            assert(num_spills == spec_plan_prefix(*b, i as int + 1).1);
        }
        i = i + 1;
    }

    RegPlan { loc: locs, num_spills }
}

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
/// - `rsp` is measured relative to initial `RSP0`, growing downward (`0` for 0-spill leaf blocks,
///   `-256` inside spilled blocks).
/// - `scratch` models the 32 8-byte stack slots `[RSP0 - 256, RSP0)`.
/// - `table` models the 4096-byte 8x64 `u64` column table at `[RCX]`.
pub struct X86State {
    pub rip: nat,
    pub rax: u64,
    pub rdx: u64,
    pub r8: u64,
    pub r9: u64,
    pub r10: u64,
    pub r11: u64,
    pub rsp: int,
    pub cf: bool,
    pub zf: bool,
    pub sf: bool,
    pub of: bool,
    /// Explicit flag-validity invariant (BL-002):
    ///   - `CMP` establishes exact `(cf, zf, sf, of)` and sets `flags_valid = true`.
    ///   - Flag-clobbering ALU/shift/RSP/loop-counter ops set `flags_valid = false`.
    ///   - Flag-preserving `MOV`/`SETcc`/`CMOVcc`/`JMP` preserve `flags_valid`.
    ///   - Flag-consuming `JAE`/`SETcc`/`CMOVcc` fault immediately if `!flags_valid`.
    pub flags_valid: bool,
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
    r11_0: u64,
    cf0: bool,
    zf0: bool,
    sf0: bool,
    of0: bool,
    flags_valid0: bool,
    scratch0: Seq<u64>,
) -> X86State {
    X86State {
        rip: 0nat,
        rax: rax0,
        rdx: nrows as u64,
        r8: r8_0,
        r9: r9_0,
        r10: r10_0,
        r11: r11_0,
        rsp: 0int,
        cf: cf0,
        zf: zf0,
        sf: sf0,
        of: of0,
        flags_valid: flags_valid0,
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
        0u64,
        false,
        false,
        false,
        false,
        false,
        Seq::new(MAX_NODES as nat, |_i: int| 0u64),
    )
}

pub open spec fn x86_fault(st: X86State) -> X86State {
    X86State { faulted: true, ..st }
}

pub open spec fn read_phys_reg(st: X86State, r: PhysReg) -> u64 {
    match r {
        PhysReg::Rax => st.rax,
        PhysReg::Rdx => st.rdx,
        PhysReg::R10 => st.r10,
        PhysReg::R11 => st.r11,
    }
}

pub open spec fn write_phys_reg(st: X86State, r: PhysReg, v: u64) -> X86State {
    match r {
        PhysReg::Rax => X86State { rax: v, ..st },
        PhysReg::Rdx => X86State { rdx: v, ..st },
        PhysReg::R10 => X86State { r10: v, ..st },
        PhysReg::R11 => X86State { r11: v, ..st },
    }
}

pub open spec fn read_alloc_loc(st: X86State, loc: AllocLoc) -> u64 {
    match loc {
        AllocLoc::Reg(r) => read_phys_reg(st, to_phys(r)),
        AllocLoc::Spill(s) => st.scratch[s as int],
    }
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

pub open spec fn spec_sign_bit(x: u64) -> bool {
    x >= 0x8000_0000_0000_0000u64
}

pub open spec fn spec_sub_sf(a: u64, b: u64) -> bool {
    spec_sign_bit(u64_sub(a, b))
}

pub open spec fn spec_sub_of(a: u64, b: u64) -> bool {
    (spec_sign_bit(a) != spec_sign_bit(b))
        && (spec_sign_bit(u64_sub(a, b)) != spec_sign_bit(a))
}

pub open spec fn spec_write_low_byte(old: u64, bit: bool) -> u64 {
    (old & 0xFFFF_FFFF_FFFF_FF00u64) | (if bit { 1u64 } else { 0u64 })
}

pub open spec fn spec_setcc_cond(op: CmpOp, st: X86State) -> bool {
    match op {
        CmpOp::Eq => st.zf,
        CmpOp::Lt => st.cf,
        CmpOp::Slt => st.sf != st.of,
    }
}

pub open spec fn spec_cmov_cond(cc: CmovCc, st: X86State) -> bool {
    match cc {
        CmovCc::E => st.zf,
        CmovCc::Ne => !st.zf,
    }
}

proof fn lemma_xor_sign_order(x: u64)
    ensures
        (x ^ 0x8000_0000_0000_0000u64) == (if x < 0x8000_0000_0000_0000u64 {
            (x + 0x8000_0000_0000_0000u64) as u64
        } else {
            (x - 0x8000_0000_0000_0000u64) as u64
        }),
{
    assert((x ^ 0x8000_0000_0000_0000u64) == (if x < 0x8000_0000_0000_0000u64 {
        add(x, 0x8000_0000_0000_0000u64)
    } else {
        sub(x, 0x8000_0000_0000_0000u64)
    })) by (bit_vector);
}

proof fn lemma_sub_sf_of_iff_slt(a: u64, b: u64)
    ensures
        (spec_sub_sf(a, b) != spec_sub_of(a, b)) <==> (u64_slt(a, b) == 1u64),
{
    lemma_xor_sign_order(a);
    lemma_xor_sign_order(b);
}

proof fn lemma_write_low_byte_zero(bit: bool)
    ensures
        spec_write_low_byte(0u64, bit) == (if bit { 1u64 } else { 0u64 }),
{
    assert((0u64 & 0xFFFF_FFFF_FFFF_FF00u64) | 0u64 == 0u64) by (bit_vector);
    assert((0u64 & 0xFFFF_FFFF_FFFF_FF00u64) | 1u64 == 1u64) by (bit_vector);
}

/// Stage B2 REX.W instruction step helper (shifts, `cmp`, `cmovcc`).
/// Factored into a dedicated helper so Stage B1 step proofs do not expand B2 branches.
pub open spec fn spec_step_x86_b2(
    code: Seq<u8>,
    st: X86State,
    p: int,
    op: u8,
    rex_r: u8,
    rex_x: u8,
    rex_b: u8,
) -> X86State {
    // 8. SHL / SHR / SAR r64, imm8 (4B: REX.W + C1 /4|/5|/7 ib, imm < 64)
    if rex_r == 0u8 && rex_x == 0u8 && op == 0xC1u8 && p + 4 <= code.len() {
        let modrm = code[p + 2];
        let ext = (modrm >> 3u8) & 7u8;
        let imm = code[p + 3];
        if (modrm & 0xC0u8) == 0xC0u8 && (ext == 4u8 || ext == 5u8 || ext == 7u8) && imm < 64u8 {
            match decode_phys_reg(rex_b, modrm & 7u8) {
                Some(dst) => {
                    let v = read_phys_reg(st, dst);
                    let res = if ext == 4u8 { u64_shl(v, imm) }
                        else if ext == 5u8 { u64_shr(v, imm) }
                        else { u64_sar(v, imm) };
                    write_phys_reg(X86State { rip: (p + 4) as nat, flags_valid: false, ..st }, dst, res)
                }
                None => x86_fault(st),
            }
        } else {
            x86_fault(st)
        }
    // 9. CMP r/m64, r64 (3B: REX.W + 39 /r, reg = rhs, rm = lhs)
    } else if rex_x == 0u8 && op == 0x39u8 && p + 3 <= code.len()
        && (code[p + 2] & 0xC0u8) == 0xC0u8
    {
        match (
            decode_phys_reg(rex_r, (code[p + 2] >> 3u8) & 7u8),
            decode_phys_reg(rex_b, code[p + 2] & 7u8),
        ) {
            (Some(rhs), Some(lhs)) => {
                let a = read_phys_reg(st, lhs);
                let b = read_phys_reg(st, rhs);
                X86State {
                    rip: (p + 3) as nat,
                    cf: a < b,
                    zf: a == b,
                    sf: spec_sub_sf(a, b),
                    of: spec_sub_of(a, b),
                    flags_valid: true,
                    ..st
                }
            }
            _ => x86_fault(st),
        }
    // 10. CMP r64, [rsp + slot*8] (8B: REX.W + 3B /r)
    } else if rex_x == 0u8 && rex_b == 0u8 && op == 0x3Bu8
        && p + 8 <= code.len()
        && (code[p + 2] & 0xC7u8) == 0x84u8 && code[p + 3] == 0x24u8
    {
        match decode_phys_reg(rex_r, (code[p + 2] >> 3u8) & 7u8) {
            Some(lhs) => {
                let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                let off = st.rsp + disp;
                if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                    && st.scratch.len() == MAX_NODES
                {
                    let slot = (off + FRAME_BYTES) / 8;
                    let a = read_phys_reg(st, lhs);
                    let b = st.scratch[slot];
                    X86State {
                        rip: (p + 8) as nat,
                        cf: a < b,
                        zf: a == b,
                        sf: spec_sub_sf(a, b),
                        of: spec_sub_of(a, b),
                        flags_valid: true,
                        ..st
                    }
                } else {
                    x86_fault(st)
                }
            }
            None => x86_fault(st),
        }
    // 11. CMP r64, 0 (4B: REX.W + 83 /7 00)
    } else if rex_r == 0u8 && rex_x == 0u8 && op == 0x83u8
        && p + 4 <= code.len()
        && (code[p + 2] & 0xF8u8) == 0xF8u8 && code[p + 3] == 0x00u8
    {
        match decode_phys_reg(rex_b, code[p + 2] & 7u8) {
            Some(reg) => {
                let a = read_phys_reg(st, reg);
                X86State {
                    rip: (p + 4) as nat,
                    cf: false,
                    zf: a == 0u64,
                    sf: spec_sign_bit(a),
                    of: false,
                    flags_valid: true,
                    ..st
                }
            }
            None => x86_fault(st),
        }
    // 12. CMOVE / CMOVNE r64, [rsp + slot*8] (9B: REX.W + 0F 44|45 /r)
    } else if rex_x == 0u8 && rex_b == 0u8 && op == 0x0Fu8
        && p + 9 <= code.len()
        && (code[p + 2] == 0x44u8 || code[p + 2] == 0x45u8)
        && (code[p + 3] & 0xC7u8) == 0x84u8 && code[p + 4] == 0x24u8
    {
        match decode_phys_reg(rex_r, (code[p + 3] >> 3u8) & 7u8) {
            Some(dst) => {
                let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 5));
                let off = st.rsp + disp;
                if st.flags_valid && -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                    && st.scratch.len() == MAX_NODES
                {
                    let slot = (off + FRAME_BYTES) / 8;
                    let cond = if code[p + 2] == 0x44u8 { st.zf } else { !st.zf };
                    if cond {
                        write_phys_reg(X86State { rip: (p + 9) as nat, ..st }, dst, st.scratch[slot])
                    } else {
                        X86State { rip: (p + 9) as nat, ..st }
                    }
                } else {
                    x86_fault(st)
                }
            }
            None => x86_fault(st),
        }
    // 13. CMOVE / CMOVNE r64, r64 (4B: REX.W + 0F 44|45 /r)
    } else if rex_x == 0u8 && op == 0x0Fu8
        && p + 4 <= code.len()
        && (code[p + 2] == 0x44u8 || code[p + 2] == 0x45u8)
        && (code[p + 3] & 0xC0u8) == 0xC0u8
    {
        match (
            decode_phys_reg(rex_r, (code[p + 3] >> 3u8) & 7u8),
            decode_phys_reg(rex_b, code[p + 3] & 7u8),
        ) {
            (Some(dst), Some(src)) => {
                if !st.flags_valid {
                    x86_fault(st)
                } else {
                    let cond = if code[p + 2] == 0x44u8 { st.zf } else { !st.zf };
                    if cond {
                        write_phys_reg(X86State { rip: (p + 4) as nat, ..st }, dst, read_phys_reg(st, src))
                    } else {
                        X86State { rip: (p + 4) as nat, ..st }
                    }
                }
            }
            _ => x86_fault(st),
        }
    } else {
        x86_fault(st)
    }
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
        if p < 0 || p >= code.len() {
            x86_fault(st)
        } else {
            let b0 = code[p];
            if b0 == 0x0Fu8 {
                if p + 2 <= code.len() && code[p + 1] == 0x0Bu8 {
                    X86State { rip: p as nat, halted: true, ..st }
                } else if p + 6 <= code.len() && code[p + 1] == 0x83u8 {
                    if !st.flags_valid {
                        x86_fault(st)
                    } else {
                        let next_ip = p + 6;
                        let tgt = next_ip + spec_sign_ext_i32(spec_read_u32_le(code, p + 2));
                        if !st.cf {
                            if 0 <= tgt && tgt < code.len() {
                                X86State { rip: tgt as nat, ..st }
                            } else {
                                x86_fault(st)
                            }
                        } else {
                            X86State { rip: next_ip as nat, ..st }
                        }
                    }
                } else {
                    x86_fault(st)
                }
            } else if b0 == 0xE9u8 {
                if p + 5 <= code.len() {
                    let next_ip = p + 5;
                    let tgt = next_ip + spec_sign_ext_i32(spec_read_u32_le(code, p + 1));
                    if 0 <= tgt && tgt < code.len() {
                        X86State { rip: tgt as nat, ..st }
                    } else {
                        x86_fault(st)
                    }
                } else {
                    x86_fault(st)
                }
            } else if 0x48u8 <= b0 && b0 <= 0x4Fu8 {
                if p + 2 > code.len() {
                    x86_fault(st)
                } else {
                    let op = code[p + 1];
                    let rex_r = (b0 >> 2u8) & 1u8;
                    let rex_x = (b0 >> 1u8) & 1u8;
                    let rex_b = b0 & 1u8;
                    // --- Fixed prologue / loop / epilogue instructions ---
                    if b0 == 0x48u8 && op == 0x81u8 && p + 7 <= code.len()
                        && (code[p + 2] == 0xECu8 || code[p + 2] == 0xC4u8)
                    {
                        let imm = spec_sign_ext_i32(spec_read_u32_le(code, p + 3));
                        if code[p + 2] == 0xECu8 {
                            X86State {
                                rip: (p + 7) as nat,
                                rsp: st.rsp - imm,
                                cf: spec_u64_mod(st.rsp) < spec_u64_mod(imm),
                                flags_valid: false,
                                ..st
                            }
                        } else {
                            X86State {
                                rip: (p + 7) as nat,
                                rsp: st.rsp + imm,
                                cf: spec_u64_mod(st.rsp) + spec_u64_mod(imm) >= 0x1_0000_0000_0000_0000int,
                                flags_valid: false,
                                ..st
                            }
                        }
                    } else if b0 == 0x49u8 && op == 0x89u8 && p + 3 <= code.len() && code[p + 2] == 0xD1u8 {
                        X86State { rip: (p + 3) as nat, r9: st.rdx, ..st }
                    } else if b0 == 0x49u8 && op == 0x83u8 && p + 4 <= code.len() && code[p + 2] == 0xC0u8 {
                        let imm = spec_sign_ext_i8_u64(code[p + 3]);
                        X86State {
                            rip: (p + 4) as nat,
                            r8: u64_add(st.r8, imm),
                            cf: spec_add_cf(st.r8, imm),
                            flags_valid: false,
                            ..st
                        }
                    } else if b0 == 0x4Du8 && p + 3 <= code.len() && op == 0x01u8 && code[p + 2] == 0xC9u8 {
                        X86State { rip: (p + 3) as nat, r9: u64_add(st.r9, st.r9), cf: spec_add_cf(st.r9, st.r9), flags_valid: false, ..st }
                    } else if b0 == 0x4Du8 && p + 3 <= code.len() && op == 0x31u8 && code[p + 2] == 0xC0u8 {
                        X86State { rip: (p + 3) as nat, r8: u64_xor(st.r8, st.r8), cf: false, flags_valid: false, ..st }
                    } else if b0 == 0x4Du8 && p + 3 <= code.len() && op == 0x39u8 && code[p + 2] == 0xC8u8 {
                        X86State {
                            rip: (p + 3) as nat,
                            cf: st.r8 < st.r9,
                            zf: st.r8 == st.r9,
                            sf: spec_sub_sf(st.r8, st.r9),
                            of: spec_sub_of(st.r8, st.r9),
                            flags_valid: true,
                            ..st
                        }
                    // --- Generalized PhysReg instructions ---
                    // 1. movabs r64, imm64 (10B)
                    } else if rex_r == 0u8 && rex_x == 0u8 && 0xB8u8 <= op && op <= 0xBFu8 && p + 10 <= code.len() {
                        match decode_phys_reg(rex_b, (op - 0xB8u8) as u8) {
                            Some(dst) => {
                                let imm = spec_read_u64_le(code, p + 2);
                                write_phys_reg(X86State { rip: (p + 10) as nat, ..st }, dst, imm)
                            }
                            None => x86_fault(st),
                        }
                    // 2. mov r64, [rcx + r8 + col*512] / mov [rcx + r8 + col*512], r64 (8B)
                    } else if rex_x == 1u8 && rex_b == 0u8 && (op == 0x8Bu8 || op == 0x89u8)
                        && p + 8 <= code.len()
                        && (code[p + 2] & 0xC7u8) == 0x84u8 && code[p + 3] == 0x01u8
                    {
                        match decode_phys_reg(rex_r, (code[p + 2] >> 3u8) & 7u8) {
                            Some(reg) => {
                                let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                                let r8i = st.r8 as int;
                                if disp % 512 == 0
                                    && 0 <= disp / 512 < MAX_COLS
                                    && r8i % 8 == 0
                                    && 0 <= r8i / 8 < MAX_ROWS
                                    && st.table.len() == MAX_COLS
                                    && st.table[disp / 512].len() == MAX_ROWS
                                {
                                    let col = disp / 512;
                                    let row = r8i / 8;
                                    if op == 0x8Bu8 {
                                        write_phys_reg(X86State { rip: (p + 8) as nat, ..st }, reg, st.table[col][row])
                                    } else {
                                        let new_col = st.table[col].update(row, read_phys_reg(st, reg));
                                        X86State {
                                            rip: (p + 8) as nat,
                                            table: st.table.update(col, new_col),
                                            ..st
                                        }
                                    }
                                } else {
                                    x86_fault(st)
                                }
                            }
                            None => x86_fault(st),
                        }
                    // 3. mov r64, [rsp + slot*8] / mov [rsp + slot*8], r64 (8B)
                    } else if rex_x == 0u8 && rex_b == 0u8 && (op == 0x8Bu8 || op == 0x89u8)
                        && p + 8 <= code.len()
                        && (code[p + 2] & 0xC7u8) == 0x84u8 && code[p + 3] == 0x24u8
                    {
                        match decode_phys_reg(rex_r, (code[p + 2] >> 3u8) & 7u8) {
                            Some(reg) => {
                                let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                                let off = st.rsp + disp;
                                if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                                    && st.scratch.len() == MAX_NODES
                                {
                                    let slot = (off + FRAME_BYTES) / 8;
                                    if op == 0x8Bu8 {
                                        write_phys_reg(X86State { rip: (p + 8) as nat, ..st }, reg, st.scratch[slot])
                                    } else {
                                        X86State {
                                            rip: (p + 8) as nat,
                                            scratch: st.scratch.update(slot, read_phys_reg(st, reg)),
                                            ..st
                                        }
                                    }
                                } else {
                                    x86_fault(st)
                                }
                            }
                            None => x86_fault(st),
                        }
                    // 4. ALU r64, [rsp + slot*8] (8B)
                    } else if rex_x == 0u8 && rex_b == 0u8
                        && (op == 0x03u8 || op == 0x2Bu8 || op == 0x33u8 || op == 0x23u8 || op == 0x0Bu8)
                        && p + 8 <= code.len()
                        && (code[p + 2] & 0xC7u8) == 0x84u8 && code[p + 3] == 0x24u8
                    {
                        match decode_phys_reg(rex_r, (code[p + 2] >> 3u8) & 7u8) {
                            Some(dst) => {
                                let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 4));
                                let off = st.rsp + disp;
                                if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                                    && st.scratch.len() == MAX_NODES
                                {
                                    let slot = (off + FRAME_BYTES) / 8;
                                    let lhs = read_phys_reg(st, dst);
                                    let rhs = st.scratch[slot];
                                    let res = if op == 0x03u8 { u64_add(lhs, rhs) }
                                        else if op == 0x2Bu8 { u64_sub(lhs, rhs) }
                                        else if op == 0x33u8 { u64_xor(lhs, rhs) }
                                        else if op == 0x23u8 { u64_and(lhs, rhs) }
                                        else { u64_or(lhs, rhs) };
                                    let cf = if op == 0x03u8 { spec_add_cf(lhs, rhs) }
                                        else if op == 0x2Bu8 { lhs < rhs }
                                        else { false };
                                    write_phys_reg(X86State { rip: (p + 8) as nat, cf, flags_valid: false, ..st }, dst, res)
                                } else {
                                    x86_fault(st)
                                }
                            }
                            None => x86_fault(st),
                        }
                    // 5. imul r64, [rsp + slot*8] (9B)
                    } else if rex_x == 0u8 && rex_b == 0u8 && op == 0x0Fu8
                        && p + 9 <= code.len() && code[p + 2] == 0xAFu8
                        && (code[p + 3] & 0xC7u8) == 0x84u8 && code[p + 4] == 0x24u8
                    {
                        match decode_phys_reg(rex_r, (code[p + 3] >> 3u8) & 7u8) {
                            Some(dst) => {
                                let disp = spec_sign_ext_i32(spec_read_u32_le(code, p + 5));
                                let off = st.rsp + disp;
                                if -FRAME_BYTES <= off && off < 0 && off % 8 == 0
                                    && st.scratch.len() == MAX_NODES
                                {
                                    let slot = (off + FRAME_BYTES) / 8;
                                    let lhs = read_phys_reg(st, dst);
                                    let rhs = st.scratch[slot];
                                    write_phys_reg(
                                        X86State { rip: (p + 9) as nat, cf: spec_imul_cf(lhs, rhs), flags_valid: false, ..st },
                                        dst,
                                        u64_mul(lhs, rhs),
                                    )
                                } else {
                                    x86_fault(st)
                                }
                            }
                            None => x86_fault(st),
                        }
                    // 6. imul r64, r64 (4B: reg = dst, rm = src)
                    } else if rex_x == 0u8 && op == 0x0Fu8
                        && p + 4 <= code.len() && code[p + 2] == 0xAFu8
                        && (code[p + 3] & 0xC0u8) == 0xC0u8
                    {
                        match (
                            decode_phys_reg(rex_r, (code[p + 3] >> 3u8) & 7u8),
                            decode_phys_reg(rex_b, code[p + 3] & 7u8),
                        ) {
                            (Some(dst), Some(src)) => {
                                let lhs = read_phys_reg(st, dst);
                                let rhs = read_phys_reg(st, src);
                                write_phys_reg(
                                    X86State { rip: (p + 4) as nat, cf: spec_imul_cf(lhs, rhs), flags_valid: false, ..st },
                                    dst,
                                    u64_mul(lhs, rhs),
                                )
                            }
                            _ => x86_fault(st),
                        }
                    // 7. mov / ALU r64, r64 (3B: reg = src, rm = dst)
                    } else if rex_x == 0u8
                        && (op == 0x89u8 || op == 0x01u8 || op == 0x29u8 || op == 0x31u8 || op == 0x21u8 || op == 0x09u8)
                        && p + 3 <= code.len() && (code[p + 2] & 0xC0u8) == 0xC0u8
                    {
                        match (
                            decode_phys_reg(rex_r, (code[p + 2] >> 3u8) & 7u8),
                            decode_phys_reg(rex_b, code[p + 2] & 7u8),
                        ) {
                            (Some(src), Some(dst)) => {
                                if op == 0x89u8 {
                                    write_phys_reg(X86State { rip: (p + 3) as nat, ..st }, dst, read_phys_reg(st, src))
                                } else {
                                    let lhs = read_phys_reg(st, dst);
                                    let rhs = read_phys_reg(st, src);
                                    let res = if op == 0x01u8 { u64_add(lhs, rhs) }
                                        else if op == 0x29u8 { u64_sub(lhs, rhs) }
                                        else if op == 0x31u8 { u64_xor(lhs, rhs) }
                                        else if op == 0x21u8 { u64_and(lhs, rhs) }
                                        else { u64_or(lhs, rhs) };
                                    let cf = if op == 0x01u8 { spec_add_cf(lhs, rhs) }
                                        else if op == 0x29u8 { lhs < rhs }
                                        else { false };
                                    write_phys_reg(X86State { rip: (p + 3) as nat, cf, flags_valid: false, ..st }, dst, res)
                                }
                            }
                            _ => x86_fault(st),
                        }
                    } else {
                        spec_step_x86_b2(code, st, p, op, rex_r, rex_x, rex_b)
                    }
                }
            } else if b0 == 0x40u8 || b0 == 0x41u8 {
                // Stage B2: SETE / SETB / SETL r8 (4B: REX(0x40|0x41) + 0F 94|92|9C C0..C7)
                if p + 4 <= code.len() && code[p + 1] == 0x0Fu8
                    && (code[p + 2] == 0x94u8 || code[p + 2] == 0x92u8 || code[p + 2] == 0x9Cu8)
                    && (code[p + 3] & 0xF8u8) == 0xC0u8
                {
                    match decode_phys_reg(b0 & 1u8, code[p + 3] & 7u8) {
                        Some(dst) => {
                            if !st.flags_valid {
                                x86_fault(st)
                            } else {
                                let cond = if code[p + 2] == 0x94u8 {
                                    st.zf
                                } else if code[p + 2] == 0x92u8 {
                                    st.cf
                                } else {
                                    st.sf != st.of
                                };
                                let nv = spec_write_low_byte(read_phys_reg(st, dst), cond);
                                write_phys_reg(X86State { rip: (p + 4) as nat, ..st }, dst, nv)
                            }
                        }
                        None => x86_fault(st),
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
// Section 3: Parameterized Spec Instruction Encodings & Block Lowering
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

pub open spec fn insn_movabs_reg(r: PhysReg, v: u64) -> Seq<u8> {
    seq![
        rex_w_b(r), movabs_op(r),
        u64_b0(v), u64_b1(v), u64_b2(v), u64_b3(v),
        u64_b4(v), u64_b5(v), u64_b6(v), u64_b7(v),
    ]
}

pub open spec fn insn_load_col_reg(r: PhysReg, col: nat) -> Seq<u8> {
    let d = (col * 512) as u32;
    seq![rex_w_r_x(r), 0x8Bu8, modrm_sib_disp32(r), 0x01u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_store_col_reg(r: PhysReg, col: nat) -> Seq<u8> {
    let d = (col * 512) as u32;
    seq![rex_w_r_x(r), 0x89u8, modrm_sib_disp32(r), 0x01u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_store_spill(r: PhysReg, slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![rex_w_r(r), 0x89u8, modrm_sib_disp32(r), 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_load_spill(r: PhysReg, slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![rex_w_r(r), 0x8Bu8, modrm_sib_disp32(r), 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_mov_reg(dst: PhysReg, src: PhysReg) -> Seq<u8> {
    seq![rex_w_rb(src, dst), 0x89u8, modrm_reg_rm(src, dst)]
}

pub open spec fn insn_alu_reg(op: BinAluOp, dst: PhysReg, src: PhysReg) -> Seq<u8> {
    match op {
        BinAluOp::Mul => seq![rex_w_rb(dst, src), 0x0Fu8, 0xAFu8, modrm_reg_rm(dst, src)],
        _ => seq![rex_w_rb(src, dst), bin_op_r_to_rm(op), modrm_reg_rm(src, dst)],
    }
}

pub open spec fn insn_alu_spill(op: BinAluOp, dst: PhysReg, slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    match op {
        BinAluOp::Mul => seq![
            rex_w_r(dst), 0x0Fu8, 0xAFu8, modrm_sib_disp32(dst), 0x24u8,
            u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d),
        ],
        _ => seq![
            rex_w_r(dst), bin_op_rm_to_r(op), modrm_sib_disp32(dst), 0x24u8,
            u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d),
        ],
    }
}

/// Always 1 instruction: loads `src: AllocLoc` into physical register `dst`.
pub open spec fn insn_load_loc(dst: PhysReg, src: AllocLoc) -> Seq<u8> {
    match src {
        AllocLoc::Reg(sr) => insn_mov_reg(dst, to_phys(sr)),
        AllocLoc::Spill(slot) => insn_load_spill(dst, slot as nat),
    }
}

/// Always 1 instruction: computes `dst = dst op src`.
pub open spec fn insn_alu_loc(op: BinAluOp, dst: PhysReg, src: AllocLoc) -> Seq<u8> {
    match src {
        AllocLoc::Reg(sr) => insn_alu_reg(op, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => insn_alu_spill(op, dst, slot as nat),
    }
}

pub open spec fn insn_shift_reg(op: ShiftOp, dst: PhysReg, imm: u8) -> Seq<u8> {
    seq![rex_w_b(dst), 0xC1u8, shift_op_modrm(op, dst), imm]
}

pub open spec fn insn_cmp_reg(lhs: PhysReg, rhs: PhysReg) -> Seq<u8> {
    seq![rex_w_rb(rhs, lhs), 0x39u8, modrm_reg_rm(rhs, lhs)]
}

pub open spec fn insn_cmp_spill(lhs: PhysReg, slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![rex_w_r(lhs), 0x3Bu8, modrm_sib_disp32(lhs), 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_cmp_loc(lhs: PhysReg, rhs: AllocLoc) -> Seq<u8> {
    match rhs {
        AllocLoc::Reg(sr) => insn_cmp_reg(lhs, to_phys(sr)),
        AllocLoc::Spill(slot) => insn_cmp_spill(lhs, slot as nat),
    }
}

pub open spec fn insn_cmp_zero_reg(reg: PhysReg) -> Seq<u8> {
    seq![rex_w_b(reg), 0x83u8, (0xF8u8 + phys_reg_low(reg)) as u8, 0x00u8]
}

pub open spec fn insn_setcc_reg(op: CmpOp, dst: PhysReg) -> Seq<u8> {
    seq![rex_b_no_w(dst), 0x0Fu8, cmp_op_setcc(op), (0xC0u8 + phys_reg_low(dst)) as u8]
}

pub open spec fn insn_cmov_reg(cc: CmovCc, dst: PhysReg, src: PhysReg) -> Seq<u8> {
    seq![rex_w_rb(dst, src), 0x0Fu8, cmov_cc_op(cc), modrm_reg_rm(dst, src)]
}

pub open spec fn insn_cmov_spill(cc: CmovCc, dst: PhysReg, slot: nat) -> Seq<u8> {
    let d = (slot * 8) as u32;
    seq![rex_w_r(dst), 0x0Fu8, cmov_cc_op(cc), modrm_sib_disp32(dst), 0x24u8, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]
}

pub open spec fn insn_cmov_loc(cc: CmovCc, dst: PhysReg, src: AllocLoc) -> Seq<u8> {
    match src {
        AllocLoc::Reg(sr) => insn_cmov_reg(cc, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => insn_cmov_spill(cc, dst, slot as nat),
    }
}

pub open spec fn spec_emit_shift_bytes(op: ShiftOp, dst: AllocLoc, a_loc: AllocLoc, imm: u8) -> Seq<u8> {
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if a_loc == dst {
                insn_shift_reg(op, d, imm)
            } else {
                insn_load_loc(d, a_loc) + insn_shift_reg(op, d, imm)
            }
        }
        AllocLoc::Spill(ds) => {
            insn_load_loc(PhysReg::R10, a_loc)
                + insn_shift_reg(op, PhysReg::R10, imm)
                + insn_store_spill(PhysReg::R10, ds as nat)
        }
    }
}

pub open spec fn spec_emit_shift_insns(dst: AllocLoc, a_loc: AllocLoc) -> nat {
    match dst {
        AllocLoc::Reg(_) => if a_loc == dst { 1nat } else { 2nat },
        AllocLoc::Spill(_) => 3nat,
    }
}

pub open spec fn spec_emit_cmp_prefix_bytes(a_loc: AllocLoc, b_loc: AllocLoc) -> Seq<u8> {
    match a_loc {
        AllocLoc::Reg(ar) => insn_cmp_loc(to_phys(ar), b_loc),
        AllocLoc::Spill(aslot) => insn_load_spill(PhysReg::R10, aslot as nat) + insn_cmp_loc(PhysReg::R10, b_loc),
    }
}

pub open spec fn spec_emit_cmp_prefix_insns(a_loc: AllocLoc) -> nat {
    match a_loc {
        AllocLoc::Reg(_) => 1nat,
        AllocLoc::Spill(_) => 2nat,
    }
}

pub open spec fn spec_emit_cmp_suffix_bytes(op: CmpOp, dst: AllocLoc) -> Seq<u8> {
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            insn_movabs_reg(d, 0u64) + insn_setcc_reg(op, d)
        }
        AllocLoc::Spill(ds) => {
            insn_movabs_reg(PhysReg::R10, 0u64)
                + insn_setcc_reg(op, PhysReg::R10)
                + insn_store_spill(PhysReg::R10, ds as nat)
        }
    }
}

pub open spec fn spec_emit_cmp_suffix_insns(dst: AllocLoc) -> nat {
    match dst {
        AllocLoc::Reg(_) => 2nat,
        AllocLoc::Spill(_) => 3nat,
    }
}

pub open spec fn spec_emit_cmp_bytes(op: CmpOp, dst: AllocLoc, a_loc: AllocLoc, b_loc: AllocLoc) -> Seq<u8> {
    spec_emit_cmp_prefix_bytes(a_loc, b_loc) + spec_emit_cmp_suffix_bytes(op, dst)
}

pub open spec fn spec_emit_cmp_insns(dst: AllocLoc, a_loc: AllocLoc) -> nat {
    spec_emit_cmp_prefix_insns(a_loc) + spec_emit_cmp_suffix_insns(dst)
}

pub open spec fn spec_emit_select_prefix_bytes(c_loc: AllocLoc) -> Seq<u8> {
    match c_loc {
        AllocLoc::Reg(cr) => insn_cmp_zero_reg(to_phys(cr)),
        AllocLoc::Spill(cslot) => insn_load_spill(PhysReg::R10, cslot as nat) + insn_cmp_zero_reg(PhysReg::R10),
    }
}

pub open spec fn spec_emit_select_prefix_insns(c_loc: AllocLoc) -> nat {
    match c_loc {
        AllocLoc::Reg(_) => 1nat,
        AllocLoc::Spill(_) => 2nat,
    }
}

pub open spec fn spec_emit_select_suffix_bytes(dst: AllocLoc, t_loc: AllocLoc, f_loc: AllocLoc) -> Seq<u8> {
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if t_loc == dst {
                insn_cmov_loc(CmovCc::E, d, f_loc)
            } else if f_loc == dst {
                insn_cmov_loc(CmovCc::Ne, d, t_loc)
            } else {
                insn_load_loc(d, f_loc) + insn_cmov_loc(CmovCc::Ne, d, t_loc)
            }
        }
        AllocLoc::Spill(ds) => {
            insn_load_loc(PhysReg::R10, f_loc)
                + insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc)
                + insn_store_spill(PhysReg::R10, ds as nat)
        }
    }
}

pub open spec fn spec_emit_select_suffix_insns(dst: AllocLoc, t_loc: AllocLoc, f_loc: AllocLoc) -> nat {
    match dst {
        AllocLoc::Reg(_) => if t_loc == dst || f_loc == dst { 1nat } else { 2nat },
        AllocLoc::Spill(_) => 3nat,
    }
}

pub open spec fn spec_emit_select_bytes(dst: AllocLoc, c_loc: AllocLoc, t_loc: AllocLoc, f_loc: AllocLoc) -> Seq<u8> {
    spec_emit_select_prefix_bytes(c_loc) + spec_emit_select_suffix_bytes(dst, t_loc, f_loc)
}

pub open spec fn spec_emit_select_insns(dst: AllocLoc, c_loc: AllocLoc, t_loc: AllocLoc, f_loc: AllocLoc) -> nat {
    spec_emit_select_prefix_insns(c_loc) + spec_emit_select_suffix_insns(dst, t_loc, f_loc)
}

pub open spec fn spec_has_frame(plan: RegPlan) -> bool {
    plan.num_spills > 0u8
}

pub open spec fn spec_prologue_plan(has_frame: bool) -> Seq<u8> {
    let core = seq![
        0x49u8, 0x89u8, 0xD1u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x31u8, 0xC0u8,
    ];
    if has_frame {
        insn_sub_rsp_256() + core
    } else {
        core
    }
}

pub open spec fn spec_prologue_insns(has_frame: bool) -> nat {
    if has_frame { 6nat } else { 5nat }
}

pub open spec fn spec_loop_hdr_pos(has_frame: bool) -> int {
    if has_frame { 22 } else { 15 }
}

pub open spec fn spec_body_start(has_frame: bool) -> int {
    spec_loop_hdr_pos(has_frame) + LOOP_HDR_LEN
}

pub open spec fn spec_store_out_plan(wcol: nat, root_loc: AllocLoc) -> Seq<u8> {
    match root_loc {
        AllocLoc::Reg(r) => insn_store_col_reg(to_phys(r), wcol),
        AllocLoc::Spill(s) => insn_load_spill(PhysReg::R10, s as nat) + insn_store_col_reg(PhysReg::R10, wcol),
    }
}

pub open spec fn spec_store_out_insns(root_loc: AllocLoc) -> nat {
    match root_loc {
        AllocLoc::Reg(_) => 1nat,
        AllocLoc::Spill(_) => 2nat,
    }
}

pub open spec fn spec_epilogue_plan(has_frame: bool) -> Seq<u8> {
    if has_frame {
        insn_add_rsp_256() + insn_ud2()
    } else {
        insn_ud2()
    }
}

pub open spec fn spec_epilogue_insns(has_frame: bool) -> nat {
    if has_frame { 2nat } else { 1nat }
}

/// Emit register-allocated x86-64 sequence for node `idx` under `plan`.
pub open spec fn spec_emit_node_plan(node: ExprNode, plan: RegPlan, idx: int) -> Seq<u8> {
    let dst = plan.loc@[idx];
    match node {
        ExprNode::Const(v) => match dst {
            AllocLoc::Reg(dr) => insn_movabs_reg(to_phys(dr), v),
            AllocLoc::Spill(ds) => insn_movabs_reg(PhysReg::R10, v) + insn_store_spill(PhysReg::R10, ds as nat),
        },
        ExprNode::ReadCol(c) => match dst {
            AllocLoc::Reg(dr) => insn_load_col_reg(to_phys(dr), c as nat),
            AllocLoc::Spill(ds) => insn_load_col_reg(PhysReg::R10, c as nat) + insn_store_spill(PhysReg::R10, ds as nat),
        },
        ExprNode::Shl(a, imm) => spec_emit_shift_bytes(ShiftOp::Shl, dst, plan.loc@[a as int], imm),
        ExprNode::Shr(a, imm) => spec_emit_shift_bytes(ShiftOp::Shr, dst, plan.loc@[a as int], imm),
        ExprNode::Sar(a, imm) => spec_emit_shift_bytes(ShiftOp::Sar, dst, plan.loc@[a as int], imm),
        ExprNode::Eq(a, b_idx) => spec_emit_cmp_bytes(CmpOp::Eq, dst, plan.loc@[a as int], plan.loc@[b_idx as int]),
        ExprNode::Lt(a, b_idx) => spec_emit_cmp_bytes(CmpOp::Lt, dst, plan.loc@[a as int], plan.loc@[b_idx as int]),
        ExprNode::Slt(a, b_idx) => spec_emit_cmp_bytes(CmpOp::Slt, dst, plan.loc@[a as int], plan.loc@[b_idx as int]),
        ExprNode::Select(c, t, f) => spec_emit_select_bytes(dst, plan.loc@[c as int], plan.loc@[t as int], plan.loc@[f as int]),
        _ => match node_bin_parts(node) {
            Some((op, a, b_idx)) => {
                let a_loc = plan.loc@[a as int];
                let b_loc = plan.loc@[b_idx as int];
                match dst {
                    AllocLoc::Reg(dr) => {
                        let d = to_phys(dr);
                        if a_loc == dst {
                            insn_alu_loc(op, d, b_loc)
                        } else if b_loc == dst && bin_op_comm(op) {
                            insn_alu_loc(op, d, a_loc)
                        } else if b_loc == dst {
                            // Anti-dependent non-commutative Sub: dst == b_loc != a_loc
                            insn_load_loc(PhysReg::R10, a_loc)
                                + insn_alu_reg(op, PhysReg::R10, d)
                                + insn_mov_reg(d, PhysReg::R10)
                        } else {
                            insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)
                        }
                    }
                    AllocLoc::Spill(ds) => {
                        insn_load_loc(PhysReg::R10, a_loc)
                            + insn_alu_loc(op, PhysReg::R10, b_loc)
                            + insn_store_spill(PhysReg::R10, ds as nat)
                    }
                }
            }
            None => Seq::empty(),
        },
    }
}

pub open spec fn spec_node_insns_plan(node: ExprNode, plan: RegPlan, idx: int) -> nat {
    let dst = plan.loc@[idx];
    match node {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => match dst {
            AllocLoc::Reg(_) => 1nat,
            AllocLoc::Spill(_) => 2nat,
        },
        ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) =>
            spec_emit_shift_insns(dst, plan.loc@[a as int]),
        ExprNode::Eq(a, _) | ExprNode::Lt(a, _) | ExprNode::Slt(a, _) =>
            spec_emit_cmp_insns(dst, plan.loc@[a as int]),
        ExprNode::Select(c, t, f) =>
            spec_emit_select_insns(dst, plan.loc@[c as int], plan.loc@[t as int], plan.loc@[f as int]),
        _ => match node_bin_parts(node) {
            Some((op, a, b_idx)) => {
                let a_loc = plan.loc@[a as int];
                let b_loc = plan.loc@[b_idx as int];
                match dst {
                    AllocLoc::Reg(_) => {
                        if a_loc == dst {
                            1nat
                        } else if b_loc == dst && bin_op_comm(op) {
                            1nat
                        } else if b_loc == dst {
                            3nat
                        } else {
                            2nat
                        }
                    }
                    AllocLoc::Spill(_) => 3nat,
                }
            }
            None => 0nat,
        },
    }
}

pub open spec fn spec_emit_nodes_plan(nodes: Seq<ExprNode>, plan: RegPlan, k: int) -> Seq<u8>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        spec_emit_nodes_plan(nodes, plan, k - 1) + spec_emit_node_plan(nodes[k - 1], plan, k - 1)
    }
}

pub open spec fn spec_nodes_insns_plan(nodes: Seq<ExprNode>, plan: RegPlan, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0nat
    } else {
        spec_nodes_insns_plan(nodes, plan, k - 1) + spec_node_insns_plan(nodes[k - 1], plan, k - 1)
    }
}

pub open spec fn spec_node_offset_plan(nodes: Seq<ExprNode>, plan: RegPlan, k: int) -> int {
    spec_body_start(spec_has_frame(plan)) + spec_emit_nodes_plan(nodes, plan, k).len()
}

pub open spec fn spec_store_out_pos_plan(b: BlockIr, plan: RegPlan) -> int {
    spec_node_offset_plan(b.nodes_spec(), plan, b.node_count_spec())
}

pub open spec fn spec_root_loc(b: BlockIr, plan: RegPlan) -> AllocLoc {
    plan.loc@[b.node_count_spec() - 1]
}

pub open spec fn spec_latch_pos_plan(b: BlockIr, plan: RegPlan) -> int {
    spec_store_out_pos_plan(b, plan) + spec_store_out_plan(b.write_col_spec() as nat, spec_root_loc(b, plan)).len()
}

pub open spec fn spec_epilogue_pos_plan(b: BlockIr, plan: RegPlan) -> int {
    spec_latch_pos_plan(b, plan) + LATCH_LEN
}

pub open spec fn spec_jae_rel_plan(b: BlockIr, plan: RegPlan) -> u32 {
    (spec_epilogue_pos_plan(b, plan) - spec_body_start(spec_has_frame(plan))) as u32
}

pub open spec fn spec_jmp_rel_plan(b: BlockIr, plan: RegPlan) -> u32 {
    (0x1_0000_0000int + spec_loop_hdr_pos(spec_has_frame(plan)) - spec_epilogue_pos_plan(b, plan)) as u32
}

#[verifier::opaque]
pub open spec fn spec_emit_block_with_plan(b: BlockIr, plan: RegPlan) -> Seq<u8> {
    let hf = spec_has_frame(plan);
    spec_prologue_plan(hf)
        + insn_cmp_r8_r9()
        + insn_jae_rel32(spec_jae_rel_plan(b, plan))
        + spec_emit_nodes_plan(b.nodes_spec(), plan, b.node_count_spec())
        + spec_store_out_plan(b.write_col_spec() as nat, spec_root_loc(b, plan))
        + insn_add_r8_8()
        + insn_jmp_rel32(spec_jmp_rel_plan(b, plan))
        + spec_epilogue_plan(hf)
}

pub open spec fn spec_block_insn_count_plan(b: BlockIr, plan: RegPlan) -> nat {
    let hf = spec_has_frame(plan);
    spec_prologue_insns(hf)
        + 2nat // cmp + jae
        + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
        + spec_store_out_insns(spec_root_loc(b, plan))
        + 2nat // add r8,8 + jmp
        + spec_epilogue_insns(hf)
}

pub open spec fn spec_block_steps_plan(b: BlockIr, plan: RegPlan, nrows: nat) -> nat {
    let hf = spec_has_frame(plan);
    let row_steps = 4nat
        + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
        + spec_store_out_insns(spec_root_loc(b, plan));
    spec_prologue_insns(hf) + nrows * row_steps + 2nat + spec_epilogue_insns(hf)
}

pub open spec fn spec_emit_block(b: BlockIr) -> Seq<u8> {
    spec_emit_block_with_plan(b, spec_effective_plan(b))
}

pub open spec fn spec_block_insn_count(b: BlockIr) -> nat {
    spec_block_insn_count_plan(b, spec_effective_plan(b))
}

pub open spec fn spec_block_steps(b: BlockIr, nrows: nat) -> nat {
    spec_block_steps_plan(b, spec_effective_plan(b), nrows)
}

#[verifier::opaque]
pub open spec fn spec_fixed_steps_plan(plan: RegPlan) -> nat {
    let hf = spec_has_frame(plan);
    spec_prologue_insns(hf) + 2nat + spec_epilogue_insns(hf)
}

#[verifier::opaque]
pub open spec fn spec_row_steps_plan(b: BlockIr, plan: RegPlan) -> nat {
    4nat
        + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
        + spec_store_out_insns(spec_root_loc(b, plan))
}

#[verifier::opaque]
pub open spec fn spec_block_fixed_steps(b: BlockIr) -> nat {
    spec_fixed_steps_plan(spec_effective_plan(b))
}

#[verifier::opaque]
pub open spec fn spec_block_row_steps(b: BlockIr) -> nat {
    spec_row_steps_plan(b, spec_effective_plan(b))
}

pub proof fn lemma_block_steps_split(b: BlockIr, nrows: nat)
    ensures
        spec_block_steps(b, nrows) == spec_block_fixed_steps(b) + nrows * spec_block_row_steps(b),
        spec_block_insn_count(b) + 2nat == spec_block_fixed_steps(b) + spec_block_row_steps(b),
        spec_block_fixed_steps(b) == if spec_has_frame(spec_effective_plan(b)) { 10nat } else { 8nat },
        spec_block_row_steps(b) >= 5nat,
{
    reveal(spec_fixed_steps_plan);
    reveal(spec_row_steps_plan);
    reveal(spec_block_fixed_steps);
    reveal(spec_block_row_steps);
}

pub proof fn lemma_x86_cost_le(new: BlockIr, old: BlockIr, nrows: nat)
    requires
        spec_block_fixed_steps(new) <= spec_block_fixed_steps(old),
        spec_block_row_steps(new) <= spec_block_row_steps(old),
    ensures
        spec_block_steps(new, nrows) <= spec_block_steps(old, nrows),
        spec_block_insn_count(new) <= spec_block_insn_count(old),
{
    lemma_block_steps_split(new, nrows);
    lemma_block_steps_split(old, nrows);
    let r_new = spec_block_row_steps(new);
    let r_old = spec_block_row_steps(old);
    assert(nrows * r_new <= nrows * r_old) by (nonlinear_arith)
        requires r_new <= r_old;
}

// ============================================================================
// Section 3b: Layout Bounds & Clean `matches_at` Slice Lemmas
// ============================================================================

proof fn lemma_emit_bin_bounds(op: BinAluOp, dst: AllocLoc, a_loc: AllocLoc, b_loc: AllocLoc)
    ensures
        spec_emit_bin_bytes(op, dst, a_loc, b_loc).len() <= 25,
        spec_emit_bin_insns(op, dst, a_loc, b_loc) <= 3,
{
}

proof fn lemma_emit_shift_bounds(op: ShiftOp, dst: AllocLoc, a_loc: AllocLoc, imm: u8)
    ensures
        spec_emit_shift_bytes(op, dst, a_loc, imm).len() <= 20,
        spec_emit_shift_insns(dst, a_loc) <= 3,
{
}

proof fn lemma_emit_cmp_bounds(op: CmpOp, dst: AllocLoc, a_loc: AllocLoc, b_loc: AllocLoc)
    ensures
        spec_emit_cmp_bytes(op, dst, a_loc, b_loc).len() <= 38,
        spec_emit_cmp_insns(dst, a_loc) <= 5,
{
    assert(spec_emit_cmp_prefix_bytes(a_loc, b_loc).len() <= 16);
    assert(spec_emit_cmp_suffix_bytes(op, dst).len() <= 22);
    assert(spec_emit_cmp_prefix_insns(a_loc) <= 2);
    assert(spec_emit_cmp_suffix_insns(dst) <= 3);
}

proof fn lemma_emit_select_bounds(dst: AllocLoc, c_loc: AllocLoc, t_loc: AllocLoc, f_loc: AllocLoc)
    ensures
        spec_emit_select_bytes(dst, c_loc, t_loc, f_loc).len() <= 37,
        spec_emit_select_insns(dst, c_loc, t_loc, f_loc) <= 5,
{
    assert(spec_emit_select_prefix_bytes(c_loc).len() <= 12);
    assert(spec_emit_select_suffix_bytes(dst, t_loc, f_loc).len() <= 25);
    assert(spec_emit_select_prefix_insns(c_loc) <= 2);
    assert(spec_emit_select_suffix_insns(dst, t_loc, f_loc) <= 3);
}

proof fn lemma_emit_node_plan_bounds(node: ExprNode, plan: RegPlan, idx: int)
    ensures
        spec_emit_node_plan(node, plan, idx).len() <= 38,
        spec_node_insns_plan(node, plan, idx) <= 5,
{
    let dst = plan.loc@[idx];
    match node {
        ExprNode::Const(_) => {}
        ExprNode::ReadCol(_) => {}
        ExprNode::Add(a, b) => { lemma_emit_bin_bounds(BinAluOp::Add, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Sub(a, b) => { lemma_emit_bin_bounds(BinAluOp::Sub, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Mul(a, b) => { lemma_emit_bin_bounds(BinAluOp::Mul, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Xor(a, b) => { lemma_emit_bin_bounds(BinAluOp::Xor, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::And(a, b) => { lemma_emit_bin_bounds(BinAluOp::And, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Or(a, b) => { lemma_emit_bin_bounds(BinAluOp::Or, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Shl(a, imm) => { lemma_emit_shift_bounds(ShiftOp::Shl, dst, plan.loc@[a as int], imm); }
        ExprNode::Shr(a, imm) => { lemma_emit_shift_bounds(ShiftOp::Shr, dst, plan.loc@[a as int], imm); }
        ExprNode::Sar(a, imm) => { lemma_emit_shift_bounds(ShiftOp::Sar, dst, plan.loc@[a as int], imm); }
        ExprNode::Eq(a, b) => { lemma_emit_cmp_bounds(CmpOp::Eq, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Lt(a, b) => { lemma_emit_cmp_bounds(CmpOp::Lt, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Slt(a, b) => { lemma_emit_cmp_bounds(CmpOp::Slt, dst, plan.loc@[a as int], plan.loc@[b as int]); }
        ExprNode::Select(c, t, f) => { lemma_emit_select_bounds(dst, plan.loc@[c as int], plan.loc@[t as int], plan.loc@[f as int]); }
    }
}

proof fn lemma_emit_nodes_plan_bounds(nodes: Seq<ExprNode>, plan: RegPlan, k: int)
    requires 0 <= k <= nodes.len(),
    ensures
        spec_emit_nodes_plan(nodes, plan, k).len() <= k * 38,
        spec_nodes_insns_plan(nodes, plan, k) <= (k * 5) as nat,
    decreases k,
{
    if k > 0 {
        lemma_emit_nodes_plan_bounds(nodes, plan, k - 1);
        lemma_emit_node_plan_bounds(nodes[k - 1], plan, k - 1);
    }
}

proof fn lemma_nodes_insns_plan_mono(nodes: Seq<ExprNode>, plan: RegPlan, j: int, k: int)
    requires 0 <= j <= k <= nodes.len(),
    ensures spec_nodes_insns_plan(nodes, plan, j) <= spec_nodes_insns_plan(nodes, plan, k),
    decreases k - j,
{
    if j < k {
        lemma_nodes_insns_plan_mono(nodes, plan, j, k - 1);
    }
}

proof fn lemma_emit_nodes_plan_len_mono(nodes: Seq<ExprNode>, plan: RegPlan, j: int, k: int)
    requires 0 <= j <= k <= nodes.len(),
    ensures spec_emit_nodes_plan(nodes, plan, j).len() <= spec_emit_nodes_plan(nodes, plan, k).len(),
    decreases k - j,
{
    if j < k {
        lemma_emit_nodes_plan_len_mono(nodes, plan, j, k - 1);
    }
}

proof fn lemma_emit_nodes_plan_matches_node(nodes: Seq<ExprNode>, plan: RegPlan, i: int, k: int)
    requires
        0 <= i < k <= nodes.len(),
    ensures
        matches_at(
            spec_emit_nodes_plan(nodes, plan, k),
            spec_emit_nodes_plan(nodes, plan, i).len() as int,
            spec_emit_node_plan(nodes[i], plan, i),
        ),
    decreases k,
{
    let pref = spec_emit_nodes_plan(nodes, plan, k - 1);
    let last = spec_emit_node_plan(nodes[k - 1], plan, k - 1);
    let full = pref + last;
    if i == k - 1 {
        assert forall|t: int| 0 <= t < last.len() implies full[pref.len() + t] == last[t] by {};
    } else {
        lemma_emit_nodes_plan_matches_node(nodes, plan, i, k - 1);
        let off = spec_emit_nodes_plan(nodes, plan, i).len() as int;
        let pat = spec_emit_node_plan(nodes[i], plan, i);
        assert forall|t: int| 0 <= t < pat.len() implies full[off + t] == pat[t] by {
            assert(pref[off + t] == pat[t]);
        };
    }
}

proof fn lemma_emit_block_plan_layout(b: BlockIr, plan: RegPlan)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
    ensures ({
        let hf = spec_has_frame(plan);
        let code = spec_emit_block_with_plan(b, plan);
        let lhp = spec_loop_hdr_pos(hf);
        let bs = spec_body_start(hf);
        let stp = spec_store_out_pos_plan(b, plan);
        let lp = spec_latch_pos_plan(b, plan);
        let ep = spec_epilogue_pos_plan(b, plan);
        &&& code.len() == ep + spec_epilogue_plan(hf).len()
        &&& code.len() <= MAX_EMITTED_BYTES
        &&& code.len() <= validator::MAX_BLOCK_BYTES
        &&& spec_block_insn_count_plan(b, plan) <= validator::MAX_BLOCK_INSNS
        &&& bs <= stp <= lp < ep < code.len()
        &&& matches_at(code, 0, spec_prologue_plan(hf))
        &&& matches_at(code, lhp, insn_cmp_r8_r9())
        &&& matches_at(code, lhp + 3, insn_jae_rel32(spec_jae_rel_plan(b, plan)))
        &&& matches_at(code, bs, spec_emit_nodes_plan(b.nodes_spec(), plan, b.node_count_spec()))
        &&& matches_at(code, stp, spec_store_out_plan(b.write_col_spec() as nat, spec_root_loc(b, plan)))
        &&& matches_at(code, lp, insn_add_r8_8())
        &&& matches_at(code, lp + 4, insn_jmp_rel32(spec_jmp_rel_plan(b, plan)))
        &&& matches_at(code, ep, spec_epilogue_plan(hf))
        &&& spec_sign_ext_i32(spec_jae_rel_plan(b, plan)) == ep - bs
        &&& spec_sign_ext_i32(spec_jmp_rel_plan(b, plan)) == lhp - ep
    }),
{
    reveal(spec_emit_block_with_plan);
    lemma_emit_nodes_plan_bounds(b.nodes_spec(), plan, b.node_count_spec());

    let hf = spec_has_frame(plan);
    let p0 = spec_prologue_plan(hf);
    let p1 = insn_cmp_r8_r9();
    let p2 = insn_jae_rel32(spec_jae_rel_plan(b, plan));
    let p3 = spec_emit_nodes_plan(b.nodes_spec(), plan, b.node_count_spec());
    let p4 = spec_store_out_plan(b.write_col_spec() as nat, spec_root_loc(b, plan));
    let p5 = insn_add_r8_8();
    let p6 = insn_jmp_rel32(spec_jmp_rel_plan(b, plan));
    let p7 = spec_epilogue_plan(hf);

    let c1 = p0 + p1;
    let c2 = c1 + p2;
    let c3 = c2 + p3;
    let c4 = c3 + p4;
    let c5 = c4 + p5;
    let c6 = c5 + p6;
    let code = c6 + p7;
    assert(code == spec_emit_block_with_plan(b, plan));
    assert(matches_at(code, 0, code));

    lemma_matches_at_concat(code, 0, c6, p7);
    lemma_matches_at_concat(code, 0, c5, p6);
    lemma_matches_at_concat(code, 0, c4, p5);
    lemma_matches_at_concat(code, 0, c3, p4);
    lemma_matches_at_concat(code, 0, c2, p3);
    lemma_matches_at_concat(code, 0, c1, p2);
    lemma_matches_at_concat(code, 0, p0, p1);
}

proof fn lemma_emit_block_plan_node_slice(b: BlockIr, plan: RegPlan, i: int)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        0 <= i < b.node_count_spec(),
    ensures
        matches_at(
            spec_emit_block_with_plan(b, plan),
            spec_node_offset_plan(b.nodes_spec(), plan, i),
            spec_emit_node_plan(b.nodes_spec()[i], plan, i),
        ),
        spec_node_offset_plan(b.nodes_spec(), plan, i) + spec_emit_node_plan(b.nodes_spec()[i], plan, i).len()
            == spec_node_offset_plan(b.nodes_spec(), plan, i + 1),
{
    lemma_emit_block_plan_layout(b, plan);
    lemma_emit_nodes_plan_matches_node(b.nodes_spec(), plan, i, b.node_count_spec());
    let hf = spec_has_frame(plan);
    lemma_matches_at_trans(
        spec_emit_block_with_plan(b, plan),
        spec_body_start(hf),
        spec_emit_nodes_plan(b.nodes_spec(), plan, b.node_count_spec()),
        spec_emit_nodes_plan(b.nodes_spec(), plan, i).len() as int,
        spec_emit_node_plan(b.nodes_spec()[i], plan, i),
    );
}

// ============================================================================
// Section 4: Theorem 1 — Validator Admission Proof (Zero TCB Expansion)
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

proof fn lemma_modrm_reg_rm_bits(reg: PhysReg, rm: PhysReg)
    ensures ({
        let m = modrm_reg_rm(reg, rm);
        &&& ((m >> 6u8) & 3u8) == 3u8
        &&& (m & 0xC0u8) == 0xC0u8
        &&& (m & 0xC7u8) != 0x84u8
        &&& decode_phys_reg((rex_w_rb(reg, rm) >> 2u8) & 1u8, (m >> 3u8) & 7u8) == Some(reg)
        &&& decode_phys_reg(rex_w_rb(reg, rm) & 1u8, m & 7u8) == Some(rm)
        &&& ((rex_w_rb(reg, rm) >> 1u8) & 1u8) == 0u8
        &&& 0x48u8 <= rex_w_rb(reg, rm) <= 0x4Fu8
    }),
{
    match (reg, rm) {
        (PhysReg::Rax, PhysReg::Rax) => {
            assert(((0xC0u8 >> 6u8) & 3u8) == 3u8 && (0xC0u8 & 0xC0u8) == 0xC0u8 && (0xC0u8 & 0xC7u8) != 0x84u8
                && ((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8
                && ((0xC0u8 >> 3u8) & 7u8) == 0u8 && (0xC0u8 & 7u8) == 0u8) by (bit_vector);
        }
        (PhysReg::Rax, PhysReg::Rdx) => {
            assert(((0xC2u8 >> 6u8) & 3u8) == 3u8 && (0xC2u8 & 0xC0u8) == 0xC0u8 && (0xC2u8 & 0xC7u8) != 0x84u8
                && ((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8
                && ((0xC2u8 >> 3u8) & 7u8) == 0u8 && (0xC2u8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::Rax, PhysReg::R10) => {
            assert(((0xC2u8 >> 6u8) & 3u8) == 3u8 && (0xC2u8 & 0xC0u8) == 0xC0u8 && (0xC2u8 & 0xC7u8) != 0x84u8
                && ((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8
                && ((0xC2u8 >> 3u8) & 7u8) == 0u8 && (0xC2u8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::Rax, PhysReg::R11) => {
            assert(((0xC3u8 >> 6u8) & 3u8) == 3u8 && (0xC3u8 & 0xC0u8) == 0xC0u8 && (0xC3u8 & 0xC7u8) != 0x84u8
                && ((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8
                && ((0xC3u8 >> 3u8) & 7u8) == 0u8 && (0xC3u8 & 7u8) == 3u8) by (bit_vector);
        }
        (PhysReg::Rdx, PhysReg::Rax) => {
            assert(((0xD0u8 >> 6u8) & 3u8) == 3u8 && (0xD0u8 & 0xC0u8) == 0xC0u8 && (0xD0u8 & 0xC7u8) != 0x84u8
                && ((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8
                && ((0xD0u8 >> 3u8) & 7u8) == 2u8 && (0xD0u8 & 7u8) == 0u8) by (bit_vector);
        }
        (PhysReg::Rdx, PhysReg::Rdx) => {
            assert(((0xD2u8 >> 6u8) & 3u8) == 3u8 && (0xD2u8 & 0xC0u8) == 0xC0u8 && (0xD2u8 & 0xC7u8) != 0x84u8
                && ((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8
                && ((0xD2u8 >> 3u8) & 7u8) == 2u8 && (0xD2u8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::Rdx, PhysReg::R10) => {
            assert(((0xD2u8 >> 6u8) & 3u8) == 3u8 && (0xD2u8 & 0xC0u8) == 0xC0u8 && (0xD2u8 & 0xC7u8) != 0x84u8
                && ((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8
                && ((0xD2u8 >> 3u8) & 7u8) == 2u8 && (0xD2u8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::Rdx, PhysReg::R11) => {
            assert(((0xD3u8 >> 6u8) & 3u8) == 3u8 && (0xD3u8 & 0xC0u8) == 0xC0u8 && (0xD3u8 & 0xC7u8) != 0x84u8
                && ((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8
                && ((0xD3u8 >> 3u8) & 7u8) == 2u8 && (0xD3u8 & 7u8) == 3u8) by (bit_vector);
        }
        (PhysReg::R10, PhysReg::Rax) => {
            assert(((0xD0u8 >> 6u8) & 3u8) == 3u8 && (0xD0u8 & 0xC0u8) == 0xC0u8 && (0xD0u8 & 0xC7u8) != 0x84u8
                && ((0x4Cu8 >> 2u8) & 1u8) == 1u8 && ((0x4Cu8 >> 1u8) & 1u8) == 0u8 && (0x4Cu8 & 1u8) == 0u8
                && ((0xD0u8 >> 3u8) & 7u8) == 2u8 && (0xD0u8 & 7u8) == 0u8) by (bit_vector);
        }
        (PhysReg::R10, PhysReg::Rdx) => {
            assert(((0xD2u8 >> 6u8) & 3u8) == 3u8 && (0xD2u8 & 0xC0u8) == 0xC0u8 && (0xD2u8 & 0xC7u8) != 0x84u8
                && ((0x4Cu8 >> 2u8) & 1u8) == 1u8 && ((0x4Cu8 >> 1u8) & 1u8) == 0u8 && (0x4Cu8 & 1u8) == 0u8
                && ((0xD2u8 >> 3u8) & 7u8) == 2u8 && (0xD2u8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::R10, PhysReg::R10) => {
            assert(((0xD2u8 >> 6u8) & 3u8) == 3u8 && (0xD2u8 & 0xC0u8) == 0xC0u8 && (0xD2u8 & 0xC7u8) != 0x84u8
                && ((0x4Du8 >> 2u8) & 1u8) == 1u8 && ((0x4Du8 >> 1u8) & 1u8) == 0u8 && (0x4Du8 & 1u8) == 1u8
                && ((0xD2u8 >> 3u8) & 7u8) == 2u8 && (0xD2u8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::R10, PhysReg::R11) => {
            assert(((0xD3u8 >> 6u8) & 3u8) == 3u8 && (0xD3u8 & 0xC0u8) == 0xC0u8 && (0xD3u8 & 0xC7u8) != 0x84u8
                && ((0x4Du8 >> 2u8) & 1u8) == 1u8 && ((0x4Du8 >> 1u8) & 1u8) == 0u8 && (0x4Du8 & 1u8) == 1u8
                && ((0xD3u8 >> 3u8) & 7u8) == 2u8 && (0xD3u8 & 7u8) == 3u8) by (bit_vector);
        }
        (PhysReg::R11, PhysReg::Rax) => {
            assert(((0xD8u8 >> 6u8) & 3u8) == 3u8 && (0xD8u8 & 0xC0u8) == 0xC0u8 && (0xD8u8 & 0xC7u8) != 0x84u8
                && ((0x4Cu8 >> 2u8) & 1u8) == 1u8 && ((0x4Cu8 >> 1u8) & 1u8) == 0u8 && (0x4Cu8 & 1u8) == 0u8
                && ((0xD8u8 >> 3u8) & 7u8) == 3u8 && (0xD8u8 & 7u8) == 0u8) by (bit_vector);
        }
        (PhysReg::R11, PhysReg::Rdx) => {
            assert(((0xDAu8 >> 6u8) & 3u8) == 3u8 && (0xDAu8 & 0xC0u8) == 0xC0u8 && (0xDAu8 & 0xC7u8) != 0x84u8
                && ((0x4Cu8 >> 2u8) & 1u8) == 1u8 && ((0x4Cu8 >> 1u8) & 1u8) == 0u8 && (0x4Cu8 & 1u8) == 0u8
                && ((0xDAu8 >> 3u8) & 7u8) == 3u8 && (0xDAu8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::R11, PhysReg::R10) => {
            assert(((0xDAu8 >> 6u8) & 3u8) == 3u8 && (0xDAu8 & 0xC0u8) == 0xC0u8 && (0xDAu8 & 0xC7u8) != 0x84u8
                && ((0x4Du8 >> 2u8) & 1u8) == 1u8 && ((0x4Du8 >> 1u8) & 1u8) == 0u8 && (0x4Du8 & 1u8) == 1u8
                && ((0xDAu8 >> 3u8) & 7u8) == 3u8 && (0xDAu8 & 7u8) == 2u8) by (bit_vector);
        }
        (PhysReg::R11, PhysReg::R11) => {
            assert(((0xDBu8 >> 6u8) & 3u8) == 3u8 && (0xDBu8 & 0xC0u8) == 0xC0u8 && (0xDBu8 & 0xC7u8) != 0x84u8
                && ((0x4Du8 >> 2u8) & 1u8) == 1u8 && ((0x4Du8 >> 1u8) & 1u8) == 0u8 && (0x4Du8 & 1u8) == 1u8
                && ((0xDBu8 >> 3u8) & 7u8) == 3u8 && (0xDBu8 & 7u8) == 3u8) by (bit_vector);
        }
    }
}

proof fn lemma_modrm_sib_bits(r: PhysReg)
    ensures ({
        let m = modrm_sib_disp32(r);
        &&& ((m >> 6u8) & 3u8) == 2u8
        &&& (m & 7u8) == 4u8
        &&& (m & 0xC7u8) == 0x84u8
        &&& decode_phys_reg((rex_w_r(r) >> 2u8) & 1u8, (m >> 3u8) & 7u8) == Some(r)
        &&& ((rex_w_r(r) >> 1u8) & 1u8) == 0u8
        &&& (rex_w_r(r) & 1u8) == 0u8
        &&& 0x48u8 <= rex_w_r(r) <= 0x4Fu8
        &&& decode_phys_reg((rex_w_r_x(r) >> 2u8) & 1u8, (m >> 3u8) & 7u8) == Some(r)
        &&& ((rex_w_r_x(r) >> 1u8) & 1u8) == 1u8
        &&& (rex_w_r_x(r) & 1u8) == 0u8
        &&& 0x48u8 <= rex_w_r_x(r) <= 0x4Fu8
    }),
{
    match r {
        PhysReg::Rax => {
            assert(((0x84u8 >> 6u8) & 3u8) == 2u8 && (0x84u8 & 7u8) == 4u8 && (0x84u8 & 0xC7u8) == 0x84u8
                && ((0x84u8 >> 3u8) & 7u8) == 0u8
                && ((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8
                && ((0x4Au8 >> 2u8) & 1u8) == 0u8 && ((0x4Au8 >> 1u8) & 1u8) == 1u8 && (0x4Au8 & 1u8) == 0u8) by (bit_vector);
        }
        PhysReg::Rdx => {
            assert(((0x94u8 >> 6u8) & 3u8) == 2u8 && (0x94u8 & 7u8) == 4u8 && (0x94u8 & 0xC7u8) == 0x84u8
                && ((0x94u8 >> 3u8) & 7u8) == 2u8
                && ((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8
                && ((0x4Au8 >> 2u8) & 1u8) == 0u8 && ((0x4Au8 >> 1u8) & 1u8) == 1u8 && (0x4Au8 & 1u8) == 0u8) by (bit_vector);
        }
        PhysReg::R10 => {
            assert(((0x94u8 >> 6u8) & 3u8) == 2u8 && (0x94u8 & 7u8) == 4u8 && (0x94u8 & 0xC7u8) == 0x84u8
                && ((0x94u8 >> 3u8) & 7u8) == 2u8
                && ((0x4Cu8 >> 2u8) & 1u8) == 1u8 && ((0x4Cu8 >> 1u8) & 1u8) == 0u8 && (0x4Cu8 & 1u8) == 0u8
                && ((0x4Eu8 >> 2u8) & 1u8) == 1u8 && ((0x4Eu8 >> 1u8) & 1u8) == 1u8 && (0x4Eu8 & 1u8) == 0u8) by (bit_vector);
        }
        PhysReg::R11 => {
            assert(((0x9Cu8 >> 6u8) & 3u8) == 2u8 && (0x9Cu8 & 7u8) == 4u8 && (0x9Cu8 & 0xC7u8) == 0x84u8
                && ((0x9Cu8 >> 3u8) & 7u8) == 3u8
                && ((0x4Cu8 >> 2u8) & 1u8) == 1u8 && ((0x4Cu8 >> 1u8) & 1u8) == 0u8 && (0x4Cu8 & 1u8) == 0u8
                && ((0x4Eu8 >> 2u8) & 1u8) == 1u8 && ((0x4Eu8 >> 1u8) & 1u8) == 1u8 && (0x4Eu8 & 1u8) == 0u8) by (bit_vector);
        }
    }
}

proof fn lemma_movabs_bits(r: PhysReg)
    ensures
        0x48u8 <= rex_w_b(r) <= 0x4Fu8,
        ((rex_w_b(r) >> 2u8) & 1u8) == 0u8,
        ((rex_w_b(r) >> 1u8) & 1u8) == 0u8,
        0xB8u8 <= movabs_op(r) <= 0xBFu8,
        decode_phys_reg(rex_w_b(r) & 1u8, (movabs_op(r) - 0xB8u8) as u8) == Some(r),
{
    match r {
        PhysReg::Rax | PhysReg::Rdx => {
            assert(((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8) by (bit_vector);
        }
        PhysReg::R10 | PhysReg::R11 => {
            assert(((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8) by (bit_vector);
        }
    }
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

proof fn lemma_decode_movabs_reg(code: Seq<u8>, pos: int, r: PhysReg, v: u64)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_movabs_reg(r, v)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((10int, false, false, None)),
{
    lemma_movabs_bits(r);
    let pat = insn_movabs_reg(r, v);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1]);
}

proof fn lemma_decode_mem8(code: Seq<u8>, pos: int, rex: u8, op: u8, modrm: u8, sib: u8, d: u32)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, seq![rex, op, modrm, sib, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)]),
        0x40u8 <= rex <= 0x4Fu8,
        op == 0x89u8 || op == 0x8Bu8 || op == 0x03u8 || op == 0x0Bu8
            || op == 0x23u8 || op == 0x2Bu8 || op == 0x33u8 || op == 0x3Bu8,
        ((modrm >> 6u8) & 3u8) == 2u8,
        (modrm & 7u8) == 4u8,
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    let pat = seq![rex, op, modrm, sib, u32_b0(d), u32_b1(d), u32_b2(d), u32_b3(d)];
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2]);
    lemma_modrm_sib_disp32_tail(code, pos + 2, modrm);
}

proof fn lemma_decode_imul_reg(code: Seq<u8>, pos: int, dst: PhysReg, src: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_alu_reg(BinAluOp::Mul, dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    lemma_modrm_reg_rm_bits(dst, src);
    let pat = insn_alu_reg(BinAluOp::Mul, dst, src);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    lemma_modrm_reg_tail(code, pos + 3, modrm_reg_rm(dst, src));
}

proof fn lemma_decode_imul_spill(code: Seq<u8>, pos: int, dst: PhysReg, slot: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_alu_spill(BinAluOp::Mul, dst, slot)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((9int, false, false, None)),
{
    lemma_modrm_sib_bits(dst);
    let pat = insn_alu_spill(BinAluOp::Mul, dst, slot);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    lemma_modrm_sib_disp32_tail(code, pos + 3, modrm_sib_disp32(dst));
}

proof fn lemma_decode_load_col_reg(code: Seq<u8>, pos: int, r: PhysReg, col: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_col_reg(r, col)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    lemma_modrm_sib_bits(r);
    lemma_decode_mem8(code, pos, rex_w_r_x(r), 0x8Bu8, modrm_sib_disp32(r), 0x01u8, (col * 512) as u32);
}

proof fn lemma_decode_store_col_reg(code: Seq<u8>, pos: int, r: PhysReg, col: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_store_col_reg(r, col)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    lemma_modrm_sib_bits(r);
    lemma_decode_mem8(code, pos, rex_w_r_x(r), 0x89u8, modrm_sib_disp32(r), 0x01u8, (col * 512) as u32);
}

proof fn lemma_decode_load_spill(code: Seq<u8>, pos: int, r: PhysReg, slot: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_spill(r, slot)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    lemma_modrm_sib_bits(r);
    lemma_decode_mem8(code, pos, rex_w_r(r), 0x8Bu8, modrm_sib_disp32(r), 0x24u8, (slot * 8) as u32);
}

proof fn lemma_decode_store_spill(code: Seq<u8>, pos: int, r: PhysReg, slot: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_store_spill(r, slot)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    lemma_modrm_sib_bits(r);
    lemma_decode_mem8(code, pos, rex_w_r(r), 0x89u8, modrm_sib_disp32(r), 0x24u8, (slot * 8) as u32);
}

proof fn lemma_decode_mov_reg(code: Seq<u8>, pos: int, dst: PhysReg, src: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_mov_reg(dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((3int, false, false, None)),
{
    lemma_modrm_reg_rm_bits(src, dst);
    lemma_decode_reg3(code, pos, rex_w_rb(src, dst), 0x89u8, modrm_reg_rm(src, dst));
}

proof fn lemma_decode_alu_reg(code: Seq<u8>, pos: int, op: BinAluOp, dst: PhysReg, src: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_alu_reg(op, dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos)
            == Some((insn_alu_reg(op, dst, src).len() as int, false, false, None)),
{
    match op {
        BinAluOp::Mul => lemma_decode_imul_reg(code, pos, dst, src),
        _ => {
            lemma_modrm_reg_rm_bits(src, dst);
            lemma_decode_reg3(code, pos, rex_w_rb(src, dst), bin_op_r_to_rm(op), modrm_reg_rm(src, dst));
        }
    }
}

proof fn lemma_decode_alu_spill(code: Seq<u8>, pos: int, op: BinAluOp, dst: PhysReg, slot: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_alu_spill(op, dst, slot)),
    ensures
        validator::spec_decode_one_insn(code, pos)
            == Some((insn_alu_spill(op, dst, slot).len() as int, false, false, None)),
{
    match op {
        BinAluOp::Mul => lemma_decode_imul_spill(code, pos, dst, slot),
        _ => {
            lemma_modrm_sib_bits(dst);
            lemma_decode_mem8(code, pos, rex_w_r(dst), bin_op_rm_to_r(op), modrm_sib_disp32(dst), 0x24u8, (slot * 8) as u32);
        }
    }
}

proof fn lemma_decode_load_loc(code: Seq<u8>, pos: int, dst: PhysReg, src: AllocLoc)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_loc(dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos)
            == Some((insn_load_loc(dst, src).len() as int, false, false, None)),
{
    match src {
        AllocLoc::Reg(sr) => lemma_decode_mov_reg(code, pos, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_decode_load_spill(code, pos, dst, slot as nat),
    }
}

proof fn lemma_decode_alu_loc(code: Seq<u8>, pos: int, op: BinAluOp, dst: PhysReg, src: AllocLoc)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_alu_loc(op, dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos)
            == Some((insn_alu_loc(op, dst, src).len() as int, false, false, None)),
{
    match src {
        AllocLoc::Reg(sr) => lemma_decode_alu_reg(code, pos, op, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_decode_alu_spill(code, pos, op, dst, slot as nat),
    }
}

proof fn lemma_b2_reg_bits(r: PhysReg)
    ensures
        0x48u8 <= rex_w_b(r) <= 0x4Fu8,
        ((rex_w_b(r) >> 2u8) & 1u8) == 0u8,
        ((rex_w_b(r) >> 1u8) & 1u8) == 0u8,
        (rex_w_b(r) & 1u8) == phys_reg_ext(r),
        rex_b_no_w(r) == 0x40u8 || rex_b_no_w(r) == 0x41u8,
        (rex_b_no_w(r) & 1u8) == phys_reg_ext(r),
        decode_phys_reg(phys_reg_ext(r), phys_reg_low(r)) == Some(r),
        ((0xE0u8 + phys_reg_low(r)) as u8 & 0xC0u8) == 0xC0u8,
        (((0xE0u8 + phys_reg_low(r)) as u8 >> 3u8) & 7u8) == 4u8,
        ((0xE0u8 + phys_reg_low(r)) as u8 & 7u8) == phys_reg_low(r),
        ((0xE8u8 + phys_reg_low(r)) as u8 & 0xC0u8) == 0xC0u8,
        (((0xE8u8 + phys_reg_low(r)) as u8 >> 3u8) & 7u8) == 5u8,
        ((0xE8u8 + phys_reg_low(r)) as u8 & 7u8) == phys_reg_low(r),
        ((0xF8u8 + phys_reg_low(r)) as u8 & 0xC0u8) == 0xC0u8,
        ((0xF8u8 + phys_reg_low(r)) as u8 & 0xF8u8) == 0xF8u8,
        (((0xF8u8 + phys_reg_low(r)) as u8 >> 6u8) & 3u8) == 3u8,
        (((0xF8u8 + phys_reg_low(r)) as u8 >> 3u8) & 7u8) == 7u8,
        ((0xF8u8 + phys_reg_low(r)) as u8 & 7u8) == phys_reg_low(r),
        ((0xC0u8 + phys_reg_low(r)) as u8 & 0xF8u8) == 0xC0u8,
        ((0xC0u8 + phys_reg_low(r)) as u8 & 7u8) == phys_reg_low(r),
{
    match r {
        PhysReg::Rax => {
            assert(((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8) by (bit_vector);
            assert((0x40u8 & 1u8) == 0u8) by (bit_vector);
            assert((0xE0u8 & 0xC0u8) == 0xC0u8 && ((0xE0u8 >> 3u8) & 7u8) == 4u8 && (0xE0u8 & 7u8) == 0u8) by (bit_vector);
            assert((0xE8u8 & 0xC0u8) == 0xC0u8 && ((0xE8u8 >> 3u8) & 7u8) == 5u8 && (0xE8u8 & 7u8) == 0u8) by (bit_vector);
            assert((0xF8u8 & 0xC0u8) == 0xC0u8 && (0xF8u8 & 0xF8u8) == 0xF8u8 && ((0xF8u8 >> 6u8) & 3u8) == 3u8 && ((0xF8u8 >> 3u8) & 7u8) == 7u8 && (0xF8u8 & 7u8) == 0u8) by (bit_vector);
            assert((0xC0u8 & 0xF8u8) == 0xC0u8 && (0xC0u8 & 7u8) == 0u8) by (bit_vector);
        }
        PhysReg::Rdx => {
            assert(((0x48u8 >> 2u8) & 1u8) == 0u8 && ((0x48u8 >> 1u8) & 1u8) == 0u8 && (0x48u8 & 1u8) == 0u8) by (bit_vector);
            assert((0x40u8 & 1u8) == 0u8) by (bit_vector);
            assert((0xE2u8 & 0xC0u8) == 0xC0u8 && ((0xE2u8 >> 3u8) & 7u8) == 4u8 && (0xE2u8 & 7u8) == 2u8) by (bit_vector);
            assert((0xEAu8 & 0xC0u8) == 0xC0u8 && ((0xEAu8 >> 3u8) & 7u8) == 5u8 && (0xEAu8 & 7u8) == 2u8) by (bit_vector);
            assert((0xFAu8 & 0xC0u8) == 0xC0u8 && (0xFAu8 & 0xF8u8) == 0xF8u8 && ((0xFAu8 >> 6u8) & 3u8) == 3u8 && ((0xFAu8 >> 3u8) & 7u8) == 7u8 && (0xFAu8 & 7u8) == 2u8) by (bit_vector);
            assert((0xC2u8 & 0xF8u8) == 0xC0u8 && (0xC2u8 & 7u8) == 2u8) by (bit_vector);
        }
        PhysReg::R10 => {
            assert(((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8) by (bit_vector);
            assert((0x41u8 & 1u8) == 1u8) by (bit_vector);
            assert((0xE2u8 & 0xC0u8) == 0xC0u8 && ((0xE2u8 >> 3u8) & 7u8) == 4u8 && (0xE2u8 & 7u8) == 2u8) by (bit_vector);
            assert((0xEAu8 & 0xC0u8) == 0xC0u8 && ((0xEAu8 >> 3u8) & 7u8) == 5u8 && (0xEAu8 & 7u8) == 2u8) by (bit_vector);
            assert((0xFAu8 & 0xC0u8) == 0xC0u8 && (0xFAu8 & 0xF8u8) == 0xF8u8 && ((0xFAu8 >> 6u8) & 3u8) == 3u8 && ((0xFAu8 >> 3u8) & 7u8) == 7u8 && (0xFAu8 & 7u8) == 2u8) by (bit_vector);
            assert((0xC2u8 & 0xF8u8) == 0xC0u8 && (0xC2u8 & 7u8) == 2u8) by (bit_vector);
        }
        PhysReg::R11 => {
            assert(((0x49u8 >> 2u8) & 1u8) == 0u8 && ((0x49u8 >> 1u8) & 1u8) == 0u8 && (0x49u8 & 1u8) == 1u8) by (bit_vector);
            assert((0x41u8 & 1u8) == 1u8) by (bit_vector);
            assert((0xE3u8 & 0xC0u8) == 0xC0u8 && ((0xE3u8 >> 3u8) & 7u8) == 4u8 && (0xE3u8 & 7u8) == 3u8) by (bit_vector);
            assert((0xEBu8 & 0xC0u8) == 0xC0u8 && ((0xEBu8 >> 3u8) & 7u8) == 5u8 && (0xEBu8 & 7u8) == 3u8) by (bit_vector);
            assert((0xFBu8 & 0xC0u8) == 0xC0u8 && (0xFBu8 & 0xF8u8) == 0xF8u8 && ((0xFBu8 >> 6u8) & 3u8) == 3u8 && ((0xFBu8 >> 3u8) & 7u8) == 7u8 && (0xFBu8 & 7u8) == 3u8) by (bit_vector);
            assert((0xC3u8 & 0xF8u8) == 0xC0u8 && (0xC3u8 & 7u8) == 3u8) by (bit_vector);
        }
    }
}

proof fn lemma_decode_shift_reg(code: Seq<u8>, pos: int, op: ShiftOp, dst: PhysReg, imm: u8)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        imm < 64u8,
        matches_at(code, pos, insn_shift_reg(op, dst, imm)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    lemma_b2_reg_bits(dst);
    let pat = insn_shift_reg(op, dst, imm);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
}

proof fn lemma_decode_cmp_reg(code: Seq<u8>, pos: int, lhs: PhysReg, rhs: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmp_reg(lhs, rhs)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((3int, false, false, None)),
{
    lemma_modrm_reg_rm_bits(rhs, lhs);
    lemma_decode_reg3(code, pos, rex_w_rb(rhs, lhs), 0x39u8, modrm_reg_rm(rhs, lhs));
}

proof fn lemma_decode_cmp_spill(code: Seq<u8>, pos: int, lhs: PhysReg, slot: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmp_spill(lhs, slot)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((8int, false, false, None)),
{
    lemma_modrm_sib_bits(lhs);
    lemma_decode_mem8(code, pos, rex_w_r(lhs), 0x3Bu8, modrm_sib_disp32(lhs), 0x24u8, (slot * 8) as u32);
}

proof fn lemma_decode_cmp_loc(code: Seq<u8>, pos: int, lhs: PhysReg, rhs: AllocLoc)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmp_loc(lhs, rhs)),
    ensures
        validator::spec_decode_one_insn(code, pos)
            == Some((insn_cmp_loc(lhs, rhs).len() as int, false, false, None)),
{
    match rhs {
        AllocLoc::Reg(sr) => lemma_decode_cmp_reg(code, pos, lhs, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_decode_cmp_spill(code, pos, lhs, slot as nat),
    }
}

proof fn lemma_decode_cmp_zero_reg(code: Seq<u8>, pos: int, reg: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmp_zero_reg(reg)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    lemma_b2_reg_bits(reg);
    let pat = insn_cmp_zero_reg(reg);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    lemma_modrm_reg_tail(code, pos + 2, pat[2]);
}

proof fn lemma_decode_setcc_reg(code: Seq<u8>, pos: int, op: CmpOp, dst: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_setcc_reg(op, dst)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    lemma_b2_reg_bits(dst);
    let pat = insn_setcc_reg(op, dst);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
}

proof fn lemma_decode_cmov_reg(code: Seq<u8>, pos: int, cc: CmovCc, dst: PhysReg, src: PhysReg)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmov_reg(cc, dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((4int, false, false, None)),
{
    lemma_modrm_reg_rm_bits(dst, src);
    let pat = insn_cmov_reg(cc, dst, src);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    lemma_modrm_reg_tail(code, pos + 3, modrm_reg_rm(dst, src));
}

proof fn lemma_decode_cmov_spill(code: Seq<u8>, pos: int, cc: CmovCc, dst: PhysReg, slot: nat)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmov_spill(cc, dst, slot)),
    ensures
        validator::spec_decode_one_insn(code, pos) == Some((9int, false, false, None)),
{
    lemma_modrm_sib_bits(dst);
    let pat = insn_cmov_spill(cc, dst, slot);
    assert(code[pos] == pat[0] && code[pos + 1] == pat[1] && code[pos + 2] == pat[2] && code[pos + 3] == pat[3]);
    lemma_modrm_sib_disp32_tail(code, pos + 3, modrm_sib_disp32(dst));
}

proof fn lemma_decode_cmov_loc(code: Seq<u8>, pos: int, cc: CmovCc, dst: PhysReg, src: AllocLoc)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_cmov_loc(cc, dst, src)),
    ensures
        validator::spec_decode_one_insn(code, pos)
            == Some((insn_cmov_loc(cc, dst, src).len() as int, false, false, None)),
{
    match src {
        AllocLoc::Reg(sr) => lemma_decode_cmov_reg(code, pos, cc, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_decode_cmov_spill(code, pos, cc, dst, slot as nat),
    }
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

pub open spec fn spec_emit_bin_bytes(op: BinAluOp, dst: AllocLoc, a_loc: AllocLoc, b_loc: AllocLoc) -> Seq<u8> {
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if a_loc == dst {
                insn_alu_loc(op, d, b_loc)
            } else if b_loc == dst && bin_op_comm(op) {
                insn_alu_loc(op, d, a_loc)
            } else if b_loc == dst {
                insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)
            } else {
                insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)
            }
        }
        AllocLoc::Spill(ds) => {
            insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)
        }
    }
}

pub open spec fn spec_emit_bin_insns(op: BinAluOp, dst: AllocLoc, a_loc: AllocLoc, b_loc: AllocLoc) -> int {
    match dst {
        AllocLoc::Reg(_) => if a_loc == dst { 1 } else if b_loc == dst && bin_op_comm(op) { 1 } else if b_loc == dst { 3 } else { 2 },
        AllocLoc::Spill(_) => 3,
    }
}

proof fn lemma_stream_step_plain_2(code: Seq<u8>, pos: int, l1: int, l2: int, max_rem: int, target: int)
    requires
        0 <= pos,
        l1 > 0 && l2 > 0,
        pos + l1 + l2 < code.len(),
        max_rem >= 2,
        validator::spec_decode_one_insn(code, pos) == Some((l1, false, false, None)),
        validator::spec_decode_one_insn(code, pos + l1) == Some((l2, false, false, None)),
    ensures
        validator::spec_stream_valid(code, pos + l1 + l2, max_rem - 2) ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + l1 + l2) ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + l1 + l2) ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + l1 + l2, target) ==> validator::spec_stream_is_start(code, pos, target),
{
    lemma_stream_step_plain(code, pos + l1, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_stream_step_plain_3(code: Seq<u8>, pos: int, l1: int, l2: int, l3: int, max_rem: int, target: int)
    requires
        0 <= pos,
        l1 > 0 && l2 > 0 && l3 > 0,
        pos + l1 + l2 + l3 < code.len(),
        max_rem >= 3,
        validator::spec_decode_one_insn(code, pos) == Some((l1, false, false, None)),
        validator::spec_decode_one_insn(code, pos + l1) == Some((l2, false, false, None)),
        validator::spec_decode_one_insn(code, pos + l1 + l2) == Some((l3, false, false, None)),
    ensures
        validator::spec_stream_valid(code, pos + l1 + l2 + l3, max_rem - 3) ==> validator::spec_stream_valid(code, pos, max_rem),
        validator::spec_stream_branches_aligned(code, pos + l1 + l2 + l3) ==> validator::spec_stream_branches_aligned(code, pos),
        !validator::spec_stream_uses_avx2(code, pos + l1 + l2 + l3) ==> !validator::spec_stream_uses_avx2(code, pos),
        validator::spec_stream_is_start(code, pos + l1 + l2 + l3, target) ==> validator::spec_stream_is_start(code, pos, target),
{
    lemma_stream_step_plain(code, pos + l1 + l2, l3, max_rem - 2, target);
    lemma_stream_step_plain(code, pos + l1, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_bin_antidep_chain(
    code: Seq<u8>, pos: int, op: BinAluOp, d: PhysReg, a_loc: AllocLoc, max_rem: int, target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)),
        pos + (insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)).len() < code.len(),
        max_rem >= 3,
    ensures ({
        let end = pos + (insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 3) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(PhysReg::R10, a_loc);
    let s2 = insn_alu_reg(op, PhysReg::R10, d);
    let s3 = insn_mov_reg(d, PhysReg::R10);
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, PhysReg::R10, a_loc);
    lemma_decode_alu_reg(code, pos + s1.len(), op, PhysReg::R10, d);
    lemma_decode_mov_reg(code, pos + s1.len() + s2.len(), d, PhysReg::R10);
    lemma_stream_step_plain_3(code, pos, s1.len() as int, s2.len() as int, s3.len() as int, max_rem, target);
}

proof fn lemma_decode_bin_reg2_chain(
    code: Seq<u8>, pos: int, op: BinAluOp, d: PhysReg, a_loc: AllocLoc, b_loc: AllocLoc, max_rem: int, target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)),
        pos + (insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)).len() < code.len(),
        max_rem >= 2,
    ensures ({
        let end = pos + (insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 2) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(d, a_loc);
    let s2 = insn_alu_loc(op, d, b_loc);
    let l1 = s1.len() as int;
    let l2 = s2.len() as int;
    assert(l1 == 3 || l1 == 8);
    assert(l2 == 3 || l2 == 4 || l2 == 8 || l2 == 9);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, d, a_loc);
    lemma_decode_alu_loc(code, pos + l1, op, d, b_loc);
    lemma_stream_step_plain(code, pos + l1, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_bin_spill_chain(
    code: Seq<u8>, pos: int, op: BinAluOp, ds: u8, a_loc: AllocLoc, b_loc: AllocLoc, max_rem: int, target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)),
        pos + (insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)).len() < code.len(),
        max_rem >= 3,
    ensures ({
        let end = pos + (insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 3) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(PhysReg::R10, a_loc);
    let s2 = insn_alu_loc(op, PhysReg::R10, b_loc);
    let s3 = insn_store_spill(PhysReg::R10, ds as nat);
    let l1 = s1.len() as int;
    let l2 = s2.len() as int;
    let l3 = s3.len() as int;
    assert(l1 > 0 && l2 > 0 && l3 == 8);
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, PhysReg::R10, a_loc);
    lemma_decode_alu_loc(code, pos + l1, op, PhysReg::R10, b_loc);
    lemma_decode_store_spill(code, pos + l1 + l2, PhysReg::R10, ds as nat);
    lemma_stream_step_plain(code, pos + l1 + l2, l3, max_rem - 2, target);
    lemma_stream_step_plain(code, pos + l1, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_bin_node_plan_chain(
    code: Seq<u8>,
    pos: int,
    op: BinAluOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_bin_bytes(op, dst, a_loc, b_loc)),
        pos + spec_emit_bin_bytes(op, dst, a_loc, b_loc).len() < code.len(),
        max_rem >= spec_emit_bin_insns(op, dst, a_loc, b_loc),
    ensures ({
        let end = pos + spec_emit_bin_bytes(op, dst, a_loc, b_loc).len();
        let cnt = spec_emit_bin_insns(op, dst, a_loc, b_loc);
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt)
                ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end)
                ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end)
                ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target)
                ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if a_loc == dst {
                let s1 = insn_alu_loc(op, d, b_loc);
                lemma_decode_alu_loc(code, pos, op, d, b_loc);
                lemma_stream_step_plain(code, pos, s1.len() as int, max_rem, target);
            } else if b_loc == dst && bin_op_comm(op) {
                let s1 = insn_alu_loc(op, d, a_loc);
                lemma_decode_alu_loc(code, pos, op, d, a_loc);
                lemma_stream_step_plain(code, pos, s1.len() as int, max_rem, target);
            } else if b_loc == dst {
                lemma_decode_bin_antidep_chain(code, pos, op, d, a_loc, max_rem, target);
            } else {
                lemma_decode_bin_reg2_chain(code, pos, op, d, a_loc, b_loc, max_rem, target);
            }
        }
        AllocLoc::Spill(ds) => {
            lemma_decode_bin_spill_chain(code, pos, op, ds, a_loc, b_loc, max_rem, target);
        }
    }
}

proof fn lemma_decode_leaf_node_plan_chain(
    code: Seq<u8>,
    pos: int,
    node: ExprNode,
    plan: RegPlan,
    idx: int,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        0 <= idx < MAX_NODES,
        node is Const || node is ReadCol,
        matches_at(code, pos, spec_emit_node_plan(node, plan, idx)),
        pos + spec_emit_node_plan(node, plan, idx).len() < code.len(),
        max_rem >= spec_node_insns_plan(node, plan, idx) as int,
    ensures ({
        let end = pos + spec_emit_node_plan(node, plan, idx).len();
        let cnt = spec_node_insns_plan(node, plan, idx) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt)
                ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end)
                ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end)
                ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target)
                ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let dst = plan.loc@[idx];
    match node {
        ExprNode::Const(v) => match dst {
            AllocLoc::Reg(dr) => {
                lemma_decode_movabs_reg(code, pos, to_phys(dr), v);
                lemma_stream_step_plain(code, pos, 10, max_rem, target);
            }
            AllocLoc::Spill(ds) => {
                let s1 = insn_movabs_reg(PhysReg::R10, v);
                let s2 = insn_store_spill(PhysReg::R10, ds as nat);
                lemma_matches_at_concat(code, pos, s1, s2);
                lemma_decode_movabs_reg(code, pos, PhysReg::R10, v);
                lemma_decode_store_spill(code, pos + 10, PhysReg::R10, ds as nat);
                lemma_stream_step_plain(code, pos + 10, 8, max_rem - 1, target);
                lemma_stream_step_plain(code, pos, 10, max_rem, target);
            }
        },
        ExprNode::ReadCol(c) => match dst {
            AllocLoc::Reg(dr) => {
                lemma_decode_load_col_reg(code, pos, to_phys(dr), c as nat);
                lemma_stream_step_plain(code, pos, 8, max_rem, target);
            }
            AllocLoc::Spill(ds) => {
                let s1 = insn_load_col_reg(PhysReg::R10, c as nat);
                let s2 = insn_store_spill(PhysReg::R10, ds as nat);
                lemma_matches_at_concat(code, pos, s1, s2);
                lemma_decode_load_col_reg(code, pos, PhysReg::R10, c as nat);
                lemma_decode_store_spill(code, pos + 8, PhysReg::R10, ds as nat);
                lemma_stream_step_plain(code, pos + 8, 8, max_rem - 1, target);
                lemma_stream_step_plain(code, pos, 8, max_rem, target);
            }
        },
        _ => {}
    }
}

proof fn lemma_decode_one_node_plan_chain(
    code: Seq<u8>,
    pos: int,
    node: ExprNode,
    plan: RegPlan,
    idx: int,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        match node {
            ExprNode::Shl(_, imm) | ExprNode::Shr(_, imm) | ExprNode::Sar(_, imm) => imm < 64u8,
            _ => true,
        },
        0 <= idx < MAX_NODES,
        matches_at(code, pos, spec_emit_node_plan(node, plan, idx)),
        pos + spec_emit_node_plan(node, plan, idx).len() < code.len(),
        max_rem >= spec_node_insns_plan(node, plan, idx) as int,
    ensures ({
        let end = pos + spec_emit_node_plan(node, plan, idx).len();
        let cnt = spec_node_insns_plan(node, plan, idx) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt)
                ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end)
                ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end)
                ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target)
                ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let dst = plan.loc@[idx];
    match node {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => {
            lemma_decode_leaf_node_plan_chain(code, pos, node, plan, idx, max_rem, target);
        }
        ExprNode::Add(a, b_idx) => {
            lemma_decode_bin_node_plan_chain(code, pos, BinAluOp::Add, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Sub(a, b_idx) => {
            lemma_decode_bin_node_plan_chain(code, pos, BinAluOp::Sub, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Mul(a, b_idx) => {
            lemma_decode_bin_node_plan_chain(code, pos, BinAluOp::Mul, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Xor(a, b_idx) => {
            lemma_decode_bin_node_plan_chain(code, pos, BinAluOp::Xor, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::And(a, b_idx) => {
            lemma_decode_bin_node_plan_chain(code, pos, BinAluOp::And, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Or(a, b_idx) => {
            lemma_decode_bin_node_plan_chain(code, pos, BinAluOp::Or, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Shl(a, imm) => {
            lemma_decode_shift_node_plan_chain(code, pos, ShiftOp::Shl, dst, plan.loc@[a as int], imm, max_rem, target);
        }
        ExprNode::Shr(a, imm) => {
            lemma_decode_shift_node_plan_chain(code, pos, ShiftOp::Shr, dst, plan.loc@[a as int], imm, max_rem, target);
        }
        ExprNode::Sar(a, imm) => {
            lemma_decode_shift_node_plan_chain(code, pos, ShiftOp::Sar, dst, plan.loc@[a as int], imm, max_rem, target);
        }
        ExprNode::Eq(a, b_idx) => {
            lemma_decode_cmp_node_plan_chain(code, pos, CmpOp::Eq, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Lt(a, b_idx) => {
            lemma_decode_cmp_node_plan_chain(code, pos, CmpOp::Lt, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Slt(a, b_idx) => {
            lemma_decode_cmp_node_plan_chain(code, pos, CmpOp::Slt, dst, plan.loc@[a as int], plan.loc@[b_idx as int], max_rem, target);
        }
        ExprNode::Select(c, t, f) => {
            lemma_decode_select_node_plan_chain(code, pos, dst, plan.loc@[c as int], plan.loc@[t as int], plan.loc@[f as int], max_rem, target);
        }
    }
}

proof fn lemma_decode_shift_reg2_chain(
    code: Seq<u8>,
    pos: int,
    op: ShiftOp,
    d: PhysReg,
    a_loc: AllocLoc,
    imm: u8,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        imm < 64u8,
        matches_at(code, pos, insn_load_loc(d, a_loc) + insn_shift_reg(op, d, imm)),
        pos + (insn_load_loc(d, a_loc) + insn_shift_reg(op, d, imm)).len() < code.len(),
        max_rem >= 2,
    ensures ({
        let end = pos + (insn_load_loc(d, a_loc) + insn_shift_reg(op, d, imm)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 2) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(d, a_loc);
    let s2 = insn_shift_reg(op, d, imm);
    let l1 = s1.len() as int;
    assert(l1 == 3 || l1 == 8);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, d, a_loc);
    lemma_decode_shift_reg(code, pos + l1, op, d, imm);
    lemma_stream_step_plain(code, pos + l1, 4, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_shift_spill_chain(
    code: Seq<u8>,
    pos: int,
    op: ShiftOp,
    ds: u8,
    a_loc: AllocLoc,
    imm: u8,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        imm < 64u8,
        matches_at(code, pos, insn_load_loc(PhysReg::R10, a_loc) + insn_shift_reg(op, PhysReg::R10, imm) + insn_store_spill(PhysReg::R10, ds as nat)),
        pos + (insn_load_loc(PhysReg::R10, a_loc) + insn_shift_reg(op, PhysReg::R10, imm) + insn_store_spill(PhysReg::R10, ds as nat)).len() < code.len(),
        max_rem >= 3,
    ensures ({
        let end = pos + (insn_load_loc(PhysReg::R10, a_loc) + insn_shift_reg(op, PhysReg::R10, imm) + insn_store_spill(PhysReg::R10, ds as nat)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 3) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(PhysReg::R10, a_loc);
    let s2 = insn_shift_reg(op, PhysReg::R10, imm);
    let s3 = insn_store_spill(PhysReg::R10, ds as nat);
    let l1 = s1.len() as int;
    assert(l1 == 3 || l1 == 8);
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, PhysReg::R10, a_loc);
    lemma_decode_shift_reg(code, pos + l1, op, PhysReg::R10, imm);
    lemma_decode_store_spill(code, pos + l1 + 4, PhysReg::R10, ds as nat);
    lemma_stream_step_plain(code, pos + l1 + 4, 8, max_rem - 2, target);
    lemma_stream_step_plain(code, pos + l1, 4, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_shift_node_plan_chain(
    code: Seq<u8>,
    pos: int,
    op: ShiftOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    imm: u8,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        imm < 64u8,
        matches_at(code, pos, spec_emit_shift_bytes(op, dst, a_loc, imm)),
        pos + spec_emit_shift_bytes(op, dst, a_loc, imm).len() < code.len(),
        max_rem >= spec_emit_shift_insns(dst, a_loc) as int,
    ensures ({
        let end = pos + spec_emit_shift_bytes(op, dst, a_loc, imm).len();
        let cnt = spec_emit_shift_insns(dst, a_loc) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if a_loc == dst {
                lemma_decode_shift_reg(code, pos, op, d, imm);
                lemma_stream_step_plain(code, pos, 4, max_rem, target);
            } else {
                lemma_decode_shift_reg2_chain(code, pos, op, d, a_loc, imm, max_rem, target);
            }
        }
        AllocLoc::Spill(ds) => {
            lemma_decode_shift_spill_chain(code, pos, op, ds, a_loc, imm, max_rem, target);
        }
    }
}

proof fn lemma_decode_cmp_prefix_spill_chain(
    code: Seq<u8>,
    pos: int,
    aslot: u8,
    b_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_spill(PhysReg::R10, aslot as nat) + insn_cmp_loc(PhysReg::R10, b_loc)),
        pos + (insn_load_spill(PhysReg::R10, aslot as nat) + insn_cmp_loc(PhysReg::R10, b_loc)).len() < code.len(),
        max_rem >= 2,
    ensures ({
        let end = pos + (insn_load_spill(PhysReg::R10, aslot as nat) + insn_cmp_loc(PhysReg::R10, b_loc)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 2) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_spill(PhysReg::R10, aslot as nat);
    let s2 = insn_cmp_loc(PhysReg::R10, b_loc);
    let l2 = s2.len() as int;
    assert(l2 == 3 || l2 == 8);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_spill(code, pos, PhysReg::R10, aslot as nat);
    lemma_decode_cmp_loc(code, pos + 8, PhysReg::R10, b_loc);
    lemma_stream_step_plain(code, pos + 8, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, 8, max_rem, target);
}

proof fn lemma_decode_cmp_prefix_chain(
    code: Seq<u8>,
    pos: int,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_cmp_prefix_bytes(a_loc, b_loc)),
        pos + spec_emit_cmp_prefix_bytes(a_loc, b_loc).len() < code.len(),
        max_rem >= spec_emit_cmp_prefix_insns(a_loc) as int,
    ensures ({
        let end = pos + spec_emit_cmp_prefix_bytes(a_loc, b_loc).len();
        let cnt = spec_emit_cmp_prefix_insns(a_loc) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match a_loc {
        AllocLoc::Reg(ar) => {
            let s1 = insn_cmp_loc(to_phys(ar), b_loc);
            let l1 = s1.len() as int;
            assert(l1 == 3 || l1 == 8);
            lemma_decode_cmp_loc(code, pos, to_phys(ar), b_loc);
            lemma_stream_step_plain(code, pos, l1, max_rem, target);
        }
        AllocLoc::Spill(aslot) => {
            lemma_decode_cmp_prefix_spill_chain(code, pos, aslot, b_loc, max_rem, target);
        }
    }
}

proof fn lemma_decode_cmp_suffix_chain(
    code: Seq<u8>,
    pos: int,
    op: CmpOp,
    dst: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_cmp_suffix_bytes(op, dst)),
        pos + spec_emit_cmp_suffix_bytes(op, dst).len() < code.len(),
        max_rem >= spec_emit_cmp_suffix_insns(dst) as int,
    ensures ({
        let end = pos + spec_emit_cmp_suffix_bytes(op, dst).len();
        let cnt = spec_emit_cmp_suffix_insns(dst) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            let s1 = insn_movabs_reg(d, 0u64);
            let s2 = insn_setcc_reg(op, d);
            lemma_matches_at_concat(code, pos, s1, s2);
            lemma_decode_movabs_reg(code, pos, d, 0u64);
            lemma_decode_setcc_reg(code, pos + 10, op, d);
            lemma_stream_step_plain_2(code, pos, 10, 4, max_rem, target);
        }
        AllocLoc::Spill(ds) => {
            let s1 = insn_movabs_reg(PhysReg::R10, 0u64);
            let s2 = insn_setcc_reg(op, PhysReg::R10);
            let s3 = insn_store_spill(PhysReg::R10, ds as nat);
            lemma_matches_at_concat(code, pos, s1 + s2, s3);
            lemma_matches_at_concat(code, pos, s1, s2);
            lemma_decode_movabs_reg(code, pos, PhysReg::R10, 0u64);
            lemma_decode_setcc_reg(code, pos + 10, op, PhysReg::R10);
            lemma_decode_store_spill(code, pos + 14, PhysReg::R10, ds as nat);
            lemma_stream_step_plain(code, pos + 14, 8, max_rem - 2, target);
            lemma_stream_step_plain(code, pos + 10, 4, max_rem - 1, target);
            lemma_stream_step_plain(code, pos, 10, max_rem, target);
        }
    }
}

proof fn lemma_decode_cmp_node_plan_chain(
    code: Seq<u8>,
    pos: int,
    op: CmpOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_cmp_bytes(op, dst, a_loc, b_loc)),
        pos + spec_emit_cmp_bytes(op, dst, a_loc, b_loc).len() < code.len(),
        max_rem >= spec_emit_cmp_insns(dst, a_loc) as int,
    ensures ({
        let end = pos + spec_emit_cmp_bytes(op, dst, a_loc, b_loc).len();
        let cnt = spec_emit_cmp_insns(dst, a_loc) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let pre = spec_emit_cmp_prefix_bytes(a_loc, b_loc);
    let suf = spec_emit_cmp_suffix_bytes(op, dst);
    lemma_matches_at_concat(code, pos, pre, suf);
    let mid = pos + pre.len();
    let pre_cnt = spec_emit_cmp_prefix_insns(a_loc) as int;
    lemma_decode_cmp_suffix_chain(code, mid, op, dst, max_rem - pre_cnt, target);
    lemma_decode_cmp_prefix_chain(code, pos, a_loc, b_loc, max_rem, target);
}

proof fn lemma_decode_select_prefix_chain(
    code: Seq<u8>,
    pos: int,
    c_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_select_prefix_bytes(c_loc)),
        pos + spec_emit_select_prefix_bytes(c_loc).len() < code.len(),
        max_rem >= spec_emit_select_prefix_insns(c_loc) as int,
    ensures ({
        let end = pos + spec_emit_select_prefix_bytes(c_loc).len();
        let cnt = spec_emit_select_prefix_insns(c_loc) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match c_loc {
        AllocLoc::Reg(cr) => {
            lemma_decode_cmp_zero_reg(code, pos, to_phys(cr));
            lemma_stream_step_plain(code, pos, 4, max_rem, target);
        }
        AllocLoc::Spill(cslot) => {
            let s1 = insn_load_spill(PhysReg::R10, cslot as nat);
            let s2 = insn_cmp_zero_reg(PhysReg::R10);
            lemma_matches_at_concat(code, pos, s1, s2);
            lemma_decode_load_spill(code, pos, PhysReg::R10, cslot as nat);
            lemma_decode_cmp_zero_reg(code, pos + 8, PhysReg::R10);
            lemma_stream_step_plain_2(code, pos, 8, 4, max_rem, target);
        }
    }
}

proof fn lemma_decode_select_suffix_reg2_chain(
    code: Seq<u8>,
    pos: int,
    d: PhysReg,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_loc(d, f_loc) + insn_cmov_loc(CmovCc::Ne, d, t_loc)),
        pos + (insn_load_loc(d, f_loc) + insn_cmov_loc(CmovCc::Ne, d, t_loc)).len() < code.len(),
        max_rem >= 2,
    ensures ({
        let end = pos + (insn_load_loc(d, f_loc) + insn_cmov_loc(CmovCc::Ne, d, t_loc)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 2) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(d, f_loc);
    let s2 = insn_cmov_loc(CmovCc::Ne, d, t_loc);
    let l1 = s1.len() as int;
    let l2 = s2.len() as int;
    assert(l1 == 3 || l1 == 8);
    assert(l2 == 4 || l2 == 9);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, d, f_loc);
    lemma_decode_cmov_loc(code, pos + l1, CmovCc::Ne, d, t_loc);
    lemma_stream_step_plain(code, pos + l1, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_select_suffix_spill_chain(
    code: Seq<u8>,
    pos: int,
    ds: u8,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, insn_load_loc(PhysReg::R10, f_loc) + insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc) + insn_store_spill(PhysReg::R10, ds as nat)),
        pos + (insn_load_loc(PhysReg::R10, f_loc) + insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc) + insn_store_spill(PhysReg::R10, ds as nat)).len() < code.len(),
        max_rem >= 3,
    ensures ({
        let end = pos + (insn_load_loc(PhysReg::R10, f_loc) + insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc) + insn_store_spill(PhysReg::R10, ds as nat)).len();
        &&& (validator::spec_stream_valid(code, end, max_rem - 3) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let s1 = insn_load_loc(PhysReg::R10, f_loc);
    let s2 = insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc);
    let s3 = insn_store_spill(PhysReg::R10, ds as nat);
    let l1 = s1.len() as int;
    let l2 = s2.len() as int;
    assert(l1 == 3 || l1 == 8);
    assert(l2 == 4 || l2 == 9);
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, PhysReg::R10, f_loc);
    lemma_decode_cmov_loc(code, pos + l1, CmovCc::Ne, PhysReg::R10, t_loc);
    lemma_decode_store_spill(code, pos + l1 + l2, PhysReg::R10, ds as nat);
    lemma_stream_step_plain(code, pos + l1 + l2, 8, max_rem - 2, target);
    lemma_stream_step_plain(code, pos + l1, l2, max_rem - 1, target);
    lemma_stream_step_plain(code, pos, l1, max_rem, target);
}

proof fn lemma_decode_select_suffix_chain(
    code: Seq<u8>,
    pos: int,
    dst: AllocLoc,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_select_suffix_bytes(dst, t_loc, f_loc)),
        pos + spec_emit_select_suffix_bytes(dst, t_loc, f_loc).len() < code.len(),
        max_rem >= spec_emit_select_suffix_insns(dst, t_loc, f_loc) as int,
    ensures ({
        let end = pos + spec_emit_select_suffix_bytes(dst, t_loc, f_loc).len();
        let cnt = spec_emit_select_suffix_insns(dst, t_loc, f_loc) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if t_loc == dst {
                let s1 = insn_cmov_loc(CmovCc::E, d, f_loc);
                let l1 = s1.len() as int;
                assert(l1 == 4 || l1 == 9);
                lemma_decode_cmov_loc(code, pos, CmovCc::E, d, f_loc);
                lemma_stream_step_plain(code, pos, l1, max_rem, target);
            } else if f_loc == dst {
                let s1 = insn_cmov_loc(CmovCc::Ne, d, t_loc);
                let l1 = s1.len() as int;
                assert(l1 == 4 || l1 == 9);
                lemma_decode_cmov_loc(code, pos, CmovCc::Ne, d, t_loc);
                lemma_stream_step_plain(code, pos, l1, max_rem, target);
            } else {
                lemma_decode_select_suffix_reg2_chain(code, pos, d, t_loc, f_loc, max_rem, target);
            }
        }
        AllocLoc::Spill(ds) => {
            lemma_decode_select_suffix_spill_chain(code, pos, ds, t_loc, f_loc, max_rem, target);
        }
    }
}

proof fn lemma_decode_select_node_plan_chain(
    code: Seq<u8>,
    pos: int,
    dst: AllocLoc,
    c_loc: AllocLoc,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
    max_rem: int,
    target: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        matches_at(code, pos, spec_emit_select_bytes(dst, c_loc, t_loc, f_loc)),
        pos + spec_emit_select_bytes(dst, c_loc, t_loc, f_loc).len() < code.len(),
        max_rem >= spec_emit_select_insns(dst, c_loc, t_loc, f_loc) as int,
    ensures ({
        let end = pos + spec_emit_select_bytes(dst, c_loc, t_loc, f_loc).len();
        let cnt = spec_emit_select_insns(dst, c_loc, t_loc, f_loc) as int;
        &&& (validator::spec_stream_valid(code, end, max_rem - cnt) ==> validator::spec_stream_valid(code, pos, max_rem))
        &&& (validator::spec_stream_branches_aligned(code, end) ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, end) ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, end, target) ==> validator::spec_stream_is_start(code, pos, target))
    }),
{
    let pre = spec_emit_select_prefix_bytes(c_loc);
    let suf = spec_emit_select_suffix_bytes(dst, t_loc, f_loc);
    lemma_matches_at_concat(code, pos, pre, suf);
    let mid = pos + pre.len();
    let pre_cnt = spec_emit_select_prefix_insns(c_loc) as int;
    lemma_decode_select_suffix_chain(code, mid, dst, t_loc, f_loc, max_rem - pre_cnt, target);
    lemma_decode_select_prefix_chain(code, pos, c_loc, max_rem, target);
}

proof fn lemma_decode_nodes_plan_suffix(
    b: BlockIr,
    plan: RegPlan,
    k: int,
    max_rem_end: int,
    target: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        0 <= k <= b.node_count_spec(),
        max_rem_end >= 0,
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let pos = spec_node_offset_plan(b.nodes_spec(), plan, k);
        let stp = spec_store_out_pos_plan(b, plan);
        let rem_insns = (spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
            - spec_nodes_insns_plan(b.nodes_spec(), plan, k)) as int;
        &&& (validator::spec_stream_valid(code, stp, max_rem_end)
                ==> validator::spec_stream_valid(code, pos, max_rem_end + rem_insns))
        &&& (validator::spec_stream_branches_aligned(code, stp)
                ==> validator::spec_stream_branches_aligned(code, pos))
        &&& (!validator::spec_stream_uses_avx2(code, stp)
                ==> !validator::spec_stream_uses_avx2(code, pos))
        &&& (validator::spec_stream_is_start(code, stp, target)
                ==> validator::spec_stream_is_start(code, pos, target))
    }),
    decreases b.node_count_spec() - k,
{
    let n = b.node_count_spec();
    lemma_nodes_insns_plan_mono(b.nodes_spec(), plan, k, n);
    if k < n {
        lemma_decode_nodes_plan_suffix(b, plan, k + 1, max_rem_end, target);
        lemma_emit_block_plan_layout(b, plan);
        lemma_emit_block_plan_node_slice(b, plan, k);
        lemma_emit_nodes_plan_len_mono(b.nodes_spec(), plan, k + 1, n);
        lemma_nodes_insns_plan_mono(b.nodes_spec(), plan, k + 1, n);
        let code = spec_emit_block_with_plan(b, plan);
        let pos = spec_node_offset_plan(b.nodes_spec(), plan, k);
        let rem_insns = (spec_nodes_insns_plan(b.nodes_spec(), plan, n)
            - spec_nodes_insns_plan(b.nodes_spec(), plan, k)) as int;
        assert(block_ir::node_wf_at(b.nodes_spec()[k], k, b.read_mask_spec()));
        lemma_decode_one_node_plan_chain(code, pos, b.nodes_spec()[k], plan, k, max_rem_end + rem_insns, target);
    }
}

#[verifier::rlimit(30)]
proof fn lemma_admit_walk_prologue_plan(
    code: Seq<u8>,
    has_frame: bool,
    ep: int,
    max_rem_body: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        spec_body_start(has_frame) < ep < code.len(),
        max_rem_body >= 0,
        matches_at(code, 0, spec_prologue_plan(has_frame)),
        matches_at(code, spec_loop_hdr_pos(has_frame), insn_cmp_r8_r9()),
        matches_at(code, spec_loop_hdr_pos(has_frame) + 3, insn_jae_rel32((ep - spec_body_start(has_frame)) as u32)),
        validator::spec_stream_valid(code, spec_body_start(has_frame), max_rem_body),
        validator::spec_stream_branches_aligned(code, spec_body_start(has_frame)),
        !validator::spec_stream_uses_avx2(code, spec_body_start(has_frame)),
        validator::spec_stream_is_start(code, spec_body_start(has_frame), ep),
    ensures
        validator::spec_stream_valid(code, 0, max_rem_body + spec_prologue_insns(has_frame) as int + 2),
        validator::spec_stream_branches_aligned(code, 0),
        !validator::spec_stream_uses_avx2(code, 0),
        validator::spec_stream_is_start(code, 0, spec_loop_hdr_pos(has_frame)),
        validator::spec_stream_is_start(code, 0, ep),
{
    let lhp = spec_loop_hdr_pos(has_frame);
    let bs = spec_body_start(has_frame);
    let base: int = if has_frame { 7 } else { 0 };
    assert(lhp == base + 15);
    assert(bs == lhp + 9);

    let core = seq![
        0x49u8, 0x89u8, 0xD1u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x31u8, 0xC0u8,
    ];
    if has_frame {
        lemma_matches_at_concat(code, 0, insn_sub_rsp_256(), core);
        lemma_decode_sub_rsp_256(code, 0);
    }
    assert(matches_at(code, base, core));
    assert(matches_at(code, base, insn_mov_r9_rdx())) by {
        assert(core[0] == 0x49u8 && core[1] == 0x89u8 && core[2] == 0xD1u8);
    };
    assert(matches_at(code, base + 3, insn_add_r9_r9())) by {
        assert(core[3] == 0x4Du8 && core[4] == 0x01u8 && core[5] == 0xC9u8);
    };
    assert(matches_at(code, base + 6, insn_add_r9_r9())) by {
        assert(core[6] == 0x4Du8 && core[7] == 0x01u8 && core[8] == 0xC9u8);
    };
    assert(matches_at(code, base + 9, insn_add_r9_r9())) by {
        assert(core[9] == 0x4Du8 && core[10] == 0x01u8 && core[11] == 0xC9u8);
    };
    assert(matches_at(code, base + 12, insn_xor_r8_r8())) by {
        assert(core[12] == 0x4Du8 && core[13] == 0x31u8 && core[14] == 0xC0u8);
    };

    assert(((0xD1u8 >> 6u8) & 3u8) == 3u8 && ((0xC9u8 >> 6u8) & 3u8) == 3u8
        && ((0xC0u8 >> 6u8) & 3u8) == 3u8 && ((0xC8u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);

    lemma_decode_reg3(code, base, 0x49u8, 0x89u8, 0xD1u8);
    lemma_decode_reg3(code, base + 3, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, base + 6, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, base + 9, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, base + 12, 0x4Du8, 0x31u8, 0xC0u8);
    lemma_decode_reg3(code, lhp, 0x4Du8, 0x39u8, 0xC8u8);
    lemma_decode_jae_rel32(code, lhp + 3, ep);

    // Step jae (lhp + 3 -> bs)
    assert(validator::spec_stream_valid(code, lhp + 3, max_rem_body + 1));
    assert(!validator::spec_stream_uses_avx2(code, lhp + 3));
    assert(validator::spec_stream_is_start(code, lhp + 3, ep));

    // Step cmp (lhp -> lhp + 3)
    lemma_stream_step_plain(code, lhp, 3, max_rem_body + 2, ep);
    assert(validator::spec_stream_is_start(code, lhp, lhp));

    // Walk back through the 5 core prologue instructions (base + 12 down to base)
    lemma_stream_step_plain(code, base + 12, 3, max_rem_body + 3, ep);
    lemma_stream_step_plain(code, base + 12, 3, max_rem_body + 3, lhp);
    lemma_stream_step_plain(code, base + 9, 3, max_rem_body + 4, ep);
    lemma_stream_step_plain(code, base + 9, 3, max_rem_body + 4, lhp);
    lemma_stream_step_plain(code, base + 6, 3, max_rem_body + 5, ep);
    lemma_stream_step_plain(code, base + 6, 3, max_rem_body + 5, lhp);
    lemma_stream_step_plain(code, base + 3, 3, max_rem_body + 6, ep);
    lemma_stream_step_plain(code, base + 3, 3, max_rem_body + 6, lhp);
    lemma_stream_step_plain(code, base, 3, max_rem_body + 7, ep);
    lemma_stream_step_plain(code, base, 3, max_rem_body + 7, lhp);

    if has_frame {
        lemma_stream_step_plain(code, 0, 7, max_rem_body + 8, ep);
        lemma_stream_step_plain(code, 0, 7, max_rem_body + 8, lhp);
    }
    // Now `spec_stream_is_start(code, 0, ep)` holds, so `jae` at `lhp + 3` is branch-aligned!
    assert(validator::spec_stream_branches_aligned(code, lhp + 3));
    lemma_stream_step_plain(code, lhp, 3, max_rem_body + 2, ep);
    lemma_stream_step_plain(code, base + 12, 3, max_rem_body + 3, ep);
    lemma_stream_step_plain(code, base + 9, 3, max_rem_body + 4, ep);
    lemma_stream_step_plain(code, base + 6, 3, max_rem_body + 5, ep);
    lemma_stream_step_plain(code, base + 3, 3, max_rem_body + 6, ep);
    lemma_stream_step_plain(code, base, 3, max_rem_body + 7, ep);
    if has_frame {
        lemma_stream_step_plain(code, 0, 7, max_rem_body + 8, ep);
    }
}

proof fn lemma_admit_epilogue_plan(code: Seq<u8>, has_frame: bool, ep: int, max_rem_epi: int)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        0 <= ep < code.len(),
        code.len() == ep + spec_epilogue_plan(has_frame).len(),
        max_rem_epi >= spec_epilogue_insns(has_frame) as int,
        matches_at(code, ep, spec_epilogue_plan(has_frame)),
    ensures
        validator::spec_stream_valid(code, ep, max_rem_epi),
        validator::spec_stream_branches_aligned(code, ep),
        !validator::spec_stream_uses_avx2(code, ep),
        validator::spec_stream_is_start(code, ep, ep),
{
    assert(validator::spec_stream_branches_aligned(code, code.len() as int));
    assert(!validator::spec_stream_uses_avx2(code, code.len() as int));
    if has_frame {
        lemma_matches_at_concat(code, ep, insn_add_rsp_256(), insn_ud2());
        lemma_decode_add_rsp_256(code, ep);
        lemma_decode_ud2(code, ep + 7);
        assert(validator::spec_stream_valid(code, ep + 7, max_rem_epi - 1));
        assert(validator::spec_stream_branches_aligned(code, ep + 7));
        assert(!validator::spec_stream_uses_avx2(code, ep + 7));
        lemma_stream_step_plain(code, ep, 7, max_rem_epi, ep);
    } else {
        lemma_decode_ud2(code, ep);
        assert(validator::spec_stream_valid(code, ep, max_rem_epi));
        assert(validator::spec_stream_branches_aligned(code, ep));
        assert(!validator::spec_stream_uses_avx2(code, ep));
    }
    assert(validator::spec_stream_is_start(code, ep, ep));
}

proof fn lemma_admit_store_out_plan(
    code: Seq<u8>, wcol: nat, root_loc: AllocLoc, stp: int, lp: int, max_rem: int, ep: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        wcol < MAX_COLS,
        0 <= stp < lp < code.len(),
        lp == stp + spec_store_out_plan(wcol, root_loc).len(),
        max_rem >= spec_store_out_insns(root_loc) as int,
        matches_at(code, stp, spec_store_out_plan(wcol, root_loc)),
        validator::spec_stream_valid(code, lp, max_rem - spec_store_out_insns(root_loc) as int),
        validator::spec_stream_branches_aligned(code, lp),
        !validator::spec_stream_uses_avx2(code, lp),
        validator::spec_stream_is_start(code, lp, ep),
    ensures
        validator::spec_stream_valid(code, stp, max_rem),
        validator::spec_stream_branches_aligned(code, stp),
        !validator::spec_stream_uses_avx2(code, stp),
        validator::spec_stream_is_start(code, stp, ep),
{
    match root_loc {
        AllocLoc::Reg(r) => {
            lemma_decode_store_col_reg(code, stp, to_phys(r), wcol);
            lemma_stream_step_plain(code, stp, 8, max_rem, ep);
        }
        AllocLoc::Spill(s) => {
            let s1 = insn_load_spill(PhysReg::R10, s as nat);
            let s2 = insn_store_col_reg(PhysReg::R10, wcol);
            lemma_matches_at_concat(code, stp, s1, s2);
            lemma_decode_load_spill(code, stp, PhysReg::R10, s as nat);
            lemma_decode_store_col_reg(code, stp + 8, PhysReg::R10, wcol);
            lemma_stream_step_plain_2(code, stp, 8, 8, max_rem, ep);
        }
    }
}

proof fn lemma_admit_tail_and_epilogue_plan(
    code: Seq<u8>,
    has_frame: bool,
    wcol: nat,
    root_loc: AllocLoc,
    stp: int,
    lp: int,
    ep: int,
    max_rem_end: int,
)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        wcol < MAX_COLS,
        0 <= spec_loop_hdr_pos(has_frame) < stp < lp < ep < code.len(),
        lp == stp + spec_store_out_plan(wcol, root_loc).len(),
        ep == lp + LATCH_LEN,
        code.len() == ep + spec_epilogue_plan(has_frame).len(),
        max_rem_end >= spec_store_out_insns(root_loc) as int + 2 + spec_epilogue_insns(has_frame) as int,
        matches_at(code, stp, spec_store_out_plan(wcol, root_loc)),
        matches_at(code, lp, insn_add_r8_8()),
        matches_at(code, lp + 4, insn_jmp_rel32((0x1_0000_0000int + spec_loop_hdr_pos(has_frame) - ep) as u32)),
        matches_at(code, ep, spec_epilogue_plan(has_frame)),
        validator::spec_stream_is_start(code, 0, spec_loop_hdr_pos(has_frame)),
    ensures
        validator::spec_stream_valid(code, stp, max_rem_end),
        validator::spec_stream_branches_aligned(code, stp),
        !validator::spec_stream_uses_avx2(code, stp),
        validator::spec_stream_is_start(code, stp, ep),
{
    let lhp = spec_loop_hdr_pos(has_frame);
    let s_insns = spec_store_out_insns(root_loc) as int;
    lemma_admit_epilogue_plan(code, has_frame, ep, max_rem_end - s_insns - 2);

    lemma_decode_jmp_rel32(code, lp + 4, lhp);
    assert(validator::spec_stream_valid(code, lp + 4, max_rem_end - s_insns - 1));
    assert(validator::spec_stream_branches_aligned(code, lp + 4));
    assert(!validator::spec_stream_uses_avx2(code, lp + 4));
    assert(validator::spec_stream_is_start(code, lp + 4, ep));

    lemma_decode_add_r8_8(code, lp);
    lemma_stream_step_plain(code, lp, 4, max_rem_end - s_insns, ep);

    lemma_admit_store_out_plan(code, wcol, root_loc, stp, lp, max_rem_end, ep);
}

proof fn lemma_admit_prologue_is_start(code: Seq<u8>, has_frame: bool)
    requires
        code.len() <= validator::MAX_BLOCK_BYTES,
        spec_loop_hdr_pos(has_frame) < code.len(),
        matches_at(code, 0, spec_prologue_plan(has_frame)),
    ensures
        validator::spec_stream_is_start(code, 0, spec_loop_hdr_pos(has_frame)),
{
    let lhp = spec_loop_hdr_pos(has_frame);
    let base: int = if has_frame { 7 } else { 0 };
    let core = seq![
        0x49u8, 0x89u8, 0xD1u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x31u8, 0xC0u8,
    ];
    if has_frame {
        lemma_matches_at_concat(code, 0, insn_sub_rsp_256(), core);
        lemma_decode_sub_rsp_256(code, 0);
    }
    assert(matches_at(code, base, core));
    assert(matches_at(code, base, insn_mov_r9_rdx())) by {
        assert(core[0] == 0x49u8 && core[1] == 0x89u8 && core[2] == 0xD1u8);
    };
    assert(matches_at(code, base + 3, insn_add_r9_r9())) by {
        assert(core[3] == 0x4Du8 && core[4] == 0x01u8 && core[5] == 0xC9u8);
    };
    assert(matches_at(code, base + 6, insn_add_r9_r9())) by {
        assert(core[6] == 0x4Du8 && core[7] == 0x01u8 && core[8] == 0xC9u8);
    };
    assert(matches_at(code, base + 9, insn_add_r9_r9())) by {
        assert(core[9] == 0x4Du8 && core[10] == 0x01u8 && core[11] == 0xC9u8);
    };
    assert(matches_at(code, base + 12, insn_xor_r8_r8())) by {
        assert(core[12] == 0x4Du8 && core[13] == 0x31u8 && core[14] == 0xC0u8);
    };
    assert(((0xD1u8 >> 6u8) & 3u8) == 3u8 && ((0xC9u8 >> 6u8) & 3u8) == 3u8
        && ((0xC0u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    lemma_decode_reg3(code, base, 0x49u8, 0x89u8, 0xD1u8);
    lemma_decode_reg3(code, base + 3, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, base + 6, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, base + 9, 0x4Du8, 0x01u8, 0xC9u8);
    lemma_decode_reg3(code, base + 12, 0x4Du8, 0x31u8, 0xC0u8);

    assert(validator::spec_stream_is_start(code, lhp, lhp));
    lemma_stream_step_plain(code, base + 12, 3, 1, lhp);
    lemma_stream_step_plain(code, base + 9, 3, 1, lhp);
    lemma_stream_step_plain(code, base + 6, 3, 1, lhp);
    lemma_stream_step_plain(code, base + 3, 3, 1, lhp);
    lemma_stream_step_plain(code, base, 3, 1, lhp);
    if has_frame {
        lemma_stream_step_plain(code, 0, 7, 1, lhp);
    }
}

pub proof fn lemma_spec_emit_plan_validator_admitted(b: BlockIr, plan: RegPlan)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        &&& code.len() <= MAX_EMITTED_BYTES
        &&& code.len() <= validator::MAX_BLOCK_BYTES
        &&& validator::spec_stream_valid(code, 0, validator::MAX_BLOCK_INSNS as int)
        &&& validator::spec_stream_branches_aligned(code, 0)
        &&& !validator::spec_stream_uses_avx2(code, 0)
    }),
{
    lemma_emit_block_plan_layout(b, plan);
    let hf = spec_has_frame(plan);
    let code = spec_emit_block_with_plan(b, plan);
    let stp = spec_store_out_pos_plan(b, plan);
    let lp = spec_latch_pos_plan(b, plan);
    let ep = spec_epilogue_pos_plan(b, plan);
    let root_loc = spec_root_loc(b, plan);

    lemma_admit_prologue_is_start(code, hf);

    let tail_insns = spec_store_out_insns(root_loc) as int + 2 + spec_epilogue_insns(hf) as int;
    let body_insns = spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec()) as int;
    let extra = (validator::MAX_BLOCK_INSNS as int) - (spec_block_insn_count_plan(b, plan) as int);
    let max_rem_end = tail_insns + extra;

    lemma_admit_tail_and_epilogue_plan(code, hf, b.write_col_spec() as nat, root_loc, stp, lp, ep, max_rem_end);
    lemma_decode_nodes_plan_suffix(b, plan, 0, max_rem_end, ep);
    lemma_admit_walk_prologue_plan(code, hf, ep, max_rem_end + body_insns);
}

/// **Theorem 1 (Default `spec_emit_block` Validator Admission):**
pub proof fn lemma_spec_emit_validator_admitted(b: BlockIr)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
    ensures ({
        let code = spec_emit_block(b);
        &&& code.len() <= MAX_EMITTED_BYTES
        &&& code.len() <= validator::MAX_BLOCK_BYTES
        &&& validator::spec_stream_valid(code, 0, validator::MAX_BLOCK_INSNS as int)
        &&& validator::spec_stream_branches_aligned(code, 0)
        &&& !validator::spec_stream_uses_avx2(code, 0)
    }),
{
    lemma_effective_plan_valid(b);
    lemma_spec_emit_plan_validator_admitted(b, spec_effective_plan(b));
}

// ============================================================================
// Section 5: Theorem 2 — Byte-Level Machine-Code Semantic Refinement Proof
// ============================================================================

proof fn lemma_step_sub_rsp_256(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_sub_rsp_256()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 7, rsp: st.rsp - 256, cf: spec_u64_mod(st.rsp) < 256int, flags_valid: false, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_sub_rsp_256();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]
        && code[p + 3] == pat[3] && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6]);
    assert(u32_b0(256u32) == 0u8 && u32_b1(256u32) == 1u8 && u32_b2(256u32) == 0u8 && u32_b3(256u32) == 0u8) by (bit_vector);
    lemma_read_u32_le_bytes(code, p + 3, 256u32);
}

proof fn lemma_step_add_rsp_256(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_add_rsp_256()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 7, rsp: st.rsp + 256, cf: spec_u64_mod(st.rsp) + 256int >= 0x1_0000_0000_0000_0000int, flags_valid: false, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_add_rsp_256();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]
        && code[p + 3] == pat[3] && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6]);
    assert(u32_b0(256u32) == 0u8 && u32_b1(256u32) == 1u8 && u32_b2(256u32) == 0u8 && u32_b3(256u32) == 0u8) by (bit_vector);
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
        spec_step_x86(code, st) == (X86State { rip: st.rip + 3, r9: u64_add(st.r9, st.r9), cf: spec_add_cf(st.r9, st.r9), flags_valid: false, ..st }),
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
        spec_step_x86(code, st) == (X86State { rip: st.rip + 3, r8: 0u64, cf: false, flags_valid: false, ..st }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_xor_r8_r8();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
    let r8v = st.r8;
    assert((r8v ^ r8v) == 0u64) by (bit_vector);
}

proof fn lemma_step_cmp_r8_r9(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_cmp_r8_r9()),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 3,
            cf: st.r8 < st.r9,
            zf: st.r8 == st.r9,
            sf: spec_sub_sf(st.r8, st.r9),
            of: spec_sub_of(st.r8, st.r9),
            flags_valid: true,
            ..st
        }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_cmp_r8_r9();
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
}

proof fn lemma_step_jae_not_taken(code: Seq<u8>, st: X86State, rel: u32)
    requires
        !st.halted && !st.faulted,
        st.flags_valid,
        st.cf,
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
        !st.halted && !st.faulted,
        st.flags_valid,
        !st.cf,
        st.rip + 6 < tgt < code.len(),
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

proof fn lemma_step_add_r8_8(code: Seq<u8>, st: X86State)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_add_r8_8()),
    ensures
        spec_step_x86(code, st) == (X86State { rip: st.rip + 4, r8: u64_add(st.r8, 8u64), cf: spec_add_cf(st.r8, 8u64), flags_valid: false, ..st }),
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

proof fn lemma_step_movabs_reg(code: Seq<u8>, st: X86State, r: PhysReg, v: u64)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_movabs_reg(r, v)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(X86State { rip: st.rip + 10, ..st }, r, v),
{
    reveal(spec_step_x86);
    lemma_movabs_bits(r);
    let p = st.rip as int;
    let pat = insn_movabs_reg(r, v);
    assert(code[p] == pat[0] && code[p + 1] == pat[1]
        && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5]
        && code[p + 6] == pat[6] && code[p + 7] == pat[7]
        && code[p + 8] == pat[8] && code[p + 9] == pat[9]);
    lemma_read_u64_le_bytes(code, p + 2, v);
}

proof fn lemma_step_load_col_reg(code: Seq<u8>, st: X86State, r: PhysReg, col: nat, row: int)
    requires
        !st.halted && !st.faulted,
        col < MAX_COLS,
        0 <= row < MAX_ROWS,
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        st.table[col as int].len() == MAX_ROWS,
        matches_at(code, st.rip as int, insn_load_col_reg(r, col)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(X86State { rip: st.rip + 8, ..st }, r, st.table[col as int][row]),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(r);
    let p = st.rip as int;
    let pat = insn_load_col_reg(r, col);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (col * 512) as u32);
}

proof fn lemma_step_store_col_reg(code: Seq<u8>, st: X86State, r: PhysReg, col: nat, row: int)
    requires
        !st.halted && !st.faulted,
        col < MAX_COLS,
        0 <= row < MAX_ROWS,
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        st.table[col as int].len() == MAX_ROWS,
        matches_at(code, st.rip as int, insn_store_col_reg(r, col)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 8,
            table: st.table.update(col as int, st.table[col as int].update(row, read_phys_reg(st, r))),
            ..st
        }),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(r);
    let p = st.rip as int;
    let pat = insn_store_col_reg(r, col);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (col * 512) as u32);
}

proof fn lemma_step_store_spill(code: Seq<u8>, st: X86State, r: PhysReg, slot: nat)
    requires
        slot < MAX_NODES,
        !st.halted && !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_store_spill(r, slot)),
    ensures
        spec_step_x86(code, st) == (X86State {
            rip: st.rip + 8,
            scratch: st.scratch.update(slot as int, read_phys_reg(st, r)),
            ..st
        }),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(r);
    let p = st.rip as int;
    let pat = insn_store_spill(r, slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (slot * 8) as u32);
}

proof fn lemma_step_load_spill(code: Seq<u8>, st: X86State, r: PhysReg, slot: nat)
    requires
        slot < MAX_NODES,
        !st.halted && !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_load_spill(r, slot)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(X86State { rip: st.rip + 8, ..st }, r, st.scratch[slot as int]),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(r);
    let p = st.rip as int;
    let pat = insn_load_spill(r, slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
        && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
    lemma_read_u32_le_bytes(code, p + 4, (slot * 8) as u32);
}

proof fn lemma_step_mov_reg(code: Seq<u8>, st: X86State, dst: PhysReg, src: PhysReg)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_mov_reg(dst, src)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(X86State { rip: st.rip + 3, ..st }, dst, read_phys_reg(st, src)),
{
    reveal(spec_step_x86);
    lemma_modrm_reg_rm_bits(src, dst);
    let p = st.rip as int;
    let pat = insn_mov_reg(dst, src);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
    // Disjointness from `49 89 D1` (`mov r9, rdx`): modrm_reg_rm is never 0xD1.
    assert(modrm_reg_rm(src, dst) != 0xD1u8);
}

proof fn lemma_step_alu_reg(code: Seq<u8>, st: X86State, op: BinAluOp, dst: PhysReg, src: PhysReg)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_alu_reg(op, dst, src)),
    ensures ({
        let lhs = read_phys_reg(st, dst);
        let rhs = read_phys_reg(st, src);
        spec_step_x86(code, st) == write_phys_reg(
            X86State { rip: (st.rip + insn_alu_reg(op, dst, src).len()) as nat, cf: eval_bin_op_cf(op, lhs, rhs), flags_valid: false, ..st },
            dst,
            eval_bin_op(op, lhs, rhs),
        )
    }),
{
    reveal(spec_step_x86);
    let p = st.rip as int;
    let pat = insn_alu_reg(op, dst, src);
    match op {
        BinAluOp::Mul => {
            lemma_modrm_reg_rm_bits(dst, src);
            assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
        }
        _ => {
            lemma_modrm_reg_rm_bits(src, dst);
            assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
            // Disjointness from fixed prologue/loop insns (`4D 01 C9`, `4D 31 C0`):
            assert(!(rex_w_rb(src, dst) == 0x4Du8 && modrm_reg_rm(src, dst) == 0xC9u8));
            assert(!(rex_w_rb(src, dst) == 0x4Du8 && modrm_reg_rm(src, dst) == 0xC0u8));
        }
    }
}

proof fn lemma_step_alu_spill(code: Seq<u8>, st: X86State, op: BinAluOp, dst: PhysReg, slot: nat)
    requires
        slot < MAX_NODES,
        !st.halted && !st.faulted,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_alu_spill(op, dst, slot)),
    ensures ({
        let lhs = read_phys_reg(st, dst);
        let rhs = st.scratch[slot as int];
        spec_step_x86(code, st) == write_phys_reg(
            X86State { rip: (st.rip + insn_alu_spill(op, dst, slot).len()) as nat, cf: eval_bin_op_cf(op, lhs, rhs), flags_valid: false, ..st },
            dst,
            eval_bin_op(op, lhs, rhs),
        )
    }),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(dst);
    let p = st.rip as int;
    let pat = insn_alu_spill(op, dst, slot);
    match op {
        BinAluOp::Mul => {
            assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]
                && code[p + 3] == pat[3] && code[p + 4] == pat[4]
                && code[p + 5] == pat[5] && code[p + 6] == pat[6]
                && code[p + 7] == pat[7] && code[p + 8] == pat[8]);
            lemma_read_u32_le_bytes(code, p + 5, (slot * 8) as u32);
        }
        _ => {
            assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]
                && code[p + 4] == pat[4] && code[p + 5] == pat[5] && code[p + 6] == pat[6] && code[p + 7] == pat[7]);
            lemma_read_u32_le_bytes(code, p + 4, (slot * 8) as u32);
        }
    }
}

proof fn lemma_step_load_loc(code: Seq<u8>, st: X86State, dst: PhysReg, src: AllocLoc)
    requires
        !st.halted && !st.faulted,
        match src {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < MAX_NODES && st.rsp == -FRAME_BYTES && st.scratch.len() == MAX_NODES,
        },
        matches_at(code, st.rip as int, insn_load_loc(dst, src)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(
            X86State { rip: (st.rip + insn_load_loc(dst, src).len()) as nat, ..st },
            dst,
            read_alloc_loc(st, src),
        ),
{
    match src {
        AllocLoc::Reg(sr) => lemma_step_mov_reg(code, st, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_step_load_spill(code, st, dst, slot as nat),
    }
}

proof fn lemma_step_alu_loc(code: Seq<u8>, st: X86State, op: BinAluOp, dst: PhysReg, src: AllocLoc)
    requires
        !st.halted && !st.faulted,
        match src {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < MAX_NODES && st.rsp == -FRAME_BYTES && st.scratch.len() == MAX_NODES,
        },
        matches_at(code, st.rip as int, insn_alu_loc(op, dst, src)),
    ensures ({
        let lhs = read_phys_reg(st, dst);
        let rhs = read_alloc_loc(st, src);
        spec_step_x86(code, st) == write_phys_reg(
            X86State { rip: (st.rip + insn_alu_loc(op, dst, src).len()) as nat, cf: eval_bin_op_cf(op, lhs, rhs), flags_valid: false, ..st },
            dst,
            eval_bin_op(op, lhs, rhs),
        )
    }),
{
    match src {
        AllocLoc::Reg(sr) => lemma_step_alu_reg(code, st, op, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_step_alu_spill(code, st, op, dst, slot as nat),
    }
}

proof fn lemma_step_shift_reg(code: Seq<u8>, st: X86State, op: ShiftOp, dst: PhysReg, imm: u8)
    requires
        !st.halted && !st.faulted,
        imm < 64u8,
        matches_at(code, st.rip as int, insn_shift_reg(op, dst, imm)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(
            X86State { rip: (st.rip + 4) as nat, flags_valid: false, ..st },
            dst,
            eval_shift_op(op, read_phys_reg(st, dst), imm),
        ),
{
    reveal(spec_step_x86);
    lemma_b2_reg_bits(dst);
    let p = st.rip as int;
    let pat = insn_shift_reg(op, dst, imm);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
}

proof fn lemma_step_cmp_reg(code: Seq<u8>, st: X86State, lhs: PhysReg, rhs: PhysReg)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_cmp_reg(lhs, rhs)),
    ensures ({
        let a = read_phys_reg(st, lhs);
        let b = read_phys_reg(st, rhs);
        spec_step_x86(code, st) == X86State {
            rip: (st.rip + 3) as nat,
            cf: a < b,
            zf: a == b,
            sf: spec_sub_sf(a, b),
            of: spec_sub_of(a, b),
            flags_valid: true,
            ..st
        }
    }),
{
    reveal(spec_step_x86);
    lemma_modrm_reg_rm_bits(rhs, lhs);
    let p = st.rip as int;
    let pat = insn_cmp_reg(lhs, rhs);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2]);
    // Disjoint from fixed `cmp r8, r9` (4D 39 C8): `PhysReg` never encodes `r8`/`r9`.
    assert(pat[2] != 0xC8u8 || pat[0] != 0x4Du8);
}

proof fn lemma_step_cmp_spill(code: Seq<u8>, st: X86State, lhs: PhysReg, slot: nat)
    requires
        !st.halted && !st.faulted,
        (slot as int) < MAX_NODES,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_cmp_spill(lhs, slot)),
    ensures ({
        let a = read_phys_reg(st, lhs);
        let b = st.scratch[slot as int];
        spec_step_x86(code, st) == X86State {
            rip: (st.rip + 8) as nat,
            cf: a < b,
            zf: a == b,
            sf: spec_sub_sf(a, b),
            of: spec_sub_of(a, b),
            flags_valid: true,
            ..st
        }
    }),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(lhs);
    let p = st.rip as int;
    let d = (slot * 8) as u32;
    let pat = insn_cmp_spill(lhs, slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
    lemma_read_u32_le_bytes(code, p + 4, d);
    assert(spec_sign_ext_i32(d) == (slot * 8) as int);
}

proof fn lemma_step_cmp_loc(code: Seq<u8>, st: X86State, lhs: PhysReg, rhs: AllocLoc)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_cmp_loc(lhs, rhs)),
        match rhs {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(slot) => (slot as int) < MAX_NODES && st.rsp == -FRAME_BYTES && st.scratch.len() == MAX_NODES,
        },
    ensures ({
        let a = read_phys_reg(st, lhs);
        let b = read_alloc_loc(st, rhs);
        spec_step_x86(code, st) == X86State {
            rip: (st.rip + insn_cmp_loc(lhs, rhs).len()) as nat,
            cf: a < b,
            zf: a == b,
            sf: spec_sub_sf(a, b),
            of: spec_sub_of(a, b),
            flags_valid: true,
            ..st
        }
    }),
{
    match rhs {
        AllocLoc::Reg(sr) => lemma_step_cmp_reg(code, st, lhs, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_step_cmp_spill(code, st, lhs, slot as nat),
    }
}

proof fn lemma_step_cmp_zero_reg(code: Seq<u8>, st: X86State, reg: PhysReg)
    requires
        !st.halted && !st.faulted,
        matches_at(code, st.rip as int, insn_cmp_zero_reg(reg)),
    ensures ({
        let a = read_phys_reg(st, reg);
        spec_step_x86(code, st) == X86State {
            rip: (st.rip + 4) as nat,
            cf: false,
            zf: a == 0u64,
            sf: spec_sign_bit(a),
            of: false,
            flags_valid: true,
            ..st
        }
    }),
{
    reveal(spec_step_x86);
    lemma_b2_reg_bits(reg);
    let p = st.rip as int;
    let pat = insn_cmp_zero_reg(reg);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
    assert(pat[2] != 0xC0u8);
}

proof fn lemma_step_setcc_reg(code: Seq<u8>, st: X86State, op: CmpOp, dst: PhysReg)
    requires
        !st.halted && !st.faulted,
        st.flags_valid,
        matches_at(code, st.rip as int, insn_setcc_reg(op, dst)),
    ensures
        spec_step_x86(code, st) == write_phys_reg(
            X86State { rip: (st.rip + 4) as nat, ..st },
            dst,
            spec_write_low_byte(read_phys_reg(st, dst), spec_setcc_cond(op, st)),
        ),
{
    reveal(spec_step_x86);
    lemma_b2_reg_bits(dst);
    let p = st.rip as int;
    let pat = insn_setcc_reg(op, dst);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
}

proof fn lemma_step_cmov_reg(code: Seq<u8>, st: X86State, cc: CmovCc, dst: PhysReg, src: PhysReg)
    requires
        !st.halted && !st.faulted,
        st.flags_valid,
        matches_at(code, st.rip as int, insn_cmov_reg(cc, dst, src)),
    ensures
        spec_step_x86(code, st) == (if spec_cmov_cond(cc, st) {
            write_phys_reg(X86State { rip: (st.rip + 4) as nat, ..st }, dst, read_phys_reg(st, src))
        } else {
            X86State { rip: (st.rip + 4) as nat, ..st }
        }),
{
    reveal(spec_step_x86);
    lemma_modrm_reg_rm_bits(dst, src);
    let p = st.rip as int;
    let pat = insn_cmov_reg(cc, dst, src);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3]);
}

proof fn lemma_step_cmov_spill(code: Seq<u8>, st: X86State, cc: CmovCc, dst: PhysReg, slot: nat)
    requires
        !st.halted && !st.faulted,
        st.flags_valid,
        (slot as int) < MAX_NODES,
        st.rsp == -FRAME_BYTES,
        st.scratch.len() == MAX_NODES,
        matches_at(code, st.rip as int, insn_cmov_spill(cc, dst, slot)),
    ensures
        spec_step_x86(code, st) == (if spec_cmov_cond(cc, st) {
            write_phys_reg(X86State { rip: (st.rip + 9) as nat, ..st }, dst, st.scratch[slot as int])
        } else {
            X86State { rip: (st.rip + 9) as nat, ..st }
        }),
{
    reveal(spec_step_x86);
    lemma_modrm_sib_bits(dst);
    let p = st.rip as int;
    let d = (slot * 8) as u32;
    let pat = insn_cmov_spill(cc, dst, slot);
    assert(code[p] == pat[0] && code[p + 1] == pat[1] && code[p + 2] == pat[2] && code[p + 3] == pat[3] && code[p + 4] == pat[4]);
    lemma_read_u32_le_bytes(code, p + 5, d);
    assert(spec_sign_ext_i32(d) == (slot * 8) as int);
}

proof fn lemma_step_cmov_loc(code: Seq<u8>, st: X86State, cc: CmovCc, dst: PhysReg, src: AllocLoc)
    requires
        !st.halted && !st.faulted,
        st.flags_valid,
        matches_at(code, st.rip as int, insn_cmov_loc(cc, dst, src)),
        match src {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(slot) => (slot as int) < MAX_NODES && st.rsp == -FRAME_BYTES && st.scratch.len() == MAX_NODES,
        },
    ensures
        spec_step_x86(code, st) == (if spec_cmov_cond(cc, st) {
            write_phys_reg(X86State { rip: (st.rip + insn_cmov_loc(cc, dst, src).len()) as nat, ..st }, dst, read_alloc_loc(st, src))
        } else {
            X86State { rip: (st.rip + insn_cmov_loc(cc, dst, src).len()) as nat, ..st }
        }),
{
    match src {
        AllocLoc::Reg(sr) => lemma_step_cmov_reg(code, st, cc, dst, to_phys(sr)),
        AllocLoc::Spill(slot) => lemma_step_cmov_spill(code, st, cc, dst, slot as nat),
    }
}

proof fn lemma_step_prologue_core(code: Seq<u8>, s1: X86State, nrows: nat)
    requires
        nrows <= MAX_ROWS,
        !s1.halted && !s1.faulted,
        s1.rdx == nrows as u64,
        s1.scratch.len() == MAX_NODES,
        matches_at(code, s1.rip as int, insn_mov_r9_rdx()),
        matches_at(code, s1.rip as int + 3, insn_add_r9_r9()),
        matches_at(code, s1.rip as int + 6, insn_add_r9_r9()),
        matches_at(code, s1.rip as int + 9, insn_add_r9_r9()),
        matches_at(code, s1.rip as int + 12, insn_xor_r8_r8()),
    ensures ({
        let st_end = spec_exec_x86(code, s1, 5nat);
        &&& !st_end.halted && !st_end.faulted
        &&& st_end.rip == (s1.rip + 15) as nat
        &&& st_end.rsp == s1.rsp
        &&& st_end.r8 == 0u64
        &&& st_end.r9 == (nrows * 8) as u64
        &&& st_end.table == s1.table
        &&& st_end.scratch == s1.scratch
    }),
{
    lemma_exec_step(code, s1, 5nat);
    lemma_step_mov_r9_rdx(code, s1);
    let s2 = spec_step_x86(code, s1);

    lemma_exec_step(code, s2, 4nat);
    lemma_step_add_r9_r9(code, s2);
    let s3 = spec_step_x86(code, s2);

    lemma_exec_step(code, s3, 3nat);
    lemma_step_add_r9_r9(code, s3);
    let s4 = spec_step_x86(code, s3);

    lemma_exec_step(code, s4, 2nat);
    lemma_step_add_r9_r9(code, s4);
    let s5 = spec_step_x86(code, s4);

    lemma_exec_step(code, s5, 1nat);
    lemma_step_xor_r8_r8(code, s5);
}

proof fn lemma_step_prologue_plan(b: BlockIr, plan: RegPlan, st0: X86State, nrows: nat)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        nrows <= MAX_ROWS,
        !st0.halted && !st0.faulted,
        st0.rip == 0,
        st0.rsp == 0,
        st0.rdx == nrows as u64,
        st0.scratch.len() == MAX_NODES,
    ensures ({
        let hf = spec_has_frame(plan);
        let code = spec_emit_block_with_plan(b, plan);
        let st1 = spec_exec_x86(code, st0, spec_prologue_insns(hf));
        &&& !st1.halted && !st1.faulted
        &&& st1.rip == spec_loop_hdr_pos(hf) as nat
        &&& st1.rsp == (if hf { -FRAME_BYTES } else { 0int })
        &&& st1.r8 == 0u64
        &&& st1.r9 == (nrows * 8) as u64
        &&& st1.table == st0.table
        &&& st1.scratch == st0.scratch
    }),
{
    lemma_emit_block_plan_layout(b, plan);
    let hf = spec_has_frame(plan);
    let code = spec_emit_block_with_plan(b, plan);
    let base: int = if hf { 7 } else { 0 };
    let core = seq![
        0x49u8, 0x89u8, 0xD1u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x01u8, 0xC9u8,
        0x4Du8, 0x31u8, 0xC0u8,
    ];
    if hf {
        lemma_matches_at_concat(code, 0, insn_sub_rsp_256(), core);
    }
    assert(matches_at(code, base, core));
    assert(matches_at(code, base, insn_mov_r9_rdx())) by {
        assert(core[0] == 0x49u8 && core[1] == 0x89u8 && core[2] == 0xD1u8);
    };
    assert(matches_at(code, base + 3, insn_add_r9_r9())) by {
        assert(core[3] == 0x4Du8 && core[4] == 0x01u8 && core[5] == 0xC9u8);
    };
    assert(matches_at(code, base + 6, insn_add_r9_r9())) by {
        assert(core[6] == 0x4Du8 && core[7] == 0x01u8 && core[8] == 0xC9u8);
    };
    assert(matches_at(code, base + 9, insn_add_r9_r9())) by {
        assert(core[9] == 0x4Du8 && core[10] == 0x01u8 && core[11] == 0xC9u8);
    };
    assert(matches_at(code, base + 12, insn_xor_r8_r8())) by {
        assert(core[12] == 0x4Du8 && core[13] == 0x31u8 && core[14] == 0xC0u8);
    };

    let s1 = if hf {
        lemma_exec_step(code, st0, 6nat);
        lemma_step_sub_rsp_256(code, st0);
        spec_step_x86(code, st0)
    } else {
        st0
    };
    lemma_step_prologue_core(code, s1, nrows);
}

/// Live-value simulation invariant before node `i` (`0 <= i <= n`).
pub open spec fn spec_live_inv(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
) -> bool {
    forall|j: int| 0 <= j < i && spec_live_after(b, j, i - 1)
        ==> read_alloc_loc(st, plan.loc@[j]) == eval_node(b.nodes_spec(), j, orig_s, row)
}

proof fn lemma_step_bin_node_reg_a(
    code: Seq<u8>,
    st: X86State,
    op: BinAluOp,
    dr: RegId,
    b_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, AllocLoc::Reg(dr)) == va,
        read_alloc_loc(st, b_loc) == vb,
        matches_at(code, st.rip as int, insn_alu_loc(op, to_phys(dr), b_loc)),
    ensures ({
        let dst = AllocLoc::Reg(dr);
        let seq_bytes = insn_alu_loc(op, to_phys(dr), b_loc);
        let st_next = spec_exec_x86(code, st, 1nat);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + seq_bytes.len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_bin_op(op, va, vb)
        &&& forall|other: AllocLoc| other != dst && (match other { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES })
            ==> read_alloc_loc(st_next, other) == read_alloc_loc(st, other)
    }),
{
    lemma_exec_step(code, st, 1nat);
    lemma_step_alu_loc(code, st, op, to_phys(dr), b_loc);
}

proof fn lemma_step_bin_node_reg_b_comm(
    code: Seq<u8>,
    st: X86State,
    op: BinAluOp,
    dr: RegId,
    a_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        bin_op_comm(op),
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        read_alloc_loc(st, AllocLoc::Reg(dr)) == vb,
        matches_at(code, st.rip as int, insn_alu_loc(op, to_phys(dr), a_loc)),
    ensures ({
        let dst = AllocLoc::Reg(dr);
        let seq_bytes = insn_alu_loc(op, to_phys(dr), a_loc);
        let st_next = spec_exec_x86(code, st, 1nat);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + seq_bytes.len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_bin_op(op, va, vb)
        &&& forall|other: AllocLoc| other != dst && (match other { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES })
            ==> read_alloc_loc(st_next, other) == read_alloc_loc(st, other)
    }),
{
    lemma_exec_step(code, st, 1nat);
    lemma_step_alu_loc(code, st, op, to_phys(dr), a_loc);
    lemma_bin_op_comm(op, va, vb);
}

proof fn lemma_step_bin_node_reg_b_anti(
    code: Seq<u8>,
    st: X86State,
    op: BinAluOp,
    dr: RegId,
    a_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        read_alloc_loc(st, AllocLoc::Reg(dr)) == vb,
        matches_at(
            code,
            st.rip as int,
            insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, to_phys(dr)) + insn_mov_reg(to_phys(dr), PhysReg::R10),
        ),
    ensures ({
        let dst = AllocLoc::Reg(dr);
        let d = to_phys(dr);
        let seq_bytes = insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10);
        let st_next = spec_exec_x86(code, st, 3nat);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + seq_bytes.len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_bin_op(op, va, vb)
        &&& forall|other: AllocLoc| other != dst && (match other { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES })
            ==> read_alloc_loc(st_next, other) == read_alloc_loc(st, other)
    }),
{
    let pos = st.rip as int;
    let d = to_phys(dr);
    let s1 = insn_load_loc(PhysReg::R10, a_loc);
    let s2 = insn_alu_reg(op, PhysReg::R10, d);
    let s3 = insn_mov_reg(d, PhysReg::R10);
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_exec_step(code, st, 3nat);
    lemma_step_load_loc(code, st, PhysReg::R10, a_loc);
    let st1 = spec_step_x86(code, st);
    lemma_exec_step(code, st1, 2nat);
    lemma_step_alu_reg(code, st1, op, PhysReg::R10, d);
    let st2 = spec_step_x86(code, st1);
    lemma_exec_step(code, st2, 1nat);
    lemma_step_mov_reg(code, st2, d, PhysReg::R10);
}

proof fn lemma_step_bin_node_reg_fresh(
    code: Seq<u8>,
    st: X86State,
    op: BinAluOp,
    dr: RegId,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        a_loc != AllocLoc::Reg(dr),
        b_loc != AllocLoc::Reg(dr),
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        read_alloc_loc(st, b_loc) == vb,
        matches_at(code, st.rip as int, insn_load_loc(to_phys(dr), a_loc) + insn_alu_loc(op, to_phys(dr), b_loc)),
    ensures ({
        let dst = AllocLoc::Reg(dr);
        let d = to_phys(dr);
        let seq_bytes = insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc);
        let st_next = spec_exec_x86(code, st, 2nat);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + seq_bytes.len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_bin_op(op, va, vb)
        &&& forall|other: AllocLoc| other != dst && (match other { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES })
            ==> read_alloc_loc(st_next, other) == read_alloc_loc(st, other)
    }),
{
    let pos = st.rip as int;
    let d = to_phys(dr);
    let s1 = insn_load_loc(d, a_loc);
    let s2 = insn_alu_loc(op, d, b_loc);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_exec_step(code, st, 2nat);
    lemma_step_load_loc(code, st, d, a_loc);
    let st1 = spec_step_x86(code, st);
    assert(read_alloc_loc(st1, b_loc) == vb);
    lemma_exec_step(code, st1, 1nat);
    lemma_step_alu_loc(code, st1, op, d, b_loc);
}

proof fn lemma_step_bin_node_spill(
    code: Seq<u8>,
    st: X86State,
    op: BinAluOp,
    ds: u8,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        (ds as int) < (num_spills as int),
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        read_alloc_loc(st, b_loc) == vb,
        matches_at(
            code,
            st.rip as int,
            insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat),
        ),
    ensures ({
        let dst = AllocLoc::Spill(ds);
        let seq_bytes = insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat);
        let st_next = spec_exec_x86(code, st, 3nat);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + seq_bytes.len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_bin_op(op, va, vb)
        &&& forall|other: AllocLoc| other != dst && (match other { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES })
            ==> read_alloc_loc(st_next, other) == read_alloc_loc(st, other)
    }),
{
    let pos = st.rip as int;
    let s1 = insn_load_loc(PhysReg::R10, a_loc);
    let s2 = insn_alu_loc(op, PhysReg::R10, b_loc);
    let s3 = insn_store_spill(PhysReg::R10, ds as nat);
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_exec_step(code, st, 3nat);
    lemma_step_load_loc(code, st, PhysReg::R10, a_loc);
    let st1 = spec_step_x86(code, st);
    assert(read_alloc_loc(st1, b_loc) == vb);
    lemma_exec_step(code, st1, 2nat);
    lemma_step_alu_loc(code, st1, op, PhysReg::R10, b_loc);
    let st2 = spec_step_x86(code, st1);
    lemma_exec_step(code, st2, 1nat);
    lemma_step_store_spill(code, st2, PhysReg::R10, ds as nat);
}

proof fn lemma_step_bin_node_plan(
    code: Seq<u8>,
    st: X86State,
    op: BinAluOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        read_alloc_loc(st, b_loc) == vb,
        ({
            let seq_bytes = match dst {
                AllocLoc::Reg(dr) => {
                    let d = to_phys(dr);
                    if a_loc == dst {
                        insn_alu_loc(op, d, b_loc)
                    } else if b_loc == dst && bin_op_comm(op) {
                        insn_alu_loc(op, d, a_loc)
                    } else if b_loc == dst {
                        insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)
                    } else {
                        insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)
                    }
                }
                AllocLoc::Spill(ds) => {
                    insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)
                }
            };
            matches_at(code, st.rip as int, seq_bytes)
        }),
    ensures ({
        let seq_bytes = match dst {
            AllocLoc::Reg(dr) => {
                let d = to_phys(dr);
                if a_loc == dst {
                    insn_alu_loc(op, d, b_loc)
                } else if b_loc == dst && bin_op_comm(op) {
                    insn_alu_loc(op, d, a_loc)
                } else if b_loc == dst {
                    insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)
                } else {
                    insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)
                }
            }
            AllocLoc::Spill(ds) => {
                insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)
            }
        };
        let steps: nat = match dst {
            AllocLoc::Reg(_) => if a_loc == dst { 1nat } else if b_loc == dst && bin_op_comm(op) { 1nat } else if b_loc == dst { 3nat } else { 2nat },
            AllocLoc::Spill(_) => 3nat,
        };
        let st_next = spec_exec_x86(code, st, steps);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + seq_bytes.len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_bin_op(op, va, vb)
        &&& forall|other: AllocLoc| other != dst && (match other { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES })
            ==> read_alloc_loc(st_next, other) == read_alloc_loc(st, other)
    }),
{
    match dst {
        AllocLoc::Reg(dr) => {
            if a_loc == dst {
                lemma_step_bin_node_reg_a(code, st, op, dr, b_loc, va, vb, has_frame, num_spills);
            } else if b_loc == dst && bin_op_comm(op) {
                lemma_step_bin_node_reg_b_comm(code, st, op, dr, a_loc, va, vb, has_frame, num_spills);
            } else if b_loc == dst {
                lemma_step_bin_node_reg_b_anti(code, st, op, dr, a_loc, va, vb, has_frame, num_spills);
            } else {
                lemma_step_bin_node_reg_fresh(code, st, op, dr, a_loc, b_loc, va, vb, has_frame, num_spills);
            }
        }
        AllocLoc::Spill(ds) => {
            lemma_step_bin_node_spill(code, st, op, ds, a_loc, b_loc, va, vb, has_frame, num_spills);
        }
    }
}

/// Executing node `i` under a validated `RegPlan` computes `eval_node(..., i)` into
proof fn lemma_step_shift_node_plan(
    code: Seq<u8>,
    st: X86State,
    op: ShiftOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    imm: u8,
    va: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        imm < 64u8,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        matches_at(code, st.rip as int, spec_emit_shift_bytes(op, dst, a_loc, imm)),
    ensures ({
        let st_next = spec_exec_x86(code, st, spec_emit_shift_insns(dst, a_loc));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + spec_emit_shift_bytes(op, dst, a_loc, imm).len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_shift_op(op, va, imm)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    let pos = st.rip as int;
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if a_loc == dst {
                lemma_exec_step(code, st, 1nat);
                lemma_step_shift_reg(code, st, op, d, imm);
            } else {
                let s1 = insn_load_loc(d, a_loc);
                let s2 = insn_shift_reg(op, d, imm);
                lemma_matches_at_concat(code, pos, s1, s2);
                lemma_exec_step(code, st, 2nat);
                lemma_step_load_loc(code, st, d, a_loc);
                let st1 = spec_step_x86(code, st);
                lemma_exec_step(code, st1, 1nat);
                lemma_step_shift_reg(code, st1, op, d, imm);
            }
        }
        AllocLoc::Spill(ds) => {
            let s1 = insn_load_loc(PhysReg::R10, a_loc);
            let s2 = insn_shift_reg(op, PhysReg::R10, imm);
            let s3 = insn_store_spill(PhysReg::R10, ds as nat);
            lemma_matches_at_concat(code, pos, s1 + s2, s3);
            lemma_matches_at_concat(code, pos, s1, s2);
            lemma_exec_step(code, st, 3nat);
            lemma_step_load_loc(code, st, PhysReg::R10, a_loc);
            let st1 = spec_step_x86(code, st);
            lemma_exec_step(code, st1, 2nat);
            lemma_step_shift_reg(code, st1, op, PhysReg::R10, imm);
            let st2 = spec_step_x86(code, st1);
            lemma_exec_step(code, st2, 1nat);
            lemma_step_store_spill(code, st2, PhysReg::R10, ds as nat);
        }
    }
}

proof fn lemma_step_cmp_node_plan(
    code: Seq<u8>,
    st: X86State,
    op: CmpOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
    va: u64,
    vb: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, a_loc) == va,
        read_alloc_loc(st, b_loc) == vb,
        matches_at(code, st.rip as int, spec_emit_cmp_bytes(op, dst, a_loc, b_loc)),
    ensures ({
        let st_next = spec_exec_x86(code, st, spec_emit_cmp_insns(dst, a_loc));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + spec_emit_cmp_bytes(op, dst, a_loc, b_loc).len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_cmp_op(op, va, vb)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    let pos = st.rip as int;
    let pre = spec_emit_cmp_prefix_bytes(a_loc, b_loc);
    let suf = spec_emit_cmp_suffix_bytes(op, dst);
    let pre_n = spec_emit_cmp_prefix_insns(a_loc);
    let suf_n = spec_emit_cmp_suffix_insns(dst);
    lemma_matches_at_concat(code, pos, pre, suf);
    lemma_exec_add(code, st, pre_n, suf_n);

    // Phase 1: Execute prefix (`cmp va, vb`), setting exact `(cf, zf, sf, of)` and preserving all AllocLocs.
    match a_loc {
        AllocLoc::Reg(ar) => {
            lemma_exec_step(code, st, 1nat);
            lemma_step_cmp_loc(code, st, to_phys(ar), b_loc);
        }
        AllocLoc::Spill(aslot) => {
            let s1 = insn_load_spill(PhysReg::R10, aslot as nat);
            let s2 = insn_cmp_loc(PhysReg::R10, b_loc);
            lemma_matches_at_concat(code, pos, s1, s2);
            lemma_exec_step(code, st, 2nat);
            lemma_step_load_spill(code, st, PhysReg::R10, aslot as nat);
            let st1 = spec_step_x86(code, st);
            lemma_exec_step(code, st1, 1nat);
            lemma_step_cmp_loc(code, st1, PhysReg::R10, b_loc);
        }
    }

    let st_mid = spec_exec_x86(code, st, pre_n);
    assert(st_mid.cf == (va < vb));
    assert(st_mid.zf == (va == vb));
    assert(st_mid.sf == spec_sub_sf(va, vb));
    assert(st_mid.of == spec_sub_of(va, vb));
    lemma_sub_sf_of_iff_slt(va, vb);
    let bit = spec_setcc_cond(op, st_mid);
    lemma_write_low_byte_zero(bit);
    assert((if bit { 1u64 } else { 0u64 }) == eval_cmp_op(op, va, vb));

    // Phase 2: Execute suffix (`movabs target, 0; setcc target; [store_spill]`).
    let mid_pos = pos + pre.len();
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            let s1 = insn_movabs_reg(d, 0u64);
            let s2 = insn_setcc_reg(op, d);
            lemma_matches_at_concat(code, mid_pos, s1, s2);
            lemma_exec_step(code, st_mid, 2nat);
            lemma_step_movabs_reg(code, st_mid, d, 0u64);
            let st1 = spec_step_x86(code, st_mid);
            lemma_exec_step(code, st1, 1nat);
            lemma_step_setcc_reg(code, st1, op, d);
        }
        AllocLoc::Spill(ds) => {
            let s1 = insn_movabs_reg(PhysReg::R10, 0u64);
            let s2 = insn_setcc_reg(op, PhysReg::R10);
            let s3 = insn_store_spill(PhysReg::R10, ds as nat);
            lemma_matches_at_concat(code, mid_pos, s1 + s2, s3);
            lemma_matches_at_concat(code, mid_pos, s1, s2);
            lemma_exec_step(code, st_mid, 3nat);
            lemma_step_movabs_reg(code, st_mid, PhysReg::R10, 0u64);
            let st1 = spec_step_x86(code, st_mid);
            lemma_exec_step(code, st1, 2nat);
            lemma_step_setcc_reg(code, st1, op, PhysReg::R10);
            let st2 = spec_step_x86(code, st1);
            lemma_exec_step(code, st2, 1nat);
            lemma_step_store_spill(code, st2, PhysReg::R10, ds as nat);
        }
    }
}

proof fn lemma_step_select_prefix(
    code: Seq<u8>,
    st: X86State,
    c_loc: AllocLoc,
    vc: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match c_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, c_loc) == vc,
        matches_at(code, st.rip as int, spec_emit_select_prefix_bytes(c_loc)),
    ensures ({
        let st_mid = spec_exec_x86(code, st, spec_emit_select_prefix_insns(c_loc));
        &&& !st_mid.halted && !st_mid.faulted
        &&& st_mid.rip == (st.rip + spec_emit_select_prefix_bytes(c_loc).len()) as nat
        &&& st_mid.rsp == st.rsp
        &&& st_mid.r8 == st.r8
        &&& st_mid.r9 == st.r9
        &&& st_mid.table == st.table
        &&& st_mid.scratch.len() == MAX_NODES
        &&& st_mid.flags_valid
        &&& st_mid.zf == (vc == 0u64)
        &&& forall|loc: AllocLoc| match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_mid, loc) == read_alloc_loc(st, loc)
    }),
{
    let pos = st.rip as int;
    match c_loc {
        AllocLoc::Reg(cr) => {
            lemma_exec_step(code, st, 1nat);
            lemma_step_cmp_zero_reg(code, st, to_phys(cr));
        }
        AllocLoc::Spill(cslot) => {
            let s1 = insn_load_spill(PhysReg::R10, cslot as nat);
            let s2 = insn_cmp_zero_reg(PhysReg::R10);
            lemma_matches_at_concat(code, pos, s1, s2);
            lemma_exec_step(code, st, 2nat);
            lemma_step_load_spill(code, st, PhysReg::R10, cslot as nat);
            let st1 = spec_step_x86(code, st);
            lemma_exec_step(code, st1, 1nat);
            lemma_step_cmp_zero_reg(code, st1, PhysReg::R10);
        }
    }
}

proof fn lemma_step_select_suffix(
    code: Seq<u8>,
    st_mid: X86State,
    dst: AllocLoc,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
    vc: u64,
    vt: u64,
    vf: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st_mid.halted && !st_mid.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st_mid.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st_mid.scratch.len() == MAX_NODES,
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match t_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match f_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        st_mid.flags_valid,
        st_mid.zf == (vc == 0u64),
        read_alloc_loc(st_mid, t_loc) == vt,
        read_alloc_loc(st_mid, f_loc) == vf,
        matches_at(code, st_mid.rip as int, spec_emit_select_suffix_bytes(dst, t_loc, f_loc)),
    ensures ({
        let st_next = spec_exec_x86(code, st_mid, spec_emit_select_suffix_insns(dst, t_loc, f_loc));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st_mid.rip + spec_emit_select_suffix_bytes(dst, t_loc, f_loc).len()) as nat
        &&& st_next.rsp == st_mid.rsp
        &&& st_next.r8 == st_mid.r8
        &&& st_next.r9 == st_mid.r9
        &&& st_next.table == st_mid.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == u64_select(vc, vt, vf)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st_mid, loc)
    }),
{
    let mid_pos = st_mid.rip as int;
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if t_loc == dst {
                lemma_exec_step(code, st_mid, 1nat);
                lemma_step_cmov_loc(code, st_mid, CmovCc::E, d, f_loc);
            } else if f_loc == dst {
                lemma_exec_step(code, st_mid, 1nat);
                lemma_step_cmov_loc(code, st_mid, CmovCc::Ne, d, t_loc);
            } else {
                let s1 = insn_load_loc(d, f_loc);
                let s2 = insn_cmov_loc(CmovCc::Ne, d, t_loc);
                lemma_matches_at_concat(code, mid_pos, s1, s2);
                lemma_exec_step(code, st_mid, 2nat);
                lemma_step_load_loc(code, st_mid, d, f_loc);
                let st1 = spec_step_x86(code, st_mid);
                assert(st1.zf == st_mid.zf);
                assert(read_alloc_loc(st1, t_loc) == vt);
                lemma_exec_step(code, st1, 1nat);
                lemma_step_cmov_loc(code, st1, CmovCc::Ne, d, t_loc);
            }
        }
        AllocLoc::Spill(ds) => {
            let s1 = insn_load_loc(PhysReg::R10, f_loc);
            let s2 = insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc);
            let s3 = insn_store_spill(PhysReg::R10, ds as nat);
            lemma_matches_at_concat(code, mid_pos, s1 + s2, s3);
            lemma_matches_at_concat(code, mid_pos, s1, s2);
            lemma_exec_step(code, st_mid, 3nat);
            lemma_step_load_loc(code, st_mid, PhysReg::R10, f_loc);
            let st1 = spec_step_x86(code, st_mid);
            assert(st1.zf == st_mid.zf);
            assert(read_alloc_loc(st1, t_loc) == vt);
            lemma_exec_step(code, st1, 2nat);
            lemma_step_cmov_loc(code, st1, CmovCc::Ne, PhysReg::R10, t_loc);
            let st2 = spec_step_x86(code, st1);
            lemma_exec_step(code, st2, 1nat);
            lemma_step_store_spill(code, st2, PhysReg::R10, ds as nat);
        }
    }
}

proof fn lemma_step_select_node_plan(
    code: Seq<u8>,
    st: X86State,
    dst: AllocLoc,
    c_loc: AllocLoc,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
    vc: u64,
    vt: u64,
    vf: u64,
    has_frame: bool,
    num_spills: u8,
)
    requires
        !st.halted && !st.faulted,
        (num_spills as int) <= MAX_NODES,
        has_frame == (num_spills > 0u8),
        st.rsp == (if has_frame { -FRAME_BYTES } else { 0int }),
        st.scratch.len() == MAX_NODES,
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match c_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match t_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        match f_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < (num_spills as int) },
        read_alloc_loc(st, c_loc) == vc,
        read_alloc_loc(st, t_loc) == vt,
        read_alloc_loc(st, f_loc) == vf,
        matches_at(code, st.rip as int, spec_emit_select_bytes(dst, c_loc, t_loc, f_loc)),
    ensures ({
        let st_next = spec_exec_x86(code, st, spec_emit_select_insns(dst, c_loc, t_loc, f_loc));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == (st.rip + spec_emit_select_bytes(dst, c_loc, t_loc, f_loc).len()) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == u64_select(vc, vt, vf)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    let pos = st.rip as int;
    let pre = spec_emit_select_prefix_bytes(c_loc);
    let suf = spec_emit_select_suffix_bytes(dst, t_loc, f_loc);
    let pre_n = spec_emit_select_prefix_insns(c_loc);
    let suf_n = spec_emit_select_suffix_insns(dst, t_loc, f_loc);
    lemma_matches_at_concat(code, pos, pre, suf);
    lemma_exec_add(code, st, pre_n, suf_n);
    lemma_step_select_prefix(code, st, c_loc, vc, has_frame, num_spills);
    let st_mid = spec_exec_x86(code, st, pre_n);
    lemma_step_select_suffix(code, st_mid, dst, t_loc, f_loc, vc, vt, vf, has_frame, num_spills);
}

proof fn lemma_step_one_node_const_effect(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= i < b.node_count_spec(),
        b.nodes_spec()[i] is Const,
        !st.halted && !st.faulted,
        st.rip == spec_node_offset_plan(b.nodes_spec(), plan, i) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
        spec_live_inv(b, plan, st, orig_s, row, i),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let node = b.nodes_spec()[i];
        let dst = plan.loc@[i];
        let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_node_offset_plan(b.nodes_spec(), plan, i + 1) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_node(b.nodes_spec(), i, orig_s, row)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    lemma_emit_block_plan_node_slice(b, plan, i);
    let code = spec_emit_block_with_plan(b, plan);
    let node = b.nodes_spec()[i];
    let dst = plan.loc@[i];
    let pos = spec_node_offset_plan(b.nodes_spec(), plan, i);
    let val = eval_node(b.nodes_spec(), i, orig_s, row);
    assert(block_ir::node_wf_at(node, i, b.read_mask_spec()));
    match node {
        ExprNode::Const(v) => {
            assert(val == v);
            match dst {
                AllocLoc::Reg(dr) => {
                    lemma_exec_step(code, st, 1nat);
                    lemma_step_movabs_reg(code, st, to_phys(dr), v);
                }
                AllocLoc::Spill(ds) => {
                    let s1 = insn_movabs_reg(PhysReg::R10, v);
                    let s2 = insn_store_spill(PhysReg::R10, ds as nat);
                    lemma_matches_at_concat(code, pos, s1, s2);
                    lemma_exec_step(code, st, 2nat);
                    lemma_step_movabs_reg(code, st, PhysReg::R10, v);
                    let st1 = spec_step_x86(code, st);
                    lemma_exec_step(code, st1, 1nat);
                    lemma_step_store_spill(code, st1, PhysReg::R10, ds as nat);
                }
            }
        }
        _ => {}
    }
}

proof fn lemma_step_one_node_readcol_effect(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= i < b.node_count_spec(),
        b.nodes_spec()[i] is ReadCol,
        !st.halted && !st.faulted,
        st.rip == spec_node_offset_plan(b.nodes_spec(), plan, i) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
        spec_live_inv(b, plan, st, orig_s, row, i),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let node = b.nodes_spec()[i];
        let dst = plan.loc@[i];
        let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_node_offset_plan(b.nodes_spec(), plan, i + 1) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_node(b.nodes_spec(), i, orig_s, row)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    lemma_emit_block_plan_node_slice(b, plan, i);
    let code = spec_emit_block_with_plan(b, plan);
    let node = b.nodes_spec()[i];
    let dst = plan.loc@[i];
    let pos = spec_node_offset_plan(b.nodes_spec(), plan, i);
    assert(block_ir::node_wf_at(node, i, b.read_mask_spec()));
    match node {
        ExprNode::ReadCol(c) => {
            assert(col_in_mask(b.read_mask_spec(), c as int));
            assert(st.table[c as int][row] == orig_s[c as int][row]);
            match dst {
                AllocLoc::Reg(dr) => {
                    lemma_exec_step(code, st, 1nat);
                    lemma_step_load_col_reg(code, st, to_phys(dr), c as nat, row);
                }
                AllocLoc::Spill(ds) => {
                    let s1 = insn_load_col_reg(PhysReg::R10, c as nat);
                    let s2 = insn_store_spill(PhysReg::R10, ds as nat);
                    lemma_matches_at_concat(code, pos, s1, s2);
                    lemma_exec_step(code, st, 2nat);
                    lemma_step_load_col_reg(code, st, PhysReg::R10, c as nat, row);
                    let st1 = spec_step_x86(code, st);
                    lemma_exec_step(code, st1, 1nat);
                    lemma_step_store_spill(code, st1, PhysReg::R10, ds as nat);
                }
            }
        }
        _ => {}
    }
}

/// `plan.loc[i]` and preserves all other live SSA values `j < i`.
proof fn lemma_step_one_node_leaf_effect(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= i < b.node_count_spec(),
        b.nodes_spec()[i] is Const || b.nodes_spec()[i] is ReadCol,
        !st.halted && !st.faulted,
        st.rip == spec_node_offset_plan(b.nodes_spec(), plan, i) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
        spec_live_inv(b, plan, st, orig_s, row, i),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let node = b.nodes_spec()[i];
        let dst = plan.loc@[i];
        let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_node_offset_plan(b.nodes_spec(), plan, i + 1) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_node(b.nodes_spec(), i, orig_s, row)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    match b.nodes_spec()[i] {
        ExprNode::Const(_) => lemma_step_one_node_const_effect(b, plan, st, orig_s, row, i),
        ExprNode::ReadCol(_) => lemma_step_one_node_readcol_effect(b, plan, st, orig_s, row, i),
        _ => {}
    }
}

proof fn lemma_step_one_node_bin_effect(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= i < b.node_count_spec(),
        node_bin_parts(b.nodes_spec()[i]).is_some(),
        !st.halted && !st.faulted,
        st.rip == spec_node_offset_plan(b.nodes_spec(), plan, i) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
        spec_live_inv(b, plan, st, orig_s, row, i),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let node = b.nodes_spec()[i];
        let dst = plan.loc@[i];
        let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_node_offset_plan(b.nodes_spec(), plan, i + 1) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_node(b.nodes_spec(), i, orig_s, row)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    lemma_emit_block_plan_node_slice(b, plan, i);
    let code = spec_emit_block_with_plan(b, plan);
    let node = b.nodes_spec()[i];
    let dst = plan.loc@[i];
    let val = eval_node(b.nodes_spec(), i, orig_s, row);
    assert(block_ir::node_wf_at(node, i, b.read_mask_spec()));
    let (op, a, b_idx) = match node_bin_parts(node) {
        Some(t) => t,
        None => (BinAluOp::Add, 0nat, 0nat),
    };
    assert(0 <= (a as int) < i && 0 <= (b_idx as int) < i);
    assert(node_uses(b.nodes_spec()[i], a as int));
    assert(node_uses(b.nodes_spec()[i], b_idx as int));
    assert(spec_live_after(b, a as int, i - 1));
    assert(spec_live_after(b, b_idx as int, i - 1));
    let a_loc = plan.loc@[a as int];
    let b_loc = plan.loc@[b_idx as int];
    let va = eval_node(b.nodes_spec(), a as int, orig_s, row);
    let vb = eval_node(b.nodes_spec(), b_idx as int, orig_s, row);
    assert(read_alloc_loc(st, a_loc) == va);
    assert(read_alloc_loc(st, b_loc) == vb);
    assert(val == eval_bin_op(op, va, vb));
    lemma_step_bin_node_plan(code, st, op, dst, a_loc, b_loc, va, vb, spec_has_frame(plan), plan.num_spills);
}

proof fn lemma_step_one_node_b2_effect(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= i < b.node_count_spec(),
        match b.nodes_spec()[i] {
            ExprNode::Shl(_, _) | ExprNode::Shr(_, _) | ExprNode::Sar(_, _)
            | ExprNode::Eq(_, _) | ExprNode::Lt(_, _) | ExprNode::Slt(_, _)
            | ExprNode::Select(_, _, _) => true,
            _ => false,
        },
        !st.halted && !st.faulted,
        st.rip == spec_node_offset_plan(b.nodes_spec(), plan, i) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
        spec_live_inv(b, plan, st, orig_s, row, i),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let node = b.nodes_spec()[i];
        let dst = plan.loc@[i];
        let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_node_offset_plan(b.nodes_spec(), plan, i + 1) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& read_alloc_loc(st_next, dst) == eval_node(b.nodes_spec(), i, orig_s, row)
        &&& forall|loc: AllocLoc| loc != dst && match loc {
                AllocLoc::Reg(_) => true,
                AllocLoc::Spill(s) => (s as int) < MAX_NODES,
            } ==> read_alloc_loc(st_next, loc) == read_alloc_loc(st, loc)
    }),
{
    lemma_emit_block_plan_node_slice(b, plan, i);
    let code = spec_emit_block_with_plan(b, plan);
    let node = b.nodes_spec()[i];
    let dst = plan.loc@[i];
    let val = eval_node(b.nodes_spec(), i, orig_s, row);
    assert(block_ir::node_wf_at(node, i, b.read_mask_spec()));
    match node {
        ExprNode::Shl(a, imm) | ExprNode::Shr(a, imm) | ExprNode::Sar(a, imm) => {
            let op = match node {
                ExprNode::Shl(_, _) => ShiftOp::Shl,
                ExprNode::Shr(_, _) => ShiftOp::Shr,
                _ => ShiftOp::Sar,
            };
            assert(0 <= (a as int) < i && imm < 64u8);
            assert(node_uses(b.nodes_spec()[i], a as int));
            assert(spec_live_after(b, a as int, i - 1));
            let a_loc = plan.loc@[a as int];
            let va = eval_node(b.nodes_spec(), a as int, orig_s, row);
            assert(read_alloc_loc(st, a_loc) == va);
            assert(val == eval_shift_op(op, va, imm));
            lemma_step_shift_node_plan(code, st, op, dst, a_loc, imm, va, spec_has_frame(plan), plan.num_spills);
        }
        ExprNode::Eq(a, b_idx) | ExprNode::Lt(a, b_idx) | ExprNode::Slt(a, b_idx) => {
            let op = match node {
                ExprNode::Eq(_, _) => CmpOp::Eq,
                ExprNode::Lt(_, _) => CmpOp::Lt,
                _ => CmpOp::Slt,
            };
            assert(0 <= (a as int) < i && 0 <= (b_idx as int) < i);
            assert(node_uses(b.nodes_spec()[i], a as int));
            assert(node_uses(b.nodes_spec()[i], b_idx as int));
            assert(spec_live_after(b, a as int, i - 1));
            assert(spec_live_after(b, b_idx as int, i - 1));
            let a_loc = plan.loc@[a as int];
            let b_loc = plan.loc@[b_idx as int];
            let va = eval_node(b.nodes_spec(), a as int, orig_s, row);
            let vb = eval_node(b.nodes_spec(), b_idx as int, orig_s, row);
            assert(read_alloc_loc(st, a_loc) == va);
            assert(read_alloc_loc(st, b_loc) == vb);
            assert(val == eval_cmp_op(op, va, vb));
            lemma_step_cmp_node_plan(code, st, op, dst, a_loc, b_loc, va, vb, spec_has_frame(plan), plan.num_spills);
        }
        ExprNode::Select(c, t, f) => {
            assert(0 <= (c as int) < i && 0 <= (t as int) < i && 0 <= (f as int) < i);
            assert(node_uses(b.nodes_spec()[i], c as int));
            assert(node_uses(b.nodes_spec()[i], t as int));
            assert(node_uses(b.nodes_spec()[i], f as int));
            assert(spec_live_after(b, c as int, i - 1));
            assert(spec_live_after(b, t as int, i - 1));
            assert(spec_live_after(b, f as int, i - 1));
            let c_loc = plan.loc@[c as int];
            let t_loc = plan.loc@[t as int];
            let f_loc = plan.loc@[f as int];
            let vc = eval_node(b.nodes_spec(), c as int, orig_s, row);
            let vt = eval_node(b.nodes_spec(), t as int, orig_s, row);
            let vf = eval_node(b.nodes_spec(), f as int, orig_s, row);
            assert(read_alloc_loc(st, c_loc) == vc);
            assert(read_alloc_loc(st, t_loc) == vt);
            assert(read_alloc_loc(st, f_loc) == vf);
            assert(val == u64_select(vc, vt, vf));
            lemma_step_select_node_plan(code, st, dst, c_loc, t_loc, f_loc, vc, vt, vf, spec_has_frame(plan), plan.num_spills);
        }
        _ => {}
    }
}

proof fn lemma_step_one_node_plan(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    i: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= i < b.node_count_spec(),
        !st.halted && !st.faulted,
        st.rip == spec_node_offset_plan(b.nodes_spec(), plan, i) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
        spec_live_inv(b, plan, st, orig_s, row, i),
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let node = b.nodes_spec()[i];
        let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_node_offset_plan(b.nodes_spec(), plan, i + 1) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == st.r8
        &&& st_next.r9 == st.r9
        &&& st_next.table == st.table
        &&& st_next.scratch.len() == MAX_NODES
        &&& spec_live_inv(b, plan, st_next, orig_s, row, i + 1)
    }),
{
    let code = spec_emit_block_with_plan(b, plan);
    let node = b.nodes_spec()[i];
    let dst = plan.loc@[i];
    let val = eval_node(b.nodes_spec(), i, orig_s, row);
    match node {
        ExprNode::Shl(_, _) | ExprNode::Shr(_, _) | ExprNode::Sar(_, _)
        | ExprNode::Eq(_, _) | ExprNode::Lt(_, _) | ExprNode::Slt(_, _)
        | ExprNode::Select(_, _, _) => {
            lemma_step_one_node_b2_effect(b, plan, st, orig_s, row, i);
        }
        ExprNode::Const(_) | ExprNode::ReadCol(_) => {
            lemma_step_one_node_leaf_effect(b, plan, st, orig_s, row, i);
        }
        _ => {
            lemma_step_one_node_bin_effect(b, plan, st, orig_s, row, i);
        }
    }
    let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
    assert forall|j: int| 0 <= j < i + 1 && spec_live_after(b, j, i)
        implies read_alloc_loc(st_next, plan.loc@[j]) == eval_node(b.nodes_spec(), j, orig_s, row)
    by {
        if j == i {
            assert(read_alloc_loc(st_next, dst) == val);
        } else {
            let kw = choose|k: int| i < k < b.node_count_spec() && node_uses(b.nodes_spec()[k], j);
            assert(0 <= j < i < kw < b.node_count_spec() && node_uses(b.nodes_spec()[kw], j));
            assert(plan.loc@[j] != dst);
            assert(spec_live_after(b, j, i - 1));
            assert(read_alloc_loc(st, plan.loc@[j]) == eval_node(b.nodes_spec(), j, orig_s, row));
            assert(read_alloc_loc(st_next, plan.loc@[j]) == read_alloc_loc(st, plan.loc@[j]));
        }
    };
}

proof fn lemma_step_nodes_plan_prefix(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    row: int,
    k: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, MAX_ROWS as int),
        0 <= row < MAX_ROWS,
        0 <= k <= b.node_count_spec(),
        !st.halted && !st.faulted,
        st.rip == spec_body_start(spec_has_frame(plan)) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.table.len() == MAX_COLS,
        forall|c: int| 0 <= c < MAX_COLS ==> st.table[c].len() == MAX_ROWS,
        forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
            ==> st.table[c][row] == orig_s[c][row],
        st.scratch.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let st_k = spec_exec_x86(code, st, spec_nodes_insns_plan(b.nodes_spec(), plan, k));
        &&& !st_k.halted && !st_k.faulted
        &&& st_k.rip == spec_node_offset_plan(b.nodes_spec(), plan, k) as nat
        &&& st_k.rsp == st.rsp
        &&& st_k.r8 == st.r8
        &&& st_k.r9 == st.r9
        &&& st_k.table == st.table
        &&& st_k.scratch.len() == MAX_NODES
        &&& spec_live_inv(b, plan, st_k, orig_s, row, k)
    }),
    decreases k,
{
    if k > 0 {
        lemma_step_nodes_plan_prefix(b, plan, st, orig_s, row, k - 1);
        let code = spec_emit_block_with_plan(b, plan);
        let s1 = spec_nodes_insns_plan(b.nodes_spec(), plan, k - 1);
        let s2 = spec_node_insns_plan(b.nodes_spec()[k - 1], plan, k - 1);
        let st_prev = spec_exec_x86(code, st, s1);
        lemma_step_one_node_plan(b, plan, st_prev, orig_s, row, k - 1);
        lemma_exec_add(code, st, s1, s2);
    }
}

pub open spec fn partial_eval_table(b: BlockIr, orig_s: Seq<Seq<u64>>, done_rows: int) -> Seq<Seq<u64>> {
    eval_block(b, orig_s, done_rows)
}

proof fn lemma_step_one_row_iter_plan(
    b: BlockIr,
    plan: RegPlan,
    st: X86State,
    orig_s: Seq<Seq<u64>>,
    nrows: nat,
    row: int,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, nrows as int),
        0 <= row < nrows as int,
        !st.halted && !st.faulted,
        st.rip == spec_loop_hdr_pos(spec_has_frame(plan)) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (row * 8) as u64,
        st.r9 == (nrows * 8) as u64,
        st.table =~= partial_eval_table(b, orig_s, row),
        st.scratch.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let row_steps = 4nat
            + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
            + spec_store_out_insns(spec_root_loc(b, plan));
        let st_next = spec_exec_x86(code, st, row_steps);
        &&& !st_next.halted && !st_next.faulted
        &&& st_next.rip == spec_loop_hdr_pos(spec_has_frame(plan)) as nat
        &&& st_next.rsp == st.rsp
        &&& st_next.r8 == ((row + 1) * 8) as u64
        &&& st_next.r9 == st.r9
        &&& st_next.table =~= partial_eval_table(b, orig_s, row + 1)
        &&& st_next.scratch.len() == MAX_NODES
    }),
{
    lemma_emit_block_plan_layout(b, plan);
    let hf = spec_has_frame(plan);
    let code = spec_emit_block_with_plan(b, plan);
    let lhp = spec_loop_hdr_pos(hf);
    let stp = spec_store_out_pos_plan(b, plan);
    let lp = spec_latch_pos_plan(b, plan);
    let root_loc = spec_root_loc(b, plan);
    let n = b.node_count_spec();
    let body_steps = spec_nodes_insns_plan(b.nodes_spec(), plan, n);
    let store_steps = spec_store_out_insns(root_loc);

    // 1. cmp r8, r9 (r8 < r9 ==> cf = true)
    lemma_step_cmp_r8_r9(code, st);
    let st1 = spec_step_x86(code, st);
    assert(st1.cf);

    // 2. jae epilogue (not taken since cf = true)
    lemma_step_jae_not_taken(code, st1, spec_jae_rel_plan(b, plan));
    let st2 = spec_step_x86(code, st1);

    // Establish table alignment with `orig_s` on every readable column (write_col is not in read_mask!).
    assert(forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c)
        ==> st2.table[c][row] == orig_s[c][row]) by {
        assert(!col_in_mask(b.read_mask_spec(), b.write_col_spec() as int));
    };

    // 3. Body nodes 0..n
    lemma_step_nodes_plan_prefix(b, plan, st2, orig_s, row, n);
    let st3 = spec_exec_x86(code, st2, body_steps);

    // Output root `n - 1` is live after `n - 1`!
    assert(spec_live_after(b, n - 1, n - 1));
    let root_val = eval_node(b.nodes_spec(), n - 1, orig_s, row);
    assert(read_alloc_loc(st3, root_loc) == root_val);
    assert(root_val == eval_block_cell(b, orig_s, row + 1, b.write_col_spec() as int, row));

    // 4. Store out
    let st4 = spec_exec_x86(code, st3, store_steps);
    match root_loc {
        AllocLoc::Reg(r) => {
            lemma_exec_step(code, st3, 1nat);
            lemma_step_store_col_reg(code, st3, to_phys(r), b.write_col_spec() as nat, row);
        }
        AllocLoc::Spill(s) => {
            assert((s as int) < (plan.num_spills as int) && hf);
            let p1 = insn_load_spill(PhysReg::R10, s as nat);
            let p2 = insn_store_col_reg(PhysReg::R10, b.write_col_spec() as nat);
            lemma_matches_at_concat(code, stp, p1, p2);
            lemma_exec_step(code, st3, 2nat);
            lemma_step_load_spill(code, st3, PhysReg::R10, s as nat);
            let st3a = spec_step_x86(code, st3);
            lemma_exec_step(code, st3a, 1nat);
            lemma_step_store_col_reg(code, st3a, PhysReg::R10, b.write_col_spec() as nat, row);
        }
    }

    // 5. Latch: add r8, 8 + jmp loop_hdr_pos
    lemma_step_add_r8_8(code, st4);
    let st5 = spec_step_x86(code, st4);
    assert(st5.r8 == ((row + 1) * 8) as u64);
    lemma_step_jmp_rel32(code, st5, lhp);
    let st6 = spec_step_x86(code, st5);

    // Stitch step counts via `lemma_exec_add`.
    lemma_exec_step(code, st, 2nat);
    lemma_exec_step(code, st1, 1nat);
    assert(spec_exec_x86(code, st, 2nat) == st2);
    lemma_exec_add(code, st, 2nat, body_steps);
    lemma_exec_add(code, st, 2nat + body_steps, store_steps);
    lemma_exec_step(code, st4, 2nat);
    lemma_exec_step(code, st5, 1nat);
    assert(spec_exec_x86(code, st4, 2nat) == st6);
    lemma_exec_add(code, st, 2nat + body_steps + store_steps, 2nat);
    assert(2nat + body_steps + store_steps + 2nat == 4nat + body_steps + store_steps);

    // Table extensional equality with `partial_eval_table(b, orig_s, row + 1)`.
    let wc = b.write_col_spec() as int;
    let expect = partial_eval_table(b, orig_s, row + 1);
    assert forall|c: int| 0 <= c < MAX_COLS implies st6.table[c] =~= expect[c] by {
        if c == wc {
            assert forall|r: int| 0 <= r < MAX_ROWS implies st6.table[c][r] == expect[c][r] by {
                if r == row {
                    assert(st6.table[c][r] == root_val);
                } else {
                    assert(st6.table[c][r] == st.table[c][r]);
                }
            };
        } else {
            assert(st6.table[c] == st.table[c]);
        }
    };
}

proof fn lemma_step_loop_rows_plan(
    b: BlockIr,
    plan: RegPlan,
    st_hdr: X86State,
    orig_s: Seq<Seq<u64>>,
    nrows: nat,
    k: nat,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(orig_s, nrows as int),
        k <= nrows,
        !st_hdr.halted && !st_hdr.faulted,
        st_hdr.rip == spec_loop_hdr_pos(spec_has_frame(plan)) as nat,
        st_hdr.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st_hdr.r8 == 0u64,
        st_hdr.r9 == (nrows * 8) as u64,
        st_hdr.table =~= orig_s,
        st_hdr.scratch.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let row_steps = 4nat
            + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
            + spec_store_out_insns(spec_root_loc(b, plan));
        let st_k = spec_exec_x86(code, st_hdr, k * row_steps);
        &&& !st_k.halted && !st_k.faulted
        &&& st_k.rip == spec_loop_hdr_pos(spec_has_frame(plan)) as nat
        &&& st_k.rsp == st_hdr.rsp
        &&& st_k.r8 == (k * 8) as u64
        &&& st_k.r9 == (nrows * 8) as u64
        &&& st_k.table =~= partial_eval_table(b, orig_s, k as int)
        &&& st_k.scratch.len() == MAX_NODES
    }),
    decreases k,
{
    let code = spec_emit_block_with_plan(b, plan);
    let row_steps = 4nat
        + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
        + spec_store_out_insns(spec_root_loc(b, plan));
    if k == 0 {
        assert(partial_eval_table(b, orig_s, 0) =~= orig_s) by {
            assert forall|c: int| 0 <= c < MAX_COLS implies partial_eval_table(b, orig_s, 0)[c] =~= orig_s[c] by {};
        };
    } else {
        let km1 = (k - 1) as nat;
        lemma_step_loop_rows_plan(b, plan, st_hdr, orig_s, nrows, km1);
        let st_prev = spec_exec_x86(code, st_hdr, km1 * row_steps);
        lemma_step_one_row_iter_plan(b, plan, st_prev, orig_s, nrows, km1 as int);
        lemma_exec_add(code, st_hdr, km1 * row_steps, row_steps);
        assert(km1 * row_steps + row_steps == k * row_steps) by (nonlinear_arith) requires km1 + 1 == k;
    }
}

proof fn lemma_step_exit_and_epilogue_plan(b: BlockIr, plan: RegPlan, st: X86State, nrows: nat)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        nrows <= MAX_ROWS,
        !st.halted && !st.faulted,
        st.rip == spec_loop_hdr_pos(spec_has_frame(plan)) as nat,
        st.rsp == (if spec_has_frame(plan) { -FRAME_BYTES } else { 0int }),
        st.r8 == (nrows * 8) as u64,
        st.r9 == (nrows * 8) as u64,
    ensures ({
        let hf = spec_has_frame(plan);
        let code = spec_emit_block_with_plan(b, plan);
        let fin = spec_exec_x86(code, st, 2nat + spec_epilogue_insns(hf));
        &&& fin.halted
        &&& !fin.faulted
        &&& fin.rip == (code.len() - 2) as nat
        &&& fin.rsp == 0
        &&& fin.table == st.table
    }),
{
    lemma_emit_block_plan_layout(b, plan);
    let hf = spec_has_frame(plan);
    let code = spec_emit_block_with_plan(b, plan);
    let ep = spec_epilogue_pos_plan(b, plan);

    lemma_exec_step(code, st, 2nat + spec_epilogue_insns(hf));
    lemma_step_cmp_r8_r9(code, st);
    let s1 = spec_step_x86(code, st);
    assert(!s1.cf);

    lemma_exec_step(code, s1, 1nat + spec_epilogue_insns(hf));
    lemma_step_jae_taken(code, s1, ep);
    let s2 = spec_step_x86(code, s1);

    if hf {
        lemma_matches_at_concat(code, ep, insn_add_rsp_256(), insn_ud2());
        lemma_exec_step(code, s2, 2nat);
        lemma_step_add_rsp_256(code, s2);
        let s3 = spec_step_x86(code, s2);
        lemma_exec_step(code, s3, 1nat);
        lemma_step_ud2(code, s3);
    } else {
        lemma_exec_step(code, s2, 1nat);
        lemma_step_ud2(code, s2);
    }
}

/// **Master Byte-Level Machine-Code Semantic Refinement Theorem (Parameterized Plan, Arbitrary Noise):**
pub proof fn lemma_spec_emit_plan_exec_refines_ir_arb(
    b: BlockIr,
    plan: RegPlan,
    s: Seq<Seq<u64>>,
    nrows: nat,
    rax0: u64,
    r8_0: u64,
    r9_0: u64,
    r10_0: u64,
    r11_0: u64,
    cf0: bool,
    zf0: bool,
    sf0: bool,
    of0: bool,
    flags_valid0: bool,
    scratch0: Seq<u64>,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(s, nrows as int),
        scratch0.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0);
        let fin = spec_exec_x86(code, st0, spec_block_steps_plan(b, plan, nrows));
        &&& fin.halted
        &&& !fin.faulted
        &&& fin.rip == code.len() - 2
        &&& fin.rsp == 0
        &&& fin.table =~= eval_block(b, s, nrows as int)
    }),
{
    let hf = spec_has_frame(plan);
    let code = spec_emit_block_with_plan(b, plan);
    let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0);
    let pro_steps = spec_prologue_insns(hf);
    let row_steps = 4nat
        + spec_nodes_insns_plan(b.nodes_spec(), plan, b.node_count_spec())
        + spec_store_out_insns(spec_root_loc(b, plan));
    let exit_steps = 2nat + spec_epilogue_insns(hf);

    lemma_step_prologue_plan(b, plan, st0, nrows);
    let st_hdr = spec_exec_x86(code, st0, pro_steps);

    lemma_step_loop_rows_plan(b, plan, st_hdr, s, nrows, nrows);
    let st_done = spec_exec_x86(code, st_hdr, nrows * row_steps);

    lemma_emit_block_plan_layout(b, plan);
    lemma_step_exit_and_epilogue_plan(b, plan, st_done, nrows);
    lemma_exec_add(code, st0, pro_steps, nrows * row_steps);
    lemma_exec_add(code, st0, pro_steps + nrows * row_steps, exit_steps);
    assert((pro_steps + nrows * row_steps) + exit_steps == spec_block_steps_plan(b, plan, nrows));
    assert(st_done.table =~= eval_block(b, s, nrows as int));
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
    r11_0: u64,
    cf0: bool,
    zf0: bool,
    sf0: bool,
    of0: bool,
    flags_valid0: bool,
    scratch0: Seq<u64>,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(s, nrows as int),
        scratch0.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block(b);
        let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0);
        let fin = spec_exec_x86(code, st0, spec_block_steps(b, nrows));
        &&& fin.halted
        &&& !fin.faulted
        &&& fin.rip == code.len() - 2
        &&& fin.rsp == 0
        &&& fin.table =~= eval_block(b, s, nrows as int)
    }),
{
    lemma_effective_plan_valid(b);
    lemma_spec_emit_plan_exec_refines_ir_arb(
        b,
        spec_effective_plan(b),
        s,
        nrows,
        rax0,
        r8_0,
        r9_0,
        r10_0,
        r11_0,
        cf0,
        zf0,
        sf0,
        of0,
        flags_valid0,
        scratch0,
    );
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
        0u64,
        false,
        false,
        false,
        false,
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
// Section 6: Executable Emitter, `EmittedBlock` & Verified Pipelines
// ============================================================================

#[derive(Copy, Clone)]
pub struct EmittedBlock {
    code: [u8; MAX_EMITTED_BYTES],
    len: usize,
    insn_count: usize,
    digest: u64,
    write_col: u8,
    has_frame: bool,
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

    pub closed spec fn has_frame_spec(&self) -> bool {
        self.has_frame
    }

    pub fn has_frame(&self) -> (hf: bool)
        ensures
            hf == self.has_frame_spec(),
    {
        self.has_frame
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
    let idx = *pos;
    buf[idx] = b;
    *pos = idx + 1;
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

fn emit_prologue_and_hdr_plan(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, has_frame: bool)
    requires
        *old(pos) == 0,
    ensures
        *final(pos) as int == spec_body_start(has_frame),
        matches_at(final(buf)@, 0, spec_prologue_plan(has_frame)),
        matches_at(final(buf)@, spec_loop_hdr_pos(has_frame), insn_cmp_r8_r9()),
        final(buf)@[spec_loop_hdr_pos(has_frame) + 3] == 0x0Fu8,
        final(buf)@[spec_loop_hdr_pos(has_frame) + 4] == 0x83u8,
{
    if has_frame {
        // sub rsp, 256
        push_byte(buf, pos, 0x48u8); push_byte(buf, pos, 0x81u8); push_byte(buf, pos, 0xECu8);
        push_u32_le(buf, pos, 256u32);
    }
    // mov r9, rdx
    push_byte(buf, pos, 0x49u8); push_byte(buf, pos, 0x89u8); push_byte(buf, pos, 0xD1u8);
    // add r9, r9 (x3)
    push_byte(buf, pos, 0x4Du8); push_byte(buf, pos, 0x01u8); push_byte(buf, pos, 0xC9u8);
    push_byte(buf, pos, 0x4Du8); push_byte(buf, pos, 0x01u8); push_byte(buf, pos, 0xC9u8);
    push_byte(buf, pos, 0x4Du8); push_byte(buf, pos, 0x01u8); push_byte(buf, pos, 0xC9u8);
    // xor r8, r8
    push_byte(buf, pos, 0x4Du8); push_byte(buf, pos, 0x31u8); push_byte(buf, pos, 0xC0u8);
    // cmp r8, r9
    push_byte(buf, pos, 0x4Du8); push_byte(buf, pos, 0x39u8); push_byte(buf, pos, 0xC8u8);
    // jae rel32 placeholder
    push_byte(buf, pos, 0x0Fu8); push_byte(buf, pos, 0x83u8);
    push_u32_le(buf, pos, 0u32);
    proof {
        if has_frame {
            assert(u32_b0(256u32) == 0u8 && u32_b1(256u32) == 1u8 && u32_b2(256u32) == 0u8 && u32_b3(256u32) == 0u8) by (bit_vector);
            let core = seq![
                0x49u8, 0x89u8, 0xD1u8,
                0x4Du8, 0x01u8, 0xC9u8,
                0x4Du8, 0x01u8, 0xC9u8,
                0x4Du8, 0x01u8, 0xC9u8,
                0x4Du8, 0x31u8, 0xC0u8,
            ];
            assert(matches_at(buf@, 0, insn_sub_rsp_256()));
            assert(matches_at(buf@, 7, core));
            lemma_matches_at_join(buf@, 0, insn_sub_rsp_256(), core);
        } else {
            assert(matches_at(buf@, 0, spec_prologue_plan(false)));
        }
    }
}

fn emit_movabs_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, r: PhysReg, v: u64)
    requires
        *old(pos) + 10 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 10,
        matches_at(final(buf)@, *old(pos) as int, insn_movabs_reg(r, v)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, rex_w_b_exec(r));
    push_byte(buf, pos, movabs_op_exec(r));
    push_u64_le(buf, pos, v);
}

fn emit_load_col_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, r: PhysReg, col: u8)
    requires
        (col as int) < MAX_COLS,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_load_col_reg(r, col as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (col as u32) * 512u32;
    push_byte(buf, pos, rex_w_r_x_exec(r));
    push_byte(buf, pos, 0x8Bu8);
    push_byte(buf, pos, modrm_sib_disp32_exec(r));
    push_byte(buf, pos, 0x01u8);
    push_u32_le(buf, pos, d);
}

fn emit_store_col_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, r: PhysReg, col: u8)
    requires
        (col as int) < MAX_COLS,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_store_col_reg(r, col as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (col as u32) * 512u32;
    push_byte(buf, pos, rex_w_r_x_exec(r));
    push_byte(buf, pos, 0x89u8);
    push_byte(buf, pos, modrm_sib_disp32_exec(r));
    push_byte(buf, pos, 0x01u8);
    push_u32_le(buf, pos, d);
}

fn emit_store_spill(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, r: PhysReg, slot: u8)
    requires
        (slot as int) < MAX_NODES,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_store_spill(r, slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (slot as u32) * 8u32;
    push_byte(buf, pos, rex_w_r_exec(r));
    push_byte(buf, pos, 0x89u8);
    push_byte(buf, pos, modrm_sib_disp32_exec(r));
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, d);
}

fn emit_load_spill(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, r: PhysReg, slot: u8)
    requires
        (slot as int) < MAX_NODES,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_load_spill(r, slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (slot as u32) * 8u32;
    push_byte(buf, pos, rex_w_r_exec(r));
    push_byte(buf, pos, 0x8Bu8);
    push_byte(buf, pos, modrm_sib_disp32_exec(r));
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, d);
}

fn emit_mov_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, dst: PhysReg, src: PhysReg)
    requires
        *old(pos) + 3 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 3,
        matches_at(final(buf)@, *old(pos) as int, insn_mov_reg(dst, src)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, rex_w_rb_exec(src, dst));
    push_byte(buf, pos, 0x89u8);
    push_byte(buf, pos, modrm_reg_rm_exec(src, dst));
}

fn emit_alu_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, op: BinAluOp, dst: PhysReg, src: PhysReg)
    requires
        *old(pos) + 4 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + insn_alu_reg(op, dst, src).len(),
        matches_at(final(buf)@, *old(pos) as int, insn_alu_reg(op, dst, src)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    match op {
        BinAluOp::Mul => {
            push_byte(buf, pos, rex_w_rb_exec(dst, src));
            push_byte(buf, pos, 0x0Fu8);
            push_byte(buf, pos, 0xAFu8);
            push_byte(buf, pos, modrm_reg_rm_exec(dst, src));
        }
        _ => {
            push_byte(buf, pos, rex_w_rb_exec(src, dst));
            push_byte(buf, pos, bin_op_r_to_rm_exec(op));
            push_byte(buf, pos, modrm_reg_rm_exec(src, dst));
        }
    }
}

fn emit_alu_spill(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, op: BinAluOp, dst: PhysReg, slot: u8)
    requires
        (slot as int) < MAX_NODES,
        *old(pos) + 9 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + insn_alu_spill(op, dst, slot as nat).len(),
        matches_at(final(buf)@, *old(pos) as int, insn_alu_spill(op, dst, slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (slot as u32) * 8u32;
    match op {
        BinAluOp::Mul => {
            push_byte(buf, pos, rex_w_r_exec(dst));
            push_byte(buf, pos, 0x0Fu8);
            push_byte(buf, pos, 0xAFu8);
            push_byte(buf, pos, modrm_sib_disp32_exec(dst));
            push_byte(buf, pos, 0x24u8);
            push_u32_le(buf, pos, d);
        }
        _ => {
            push_byte(buf, pos, rex_w_r_exec(dst));
            push_byte(buf, pos, bin_op_rm_to_r_exec(op));
            push_byte(buf, pos, modrm_sib_disp32_exec(dst));
            push_byte(buf, pos, 0x24u8);
            push_u32_le(buf, pos, d);
        }
    }
}

fn emit_load_loc(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, dst: PhysReg, src: AllocLoc)
    requires
        match src {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < MAX_NODES,
        },
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + insn_load_loc(dst, src).len(),
        matches_at(final(buf)@, *old(pos) as int, insn_load_loc(dst, src)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    match src {
        AllocLoc::Reg(sr) => emit_mov_reg(buf, pos, dst, to_phys_exec(sr)),
        AllocLoc::Spill(slot) => emit_load_spill(buf, pos, dst, slot),
    }
}

fn emit_alu_loc(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, op: BinAluOp, dst: PhysReg, src: AllocLoc)
    requires
        match src {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < MAX_NODES,
        },
        *old(pos) + 9 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + insn_alu_loc(op, dst, src).len(),
        matches_at(final(buf)@, *old(pos) as int, insn_alu_loc(op, dst, src)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    match src {
        AllocLoc::Reg(sr) => emit_alu_reg(buf, pos, op, dst, to_phys_exec(sr)),
        AllocLoc::Spill(slot) => emit_alu_spill(buf, pos, op, dst, slot),
    }
}

fn emit_shift_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, op: ShiftOp, dst: PhysReg, imm: u8)
    requires
        *old(pos) + 4 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 4,
        matches_at(final(buf)@, *old(pos) as int, insn_shift_reg(op, dst, imm)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, rex_w_b_exec(dst));
    push_byte(buf, pos, 0xC1u8);
    push_byte(buf, pos, shift_op_modrm_exec(op, dst));
    push_byte(buf, pos, imm);
}

fn emit_cmp_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, lhs: PhysReg, rhs: PhysReg)
    requires
        *old(pos) + 3 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 3,
        matches_at(final(buf)@, *old(pos) as int, insn_cmp_reg(lhs, rhs)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, rex_w_rb_exec(rhs, lhs));
    push_byte(buf, pos, 0x39u8);
    push_byte(buf, pos, modrm_reg_rm_exec(rhs, lhs));
}

fn emit_cmp_spill(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, lhs: PhysReg, slot: u8)
    requires
        (slot as int) < MAX_NODES,
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 8,
        matches_at(final(buf)@, *old(pos) as int, insn_cmp_spill(lhs, slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (slot as u32) * 8u32;
    push_byte(buf, pos, rex_w_r_exec(lhs));
    push_byte(buf, pos, 0x3Bu8);
    push_byte(buf, pos, modrm_sib_disp32_exec(lhs));
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, d);
}

fn emit_cmp_loc(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, lhs: PhysReg, rhs: AllocLoc)
    requires
        match rhs { AllocLoc::Reg(_) => true, AllocLoc::Spill(slot) => (slot as int) < MAX_NODES },
        *old(pos) + 8 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + insn_cmp_loc(lhs, rhs).len(),
        matches_at(final(buf)@, *old(pos) as int, insn_cmp_loc(lhs, rhs)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    match rhs {
        AllocLoc::Reg(sr) => emit_cmp_reg(buf, pos, lhs, to_phys_exec(sr)),
        AllocLoc::Spill(slot) => emit_cmp_spill(buf, pos, lhs, slot),
    }
}

fn emit_cmp_zero_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, reg: PhysReg)
    requires
        *old(pos) + 4 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 4,
        matches_at(final(buf)@, *old(pos) as int, insn_cmp_zero_reg(reg)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let low: u8 = match reg {
        PhysReg::Rax => 0u8,
        PhysReg::Rdx => 2u8,
        PhysReg::R10 => 2u8,
        PhysReg::R11 => 3u8,
    };
    push_byte(buf, pos, rex_w_b_exec(reg));
    push_byte(buf, pos, 0x83u8);
    push_byte(buf, pos, 0xF8u8 + low);
    push_byte(buf, pos, 0x00u8);
}

fn emit_setcc_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, op: CmpOp, dst: PhysReg)
    requires
        *old(pos) + 4 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 4,
        matches_at(final(buf)@, *old(pos) as int, insn_setcc_reg(op, dst)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let low: u8 = match dst {
        PhysReg::Rax => 0u8,
        PhysReg::Rdx => 2u8,
        PhysReg::R10 => 2u8,
        PhysReg::R11 => 3u8,
    };
    push_byte(buf, pos, rex_b_no_w_exec(dst));
    push_byte(buf, pos, 0x0Fu8);
    push_byte(buf, pos, cmp_op_setcc_exec(op));
    push_byte(buf, pos, 0xC0u8 + low);
}

fn emit_cmov_reg(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, cc: CmovCc, dst: PhysReg, src: PhysReg)
    requires
        *old(pos) + 4 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 4,
        matches_at(final(buf)@, *old(pos) as int, insn_cmov_reg(cc, dst, src)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    push_byte(buf, pos, rex_w_rb_exec(dst, src));
    push_byte(buf, pos, 0x0Fu8);
    push_byte(buf, pos, cmov_cc_op_exec(cc));
    push_byte(buf, pos, modrm_reg_rm_exec(dst, src));
}

fn emit_cmov_spill(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, cc: CmovCc, dst: PhysReg, slot: u8)
    requires
        (slot as int) < MAX_NODES,
        *old(pos) + 9 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) == *old(pos) + 9,
        matches_at(final(buf)@, *old(pos) as int, insn_cmov_spill(cc, dst, slot as nat)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let d: u32 = (slot as u32) * 8u32;
    push_byte(buf, pos, rex_w_r_exec(dst));
    push_byte(buf, pos, 0x0Fu8);
    push_byte(buf, pos, cmov_cc_op_exec(cc));
    push_byte(buf, pos, modrm_sib_disp32_exec(dst));
    push_byte(buf, pos, 0x24u8);
    push_u32_le(buf, pos, d);
}

fn emit_cmov_loc(buf: &mut [u8; MAX_EMITTED_BYTES], pos: &mut usize, cc: CmovCc, dst: PhysReg, src: AllocLoc)
    requires
        match src { AllocLoc::Reg(_) => true, AllocLoc::Spill(slot) => (slot as int) < MAX_NODES },
        *old(pos) + 9 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + insn_cmov_loc(cc, dst, src).len(),
        matches_at(final(buf)@, *old(pos) as int, insn_cmov_loc(cc, dst, src)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    match src {
        AllocLoc::Reg(sr) => emit_cmov_reg(buf, pos, cc, dst, to_phys_exec(sr)),
        AllocLoc::Spill(slot) => emit_cmov_spill(buf, pos, cc, dst, slot),
    }
}

fn emit_shift_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    op: ShiftOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    imm: u8,
) -> (insns: usize)
    requires
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 20 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_shift_bytes(op, dst, a_loc, imm).len(),
        insns as nat == spec_emit_shift_insns(dst, a_loc),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_shift_bytes(op, dst, a_loc, imm)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys_exec(dr);
            if alloc_loc_eq(a_loc, dst) {
                emit_shift_reg(buf, pos, op, d, imm);
                1usize
            } else {
                emit_load_loc(buf, pos, d, a_loc);
                emit_shift_reg(buf, pos, op, d, imm);
                proof {
                    lemma_matches_at_join(buf@, start as int, insn_load_loc(d, a_loc), insn_shift_reg(op, d, imm));
                }
                2usize
            }
        }
        AllocLoc::Spill(ds) => {
            emit_load_loc(buf, pos, PhysReg::R10, a_loc);
            emit_shift_reg(buf, pos, op, PhysReg::R10, imm);
            proof {
                lemma_matches_at_join(buf@, start as int, insn_load_loc(PhysReg::R10, a_loc), insn_shift_reg(op, PhysReg::R10, imm));
            }
            emit_store_spill(buf, pos, PhysReg::R10, ds);
            proof {
                lemma_matches_at_join(
                    buf@,
                    start as int,
                    insn_load_loc(PhysReg::R10, a_loc) + insn_shift_reg(op, PhysReg::R10, imm),
                    insn_store_spill(PhysReg::R10, ds as nat),
                );
            }
            3usize
        }
    }
}

#[verifier::rlimit(25)]
fn emit_cmp_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    op: CmpOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
) -> (insns: usize)
    requires
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 38 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_cmp_bytes(op, dst, a_loc, b_loc).len(),
        insns as nat == spec_emit_cmp_insns(dst, a_loc),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_cmp_bytes(op, dst, a_loc, b_loc)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    let pre_n: usize = match a_loc {
        AllocLoc::Reg(ar) => {
            emit_cmp_loc(buf, pos, to_phys_exec(ar), b_loc);
            1usize
        }
        AllocLoc::Spill(aslot) => {
            emit_load_spill(buf, pos, PhysReg::R10, aslot);
            emit_cmp_loc(buf, pos, PhysReg::R10, b_loc);
            proof {
                lemma_matches_at_join(buf@, start as int, insn_load_spill(PhysReg::R10, aslot as nat), insn_cmp_loc(PhysReg::R10, b_loc));
            }
            2usize
        }
    };
    let mid = *pos;
    let suf_n: usize = match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys_exec(dr);
            emit_movabs_reg(buf, pos, d, 0u64);
            emit_setcc_reg(buf, pos, op, d);
            proof {
                lemma_matches_at_join(buf@, mid as int, insn_movabs_reg(d, 0u64), insn_setcc_reg(op, d));
            }
            2usize
        }
        AllocLoc::Spill(ds) => {
            emit_movabs_reg(buf, pos, PhysReg::R10, 0u64);
            emit_setcc_reg(buf, pos, op, PhysReg::R10);
            proof {
                lemma_matches_at_join(buf@, mid as int, insn_movabs_reg(PhysReg::R10, 0u64), insn_setcc_reg(op, PhysReg::R10));
            }
            emit_store_spill(buf, pos, PhysReg::R10, ds);
            proof {
                lemma_matches_at_join(
                    buf@,
                    mid as int,
                    insn_movabs_reg(PhysReg::R10, 0u64) + insn_setcc_reg(op, PhysReg::R10),
                    insn_store_spill(PhysReg::R10, ds as nat),
                );
            }
            3usize
        }
    };
    proof {
        lemma_matches_at_join(
            buf@,
            start as int,
            spec_emit_cmp_prefix_bytes(a_loc, b_loc),
            spec_emit_cmp_suffix_bytes(op, dst),
        );
    }
    pre_n + suf_n
}

fn emit_select_prefix(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    c_loc: AllocLoc,
) -> (insns: usize)
    requires
        match c_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 12 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_select_prefix_bytes(c_loc).len(),
        insns as nat == spec_emit_select_prefix_insns(c_loc),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_select_prefix_bytes(c_loc)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    match c_loc {
        AllocLoc::Reg(cr) => {
            emit_cmp_zero_reg(buf, pos, to_phys_exec(cr));
            1usize
        }
        AllocLoc::Spill(cslot) => {
            emit_load_spill(buf, pos, PhysReg::R10, cslot);
            emit_cmp_zero_reg(buf, pos, PhysReg::R10);
            proof {
                lemma_matches_at_join(buf@, start as int, insn_load_spill(PhysReg::R10, cslot as nat), insn_cmp_zero_reg(PhysReg::R10));
            }
            2usize
        }
    }
}

fn emit_select_suffix(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    dst: AllocLoc,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
) -> (insns: usize)
    requires
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match t_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match f_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 25 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_select_suffix_bytes(dst, t_loc, f_loc).len(),
        insns as nat == spec_emit_select_suffix_insns(dst, t_loc, f_loc),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_select_suffix_bytes(dst, t_loc, f_loc)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let mid = *pos;
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys_exec(dr);
            if alloc_loc_eq(t_loc, dst) {
                emit_cmov_loc(buf, pos, CmovCc::E, d, f_loc);
                1usize
            } else if alloc_loc_eq(f_loc, dst) {
                emit_cmov_loc(buf, pos, CmovCc::Ne, d, t_loc);
                1usize
            } else {
                emit_load_loc(buf, pos, d, f_loc);
                emit_cmov_loc(buf, pos, CmovCc::Ne, d, t_loc);
                proof {
                    lemma_matches_at_join(buf@, mid as int, insn_load_loc(d, f_loc), insn_cmov_loc(CmovCc::Ne, d, t_loc));
                }
                2usize
            }
        }
        AllocLoc::Spill(ds) => {
            emit_load_loc(buf, pos, PhysReg::R10, f_loc);
            emit_cmov_loc(buf, pos, CmovCc::Ne, PhysReg::R10, t_loc);
            proof {
                lemma_matches_at_join(buf@, mid as int, insn_load_loc(PhysReg::R10, f_loc), insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc));
            }
            emit_store_spill(buf, pos, PhysReg::R10, ds);
            proof {
                lemma_matches_at_join(
                    buf@,
                    mid as int,
                    insn_load_loc(PhysReg::R10, f_loc) + insn_cmov_loc(CmovCc::Ne, PhysReg::R10, t_loc),
                    insn_store_spill(PhysReg::R10, ds as nat),
                );
            }
            3usize
        }
    }
}

fn emit_select_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    dst: AllocLoc,
    c_loc: AllocLoc,
    t_loc: AllocLoc,
    f_loc: AllocLoc,
) -> (insns: usize)
    requires
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match c_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match t_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match f_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 37 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_select_bytes(dst, c_loc, t_loc, f_loc).len(),
        insns as nat == spec_emit_select_insns(dst, c_loc, t_loc, f_loc),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_select_bytes(dst, c_loc, t_loc, f_loc)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    let pre_n = emit_select_prefix(buf, pos, c_loc);
    let suf_n = emit_select_suffix(buf, pos, dst, t_loc, f_loc);
    proof {
        lemma_matches_at_join(
            buf@,
            start as int,
            spec_emit_select_prefix_bytes(c_loc),
            spec_emit_select_suffix_bytes(dst, t_loc, f_loc),
        );
    }
    pre_n + suf_n
}

fn emit_bin_node_plan_reg_anti(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    op: BinAluOp,
    dr: RegId,
    a_loc: AllocLoc,
) -> (insns: usize)
    requires
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 25 <= MAX_EMITTED_BYTES,
    ensures ({
        let d = to_phys(dr);
        let seq_bytes = insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10);
        &&& *final(pos) as int == *old(pos) as int + seq_bytes.len()
        &&& insns as nat == 3nat
        &&& matches_at(final(buf)@, *old(pos) as int, seq_bytes)
        &&& forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k]
    }),
{
    let start = *pos;
    let d = to_phys_exec(dr);
    emit_load_loc(buf, pos, PhysReg::R10, a_loc);
    emit_alu_reg(buf, pos, op, PhysReg::R10, d);
    emit_mov_reg(buf, pos, d, PhysReg::R10);
    proof {
        let s1 = insn_load_loc(PhysReg::R10, a_loc);
        let s2 = insn_alu_reg(op, PhysReg::R10, d);
        let s3 = insn_mov_reg(d, PhysReg::R10);
        lemma_matches_at_join(buf@, start as int, s1, s2);
        lemma_matches_at_join(buf@, start as int, s1 + s2, s3);
    }
    3usize
}

fn emit_bin_node_plan_reg(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    op: BinAluOp,
    dr: RegId,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
) -> (insns: usize)
    requires
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 25 <= MAX_EMITTED_BYTES,
    ensures ({
        let dst = AllocLoc::Reg(dr);
        let d = to_phys(dr);
        let seq_bytes = if a_loc == dst {
            insn_alu_loc(op, d, b_loc)
        } else if b_loc == dst && bin_op_comm(op) {
            insn_alu_loc(op, d, a_loc)
        } else if b_loc == dst {
            insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)
        } else {
            insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)
        };
        let cnt: nat = if a_loc == dst { 1nat } else if b_loc == dst && bin_op_comm(op) { 1nat } else if b_loc == dst { 3nat } else { 2nat };
        &&& *final(pos) as int == *old(pos) as int + seq_bytes.len()
        &&& insns as nat == cnt
        &&& matches_at(final(buf)@, *old(pos) as int, seq_bytes)
        &&& forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k]
    }),
{
    let start = *pos;
    let dst = AllocLoc::Reg(dr);
    let d = to_phys_exec(dr);
    if alloc_loc_eq(a_loc, dst) {
        emit_alu_loc(buf, pos, op, d, b_loc);
        1usize
    } else if alloc_loc_eq(b_loc, dst) && bin_op_comm_exec(op) {
        emit_alu_loc(buf, pos, op, d, a_loc);
        1usize
    } else if alloc_loc_eq(b_loc, dst) {
        emit_bin_node_plan_reg_anti(buf, pos, op, dr, a_loc)
    } else {
        emit_load_loc(buf, pos, d, a_loc);
        emit_alu_loc(buf, pos, op, d, b_loc);
        proof {
            lemma_matches_at_join(
                buf@,
                start as int,
                insn_load_loc(d, a_loc),
                insn_alu_loc(op, d, b_loc),
            );
        }
        2usize
    }
}

fn emit_bin_node_plan_spill(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    op: BinAluOp,
    ds: u8,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
) -> (insns: usize)
    requires
        (ds as int) < MAX_NODES,
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 25 <= MAX_EMITTED_BYTES,
    ensures ({
        let seq_bytes = insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat);
        &&& *final(pos) as int == *old(pos) as int + seq_bytes.len()
        &&& insns as nat == 3nat
        &&& matches_at(final(buf)@, *old(pos) as int, seq_bytes)
        &&& forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k]
    }),
{
    let start = *pos;
    emit_load_loc(buf, pos, PhysReg::R10, a_loc);
    emit_alu_loc(buf, pos, op, PhysReg::R10, b_loc);
    emit_store_spill(buf, pos, PhysReg::R10, ds);
    proof {
        let s1 = insn_load_loc(PhysReg::R10, a_loc);
        let s2 = insn_alu_loc(op, PhysReg::R10, b_loc);
        let s3 = insn_store_spill(PhysReg::R10, ds as nat);
        lemma_matches_at_join(buf@, start as int, s1, s2);
        lemma_matches_at_join(buf@, start as int, s1 + s2, s3);
    }
    3usize
}

fn emit_bin_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    op: BinAluOp,
    dst: AllocLoc,
    a_loc: AllocLoc,
    b_loc: AllocLoc,
) -> (insns: usize)
    requires
        match dst { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match a_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        match b_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 25 <= MAX_EMITTED_BYTES,
    ensures ({
        let seq_bytes = match dst {
            AllocLoc::Reg(dr) => {
                let d = to_phys(dr);
                if a_loc == dst {
                    insn_alu_loc(op, d, b_loc)
                } else if b_loc == dst && bin_op_comm(op) {
                    insn_alu_loc(op, d, a_loc)
                } else if b_loc == dst {
                    insn_load_loc(PhysReg::R10, a_loc) + insn_alu_reg(op, PhysReg::R10, d) + insn_mov_reg(d, PhysReg::R10)
                } else {
                    insn_load_loc(d, a_loc) + insn_alu_loc(op, d, b_loc)
                }
            }
            AllocLoc::Spill(ds) => {
                insn_load_loc(PhysReg::R10, a_loc) + insn_alu_loc(op, PhysReg::R10, b_loc) + insn_store_spill(PhysReg::R10, ds as nat)
            }
        };
        let cnt: nat = match dst {
            AllocLoc::Reg(_) => if a_loc == dst { 1nat } else if b_loc == dst && bin_op_comm(op) { 1nat } else if b_loc == dst { 3nat } else { 2nat },
            AllocLoc::Spill(_) => 3nat,
        };
        &&& *final(pos) as int == *old(pos) as int + seq_bytes.len()
        &&& insns as nat == cnt
        &&& matches_at(final(buf)@, *old(pos) as int, seq_bytes)
        &&& forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k]
    }),
{
    match dst {
        AllocLoc::Reg(dr) => emit_bin_node_plan_reg(buf, pos, op, dr, a_loc, b_loc),
        AllocLoc::Spill(ds) => emit_bin_node_plan_spill(buf, pos, op, ds, a_loc, b_loc),
    }
}

fn emit_leaf_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    node: ExprNode,
    plan: &RegPlan,
    idx: usize,
    read_mask: u8,
) -> (insns: usize)
    requires
        idx < MAX_NODES,
        node is Const || node is ReadCol,
        block_ir::node_wf_at(node, idx as int, read_mask),
        (plan.num_spills as int) <= MAX_NODES,
        match plan.loc@[idx as int] {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
        },
        *old(pos) + 18 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_node_plan(node, *plan, idx as int).len(),
        insns as nat == spec_node_insns_plan(node, *plan, idx as int),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_node_plan(node, *plan, idx as int)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let start = *pos;
    let dst = plan.loc[idx];
    match node {
        ExprNode::Const(v) => match dst {
            AllocLoc::Reg(dr) => {
                emit_movabs_reg(buf, pos, to_phys_exec(dr), v);
                1usize
            }
            AllocLoc::Spill(ds) => {
                emit_movabs_reg(buf, pos, PhysReg::R10, v);
                emit_store_spill(buf, pos, PhysReg::R10, ds);
                proof {
                    lemma_matches_at_join(
                        buf@,
                        start as int,
                        insn_movabs_reg(PhysReg::R10, v),
                        insn_store_spill(PhysReg::R10, ds as nat),
                    );
                }
                2usize
            }
        },
        ExprNode::ReadCol(c) => match dst {
            AllocLoc::Reg(dr) => {
                emit_load_col_reg(buf, pos, to_phys_exec(dr), c);
                1usize
            }
            AllocLoc::Spill(ds) => {
                emit_load_col_reg(buf, pos, PhysReg::R10, c);
                emit_store_spill(buf, pos, PhysReg::R10, ds);
                proof {
                    lemma_matches_at_join(
                        buf@,
                        start as int,
                        insn_load_col_reg(PhysReg::R10, c as nat),
                        insn_store_spill(PhysReg::R10, ds as nat),
                    );
                }
                2usize
            }
        },
        _ => 0usize,
    }
}

fn emit_b2_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    node: ExprNode,
    plan: &RegPlan,
    idx: usize,
    read_mask: u8,
) -> (insns: usize)
    requires
        idx < MAX_NODES,
        match node {
            ExprNode::Shl(_, _) | ExprNode::Shr(_, _) | ExprNode::Sar(_, _)
            | ExprNode::Eq(_, _) | ExprNode::Lt(_, _) | ExprNode::Slt(_, _)
            | ExprNode::Select(_, _, _) => true,
            _ => false,
        },
        block_ir::node_wf_at(node, idx as int, read_mask),
        (plan.num_spills as int) <= MAX_NODES,
        forall|t: int| 0 <= t <= idx as int ==> match #[trigger] plan.loc@[t] {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
        },
        *old(pos) + 38 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_node_plan(node, *plan, idx as int).len(),
        insns as nat == spec_node_insns_plan(node, *plan, idx as int),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_node_plan(node, *plan, idx as int)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let dst = plan.loc[idx];
    match node {
        ExprNode::Shl(a, imm) => emit_shift_node_plan(buf, pos, ShiftOp::Shl, dst, plan.loc[a as usize], imm),
        ExprNode::Shr(a, imm) => emit_shift_node_plan(buf, pos, ShiftOp::Shr, dst, plan.loc[a as usize], imm),
        ExprNode::Sar(a, imm) => emit_shift_node_plan(buf, pos, ShiftOp::Sar, dst, plan.loc[a as usize], imm),
        ExprNode::Eq(a, b_idx) => emit_cmp_node_plan(buf, pos, CmpOp::Eq, dst, plan.loc[a as usize], plan.loc[b_idx as usize]),
        ExprNode::Lt(a, b_idx) => emit_cmp_node_plan(buf, pos, CmpOp::Lt, dst, plan.loc[a as usize], plan.loc[b_idx as usize]),
        ExprNode::Slt(a, b_idx) => emit_cmp_node_plan(buf, pos, CmpOp::Slt, dst, plan.loc[a as usize], plan.loc[b_idx as usize]),
        ExprNode::Select(c, t, f) => emit_select_node_plan(buf, pos, dst, plan.loc[c as usize], plan.loc[t as usize], plan.loc[f as usize]),
        _ => 0usize,
    }
}

fn emit_one_node_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    node: ExprNode,
    plan: &RegPlan,
    idx: usize,
    read_mask: u8,
) -> (insns: usize)
    requires
        idx < MAX_NODES,
        block_ir::node_wf_at(node, idx as int, read_mask),
        (plan.num_spills as int) <= MAX_NODES,
        forall|t: int| 0 <= t <= idx as int ==> match #[trigger] plan.loc@[t] {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < (plan.num_spills as int),
        },
        *old(pos) + 38 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_emit_node_plan(node, *plan, idx as int).len(),
        insns as nat == spec_node_insns_plan(node, *plan, idx as int),
        matches_at(final(buf)@, *old(pos) as int, spec_emit_node_plan(node, *plan, idx as int)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    match node {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => emit_leaf_node_plan(buf, pos, node, plan, idx, read_mask),
        ExprNode::Shl(_, _) | ExprNode::Shr(_, _) | ExprNode::Sar(_, _)
        | ExprNode::Eq(_, _) | ExprNode::Lt(_, _) | ExprNode::Slt(_, _)
        | ExprNode::Select(_, _, _) => emit_b2_node_plan(buf, pos, node, plan, idx, read_mask),
        _ => match node_bin_parts_exec(node) {
            Some((op, a, b_idx)) => {
                let dst = plan.loc[idx];
                let a_loc = plan.loc[a];
                let b_loc = plan.loc[b_idx];
                emit_bin_node_plan(buf, pos, op, dst, a_loc, b_loc)
            }
            None => 0usize,
        },
    }
}

fn emit_store_out_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    wcol: u8,
    root_loc: AllocLoc,
) -> (insns: usize)
    requires
        (wcol as int) < MAX_COLS,
        match root_loc { AllocLoc::Reg(_) => true, AllocLoc::Spill(s) => (s as int) < MAX_NODES },
        *old(pos) + 16 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_store_out_plan(wcol as nat, root_loc).len(),
        insns as nat == spec_store_out_insns(root_loc),
        matches_at(final(buf)@, *old(pos) as int, spec_store_out_plan(wcol as nat, root_loc)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let stp = *pos;
    match root_loc {
        AllocLoc::Reg(r) => {
            emit_store_col_reg(buf, pos, to_phys_exec(r), wcol);
            1usize
        }
        AllocLoc::Spill(s) => {
            emit_load_spill(buf, pos, PhysReg::R10, s);
            emit_store_col_reg(buf, pos, PhysReg::R10, wcol);
            proof {
                lemma_matches_at_join(
                    buf@,
                    stp as int,
                    insn_load_spill(PhysReg::R10, s as nat),
                    insn_store_col_reg(PhysReg::R10, wcol as nat),
                );
            }
            2usize
        }
    }
}

fn emit_epilogue_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    has_frame: bool,
) -> (insns: usize)
    requires
        *old(pos) + 9 <= MAX_EMITTED_BYTES,
    ensures
        *final(pos) as int == *old(pos) as int + spec_epilogue_plan(has_frame).len(),
        insns as nat == spec_epilogue_insns(has_frame),
        matches_at(final(buf)@, *old(pos) as int, spec_epilogue_plan(has_frame)),
        forall|k: int| 0 <= k < *old(pos) as int ==> final(buf)@[k] == old(buf)@[k],
{
    let ep = *pos;
    if has_frame {
        push_byte(buf, pos, 0x48u8); push_byte(buf, pos, 0x81u8); push_byte(buf, pos, 0xC4u8);
        push_u32_le(buf, pos, 256u32);
        push_byte(buf, pos, 0x0Fu8); push_byte(buf, pos, 0x0Bu8);
        proof {
            assert(u32_b0(256u32) == 0u8 && u32_b1(256u32) == 1u8 && u32_b2(256u32) == 0u8 && u32_b3(256u32) == 0u8) by (bit_vector);
            assert(matches_at(buf@, ep as int, insn_add_rsp_256()));
            assert(matches_at(buf@, ep as int + 7, insn_ud2()));
            lemma_matches_at_join(buf@, ep as int, insn_add_rsp_256(), insn_ud2());
        }
        2usize
    } else {
        push_byte(buf, pos, 0x0Fu8); push_byte(buf, pos, 0x0Bu8);
        1usize
    }
}

fn emit_tail_and_epilogue_plan(
    buf: &mut [u8; MAX_EMITTED_BYTES],
    pos: &mut usize,
    wcol: u8,
    root_loc: AllocLoc,
    has_frame: bool,
) -> (added_insns: usize)
    requires
        (wcol as int) < MAX_COLS,
        match root_loc {
            AllocLoc::Reg(_) => true,
            AllocLoc::Spill(s) => (s as int) < MAX_NODES && has_frame,
        },
        *old(pos) as int >= spec_body_start(has_frame),
        *old(pos) + 34 <= MAX_EMITTED_BYTES,
        old(buf)@[spec_loop_hdr_pos(has_frame) + 3] == 0x0Fu8,
        old(buf)@[spec_loop_hdr_pos(has_frame) + 4] == 0x83u8,
    ensures ({
        let stp = *old(pos) as int;
        let store_seq = spec_store_out_plan(wcol as nat, root_loc);
        let lp = stp + store_seq.len();
        let ep = lp + LATCH_LEN;
        let lhp = spec_loop_hdr_pos(has_frame);
        let bs = spec_body_start(has_frame);
        let jae_rel = (ep - bs) as u32;
        let jmp_rel = (0x1_0000_0000int + lhp - ep) as u32;
        &&& *final(pos) as int == ep + spec_epilogue_plan(has_frame).len()
        &&& added_insns as nat == spec_store_out_insns(root_loc) + 2nat + spec_epilogue_insns(has_frame)
        &&& matches_at(final(buf)@, lhp + 3, insn_jae_rel32(jae_rel))
        &&& matches_at(final(buf)@, stp, store_seq)
        &&& matches_at(final(buf)@, lp, insn_add_r8_8())
        &&& matches_at(final(buf)@, lp + 4, insn_jmp_rel32(jmp_rel))
        &&& matches_at(final(buf)@, ep, spec_epilogue_plan(has_frame))
        &&& forall|k: int| 0 <= k < stp && (k < lhp + 5 || k >= bs) ==> final(buf)@[k] == old(buf)@[k]
    }),
{
    let store_insns = emit_store_out_plan(buf, pos, wcol, root_loc);

    // add r8, 8
    push_byte(buf, pos, 0x49u8); push_byte(buf, pos, 0x83u8); push_byte(buf, pos, 0xC0u8); push_byte(buf, pos, 0x08u8);

    // jmp rel32 back to loop_hdr_pos
    let lhp: usize = if has_frame { 22usize } else { 15usize };
    let bs: usize = lhp + 9usize;
    let ep = *pos + 5;
    let delta: u32 = (ep - lhp) as u32;
    let jmp_rel: u32 = 0u32.wrapping_sub(delta);
    proof {
        assert(jmp_rel as int == (0x1_0000_0000int + (lhp as int) - (ep as int)));
    }
    push_byte(buf, pos, 0xE9u8);
    push_u32_le(buf, pos, jmp_rel);

    // Patch jae rel32 at lhp + 5
    let jae_rel: u32 = (ep - bs) as u32;
    write_u32_le_at(buf, lhp + 5, jae_rel);

    let epi_insns = emit_epilogue_plan(buf, pos, has_frame);
    store_insns + 2usize + epi_insns
}

proof fn lemma_buf_matches_spec_emit_block_plan(buf: Seq<u8>, b: BlockIr, plan: RegPlan)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        buf.len() == MAX_EMITTED_BYTES,
        matches_at(buf, 0, spec_prologue_plan(spec_has_frame(plan))),
        matches_at(buf, spec_loop_hdr_pos(spec_has_frame(plan)), insn_cmp_r8_r9()),
        matches_at(buf, spec_loop_hdr_pos(spec_has_frame(plan)) + 3, insn_jae_rel32(spec_jae_rel_plan(b, plan))),
        matches_at(buf, spec_body_start(spec_has_frame(plan)), spec_emit_nodes_plan(b.nodes_spec(), plan, b.node_count_spec())),
        matches_at(buf, spec_store_out_pos_plan(b, plan), spec_store_out_plan(b.write_col_spec() as nat, spec_root_loc(b, plan))),
        matches_at(buf, spec_latch_pos_plan(b, plan), insn_add_r8_8()),
        matches_at(buf, spec_latch_pos_plan(b, plan) + 4, insn_jmp_rel32(spec_jmp_rel_plan(b, plan))),
        matches_at(buf, spec_epilogue_pos_plan(b, plan), spec_epilogue_plan(spec_has_frame(plan))),
    ensures
        buf.subrange(0, spec_emit_block_with_plan(b, plan).len() as int) =~= spec_emit_block_with_plan(b, plan),
{
    reveal(spec_emit_block_with_plan);
    let hf = spec_has_frame(plan);
    let p0 = spec_prologue_plan(hf);
    let p1 = insn_cmp_r8_r9();
    let p2 = insn_jae_rel32(spec_jae_rel_plan(b, plan));
    let p3 = spec_emit_nodes_plan(b.nodes_spec(), plan, b.node_count_spec());
    let p4 = spec_store_out_plan(b.write_col_spec() as nat, spec_root_loc(b, plan));
    let p5 = insn_add_r8_8();
    let p6 = insn_jmp_rel32(spec_jmp_rel_plan(b, plan));
    let p7 = spec_epilogue_plan(hf);

    lemma_matches_at_join(buf, 0, p0, p1);
    lemma_matches_at_join(buf, 0, p0 + p1, p2);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2, p3);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3, p4);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4, p5);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4 + p5, p6);
    lemma_matches_at_join(buf, 0, p0 + p1 + p2 + p3 + p4 + p5 + p6, p7);

    let target = spec_emit_block_with_plan(b, plan);
    assert(matches_at(buf, 0, target));
    assert forall|k: int| 0 <= k < target.len() implies buf.subrange(0, target.len() as int)[k] == target[k] by {};
}

proof fn lemma_plan_congruence(b: BlockIr, p1: RegPlan, p2: RegPlan)
    requires
        p1.num_spills == p2.num_spills,
        p1.loc@ =~= p2.loc@,
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
    ensures
        spec_validate_reg_plan(b, p1) == spec_validate_reg_plan(b, p2),
        spec_emit_block_with_plan(b, p1) =~= spec_emit_block_with_plan(b, p2),
        spec_block_insn_count_plan(b, p1) == spec_block_insn_count_plan(b, p2),
        forall|nrows: nat| spec_block_steps_plan(b, p1, nrows) == spec_block_steps_plan(b, p2, nrows),
{
    reveal(spec_emit_block_with_plan);
    let nodes = b.nodes_spec();
    let n = b.node_count_spec();
    lemma_plan_congruence_nodes(nodes, p1, p2, n);
}

proof fn lemma_plan_congruence_nodes(nodes: Seq<ExprNode>, p1: RegPlan, p2: RegPlan, k: int)
    requires
        0 <= k <= nodes.len(),
        p1.num_spills == p2.num_spills,
        p1.loc@ =~= p2.loc@,
    ensures
        spec_emit_nodes_plan(nodes, p1, k) =~= spec_emit_nodes_plan(nodes, p2, k),
        spec_nodes_insns_plan(nodes, p1, k) == spec_nodes_insns_plan(nodes, p2, k),
    decreases k,
{
    if k > 0 {
        lemma_plan_congruence_nodes(nodes, p1, p2, k - 1);
        assert(spec_emit_node_plan(nodes[k - 1], p1, k - 1) =~= spec_emit_node_plan(nodes[k - 1], p2, k - 1));
        assert(spec_node_insns_plan(nodes[k - 1], p1, k - 1) == spec_node_insns_plan(nodes[k - 1], p2, k - 1));
    }
}

/// Gate 8 total parameterized compiler: validates `plan` via `validate_reg_plan`,
/// rejecting any invalid/colliding plan with `None`, and emitting verified x86-64
/// machine code with BOTH validator admission and arbitrary-noise semantic refinement
/// for every valid plan.
pub fn emit_block_x86_with_plan(b: &BlockIr, plan: &RegPlan) -> (res: Option<EmittedBlock>)
    ensures
        res.is_some() <==> spec_validate_reg_plan(*b, *plan),
        match res {
            Some(eb) => {
                &&& eb.bytes_spec() =~= spec_emit_block_with_plan(*b, *plan)
                &&& eb.insn_count_spec() == spec_block_insn_count_plan(*b, *plan) as int
                &&& eb.has_frame_spec() == spec_has_frame(*plan)
                &&& eb.write_col_spec() == b.write_col_spec()
                &&& validator::spec_stream_valid(eb.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int)
                &&& validator::spec_stream_branches_aligned(eb.bytes_spec(), 0)
                &&& !validator::spec_stream_uses_avx2(eb.bytes_spec(), 0)
                &&& eb.digest_spec() == validator::spec_block_digest(eb.bytes_spec())
                &&& forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, zf0: bool, sf0: bool, of0: bool, flags_valid0: bool, scratch0: Seq<u64>|
                    table_wf(s, nrows as int) && scratch0.len() == MAX_NODES ==> ({
                        let fin = spec_exec_x86(
                            eb.bytes_spec(),
                            #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0),
                            spec_block_steps_plan(*b, *plan, nrows),
                        );
                        &&& fin.halted
                        &&& !fin.faulted
                        &&& fin.rip == eb.bytes_spec().len() - 2
                        &&& fin.rsp == 0
                        &&& fin.table =~= eval_block(*b, s, nrows as int)
                    })
            }
            None => !spec_validate_reg_plan(*b, *plan),
        },
{
    if !validate_reg_plan(b, plan) {
        return None;
    }

    proof {
        b.lemma_block_wf();
        lemma_emit_block_plan_layout(*b, *plan);
        lemma_spec_emit_plan_validator_admitted(*b, *plan);
    }

    let has_frame = plan.num_spills > 0u8;
    let mut buf: [u8; MAX_EMITTED_BYTES] = [0u8; MAX_EMITTED_BYTES];
    let mut pos: usize = 0;

    emit_prologue_and_hdr_plan(&mut buf, &mut pos, has_frame);
    let bs_exec: usize = if has_frame { 31usize } else { 24usize };
    proof {
        assert(bs_exec as int == spec_body_start(has_frame));
        assert(matches_at(buf@, spec_body_start(has_frame), spec_emit_nodes_plan(b.nodes_spec(), *plan, 0)));
    }

    let n = b.node_count();
    let mut i: usize = 0;
    let mut insns: usize = if has_frame { 8usize } else { 7usize };
    let rmask = b.read_mask();
    while i < n
        invariant
            0 <= i <= n <= MAX_NODES,
            n as int == b.node_count_spec(),
            rmask == b.read_mask_spec(),
            has_frame == spec_has_frame(*plan),
            bs_exec as int == spec_body_start(has_frame),
            block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
            spec_validate_reg_plan(*b, *plan),
            pos as int == spec_node_offset_plan(b.nodes_spec(), *plan, i as int),
            pos as int <= spec_body_start(has_frame) + (i as int) * 38,
            insns as nat == spec_prologue_insns(has_frame) + 2nat + spec_nodes_insns_plan(b.nodes_spec(), *plan, i as int),
            insns <= 8 + i * 5,
            matches_at(buf@, 0, spec_prologue_plan(has_frame)),
            matches_at(buf@, spec_loop_hdr_pos(has_frame), insn_cmp_r8_r9()),
            buf@[spec_loop_hdr_pos(has_frame) + 3] == 0x0Fu8,
            buf@[spec_loop_hdr_pos(has_frame) + 4] == 0x83u8,
            matches_at(buf@, spec_body_start(has_frame), spec_emit_nodes_plan(b.nodes_spec(), *plan, i as int)),
        decreases n - i,
    {
        let node = match b.node_at(i) {
            Some(nd) => nd,
            None => ExprNode::Const(0u64),
        };
        proof {
            assert(node == b.nodes_spec()[i as int]);
            assert(block_ir::node_wf_at(node, i as int, b.read_mask_spec()));
            lemma_emit_node_plan_bounds(node, *plan, i as int);
        }
        let added = emit_one_node_plan(&mut buf, &mut pos, node, plan, i, rmask);
        proof {
            lemma_matches_at_join(
                buf@,
                spec_body_start(has_frame),
                spec_emit_nodes_plan(b.nodes_spec(), *plan, i as int),
                spec_emit_node_plan(node, *plan, i as int),
            );
        }
        insns = insns + added;
        i = i + 1;
    }

    let wcol = b.write_col();
    let root_loc = plan.loc[n - 1];
    let tail_added = emit_tail_and_epilogue_plan(&mut buf, &mut pos, wcol, root_loc, has_frame);
    insns = insns + tail_added;

    proof {
        lemma_buf_matches_spec_emit_block_plan(buf@, *b, *plan);
        assert(pos as int == spec_emit_block_with_plan(*b, *plan).len());
        assert(buf@.subrange(0, pos as int) =~= spec_emit_block_with_plan(*b, *plan));
        assert forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, zf0: bool, sf0: bool, of0: bool, flags_valid0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES implies ({
                let fin = spec_exec_x86(
                    buf@.subrange(0, pos as int),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0),
                    spec_block_steps_plan(*b, *plan, nrows),
                );
                &&& fin.halted
                &&& !fin.faulted
                &&& fin.rip == buf@.subrange(0, pos as int).len() - 2
                &&& fin.rsp == 0
                &&& fin.table =~= eval_block(*b, s, nrows as int)
            }) by {
            lemma_spec_emit_plan_exec_refines_ir_arb(*b, *plan, s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0);
        };
    }

    let full_slice: &[u8] = &buf;
    let code_slice = vstd::slice::slice_subrange(full_slice, 0, pos);
    let digest = validator::block_digest(code_slice);

    Some(EmittedBlock {
        code: buf,
        len: pos,
        insn_count: insns,
        digest,
        write_col: wcol,
        has_frame,
    })
}

/// Gate 8 total verified compiler (`BlockIr -> EmittedBlock`):
/// Plans registers via `plan_registers`, translation-validates via `validate_reg_plan`
/// (with guaranteed-valid fallback), and emits register-allocated x86-64 machine code
/// with BOTH validator admission AND arbitrary-noise byte-level semantic refinement.
pub fn emit_block_x86(b: &BlockIr) -> (eb: EmittedBlock)
    ensures
        eb.bytes_spec() =~= spec_emit_block(*b),
        eb.insn_count_spec() == spec_block_insn_count(*b) as int,
        eb.has_frame_spec() == spec_has_frame(spec_effective_plan(*b)),
        eb.write_col_spec() == b.write_col_spec(),
        validator::spec_stream_valid(eb.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int),
        validator::spec_stream_branches_aligned(eb.bytes_spec(), 0),
        !validator::spec_stream_uses_avx2(eb.bytes_spec(), 0),
        eb.digest_spec() == validator::spec_block_digest(eb.bytes_spec()),
        forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, zf0: bool, sf0: bool, of0: bool, flags_valid0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES ==> ({
                let fin = spec_exec_x86(
                    eb.bytes_spec(),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0),
                    spec_block_steps(*b, nrows),
                );
                &&& fin.halted
                &&& !fin.faulted
                &&& fin.rip == eb.bytes_spec().len() - 2
                &&& fin.rsp == 0
                &&& fin.table =~= eval_block(*b, s, nrows as int)
            }),
{
    proof { b.lemma_block_wf(); }
    let planned = plan_registers(b);
    proof {
        lemma_plan_congruence(*b, planned, spec_plan_registers(*b));
    }
    let eff = if validate_reg_plan(b, &planned) {
        planned
    } else {
        fallback_plan(b)
    };
    proof {
        lemma_plan_congruence(*b, eff, spec_effective_plan(*b));
        lemma_effective_plan_valid(*b);
    }
    match emit_block_x86_with_plan(b, &eff) {
        Some(eb) => eb,
        None => {
            // Unreachable: `spec_validate_reg_plan(*b, eff)` is proven above.
            proof { assert(false); }
            let fb = fallback_plan(b);
            EmittedBlock {
                code: [0u8; MAX_EMITTED_BYTES],
                len: 1,
                insn_count: 1,
                digest: fb.num_spills as u64,
                write_col: 0,
                has_frame: fb.num_spills > 0u8,
            }
        }
    }
}

/// Gate 8 total COST-3 emitter-monotone optimizer (`BlockIr -> (BlockIr, EmittedBlock)`):
/// Runs `block_ir::optimize_block`, compares true x86 `(fixed_steps, row_steps)` under each
/// block's effective `RegPlan`, and keeps the optimized block only when neither component
/// increases — proving universally `spec_block_steps(out.0, nrows) <= spec_block_steps(*b, nrows)`
/// and `spec_block_insn_count(out.0) <= spec_block_insn_count(*b)`.
pub fn optimize_block_x86(b: &BlockIr) -> (out: (BlockIr, EmittedBlock))
    ensures
        out.0.domain_id_spec() == b.domain_id_spec(),
        out.0.cap_mask_spec() == b.cap_mask_spec(),
        out.0.write_col_spec() == b.write_col_spec(),
        mask_subset(out.0.read_mask_spec(), b.read_mask_spec()),
        forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) ==> eval_block(out.0, s, nrows) =~= eval_block(*b, s, nrows),
        spec_block_fixed_steps(out.0) <= spec_block_fixed_steps(*b),
        spec_block_row_steps(out.0) <= spec_block_row_steps(*b),
        spec_block_insn_count(out.0) <= spec_block_insn_count(*b),
        forall|nrows: nat| spec_block_steps(out.0, nrows) <= spec_block_steps(*b, nrows),
        out.1.bytes_spec() =~= spec_emit_block(out.0),
        out.1.insn_count_spec() == spec_block_insn_count(out.0) as int,
        out.1.has_frame_spec() == spec_has_frame(spec_effective_plan(out.0)),
        out.1.write_col_spec() == out.0.write_col_spec(),
        validator::spec_stream_valid(out.1.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int),
        validator::spec_stream_branches_aligned(out.1.bytes_spec(), 0),
        !validator::spec_stream_uses_avx2(out.1.bytes_spec(), 0),
        out.1.digest_spec() == validator::spec_block_digest(out.1.bytes_spec()),
        forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, zf0: bool, sf0: bool, of0: bool, flags_valid0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES ==> ({
                let fin = spec_exec_x86(
                    out.1.bytes_spec(),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0),
                    spec_block_steps(out.0, nrows),
                );
                &&& fin.halted
                &&& !fin.faulted
                &&& fin.rip == out.1.bytes_spec().len() - 2
                &&& fin.rsp == 0
                &&& fin.table =~= eval_block(*b, s, nrows as int)
            }),
{
    let eb_orig = emit_block_x86(b);
    let opt = optimize_block(b);
    let eb_opt = emit_block_x86(&opt);

    proof {
        eb_orig.lemma_emitted_wf();
        eb_opt.lemma_emitted_wf();
        lemma_block_steps_split(*b, 0nat);
        lemma_block_steps_split(opt, 0nat);
    }

    let f0: usize = if eb_orig.has_frame() { 10usize } else { 8usize };
    let r0: usize = eb_orig.insn_count() + 2usize - f0;
    let f1: usize = if eb_opt.has_frame() { 10usize } else { 8usize };
    let r1: usize = eb_opt.insn_count() + 2usize - f1;

    if f1 <= f0 && r1 <= r0 {
        proof {
            assert forall|nrows: nat| spec_block_steps(opt, nrows) <= spec_block_steps(*b, nrows) by {
                lemma_x86_cost_le(opt, *b, nrows);
            };
            lemma_x86_cost_le(opt, *b, 0nat);
            assert forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, zf0: bool, sf0: bool, of0: bool, flags_valid0: bool, scratch0: Seq<u64>|
                table_wf(s, nrows as int) && scratch0.len() == MAX_NODES implies ({
                    let fin = spec_exec_x86(
                        eb_opt.bytes_spec(),
                        #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0),
                        spec_block_steps(opt, nrows),
                    );
                    &&& fin.halted
                    &&& !fin.faulted
                    &&& fin.rip == eb_opt.bytes_spec().len() - 2
                    &&& fin.rsp == 0
                    &&& fin.table =~= eval_block(*b, s, nrows as int)
                }) by {
                let fin = spec_exec_x86(
                    eb_opt.bytes_spec(),
                    init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, zf0, sf0, of0, flags_valid0, scratch0),
                    spec_block_steps(opt, nrows),
                );
                assert(fin.table =~= eval_block(opt, s, nrows as int));
                assert(eval_block(opt, s, nrows as int) =~= eval_block(*b, s, nrows as int));
            };
        }
        (opt, eb_opt)
    } else {
        proof {
            let rm = b.read_mask_spec();
            assert((rm & !rm) == 0u8) by (bit_vector);
        }
        (*b, eb_orig)
    }
}

/// Gate 8 total convenience wrapper returning only the cost-monotone `BlockIr`.
pub fn optimize_block_costed(b: &BlockIr) -> (out: BlockIr)
    ensures
        out.domain_id_spec() == b.domain_id_spec(),
        out.cap_mask_spec() == b.cap_mask_spec(),
        out.write_col_spec() == b.write_col_spec(),
        mask_subset(out.read_mask_spec(), b.read_mask_spec()),
        forall|s: Seq<Seq<u64>>, nrows: int|
            table_wf(s, nrows) ==> eval_block(out, s, nrows) =~= eval_block(*b, s, nrows),
        spec_block_fixed_steps(out) <= spec_block_fixed_steps(*b),
        spec_block_row_steps(out) <= spec_block_row_steps(*b),
        spec_block_insn_count(out) <= spec_block_insn_count(*b),
        forall|nrows: nat| spec_block_steps(out, nrows) <= spec_block_steps(*b, nrows),
{
    let (out, _eb) = optimize_block_x86(b);
    out
}

/// Gate 8 total end-to-end verified compiler pipeline:
/// `fuse_and_optimize_adjacent_in_beat` -> `emit_block_x86`.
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
