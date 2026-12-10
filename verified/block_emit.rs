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
    fuse_and_optimize_adjacent_in_beat, observe_view, replace_adjacent_in_beat,
    table_eq_except, table_eq_on_mask, table_wf,
    u64_add, u64_and, u64_mul, u64_or, u64_sub, u64_xor,
};

verus! {

// ============================================================================
// Constants
// ============================================================================

/// Maximum byte length of an emitted scalar `CoreBlock` v0 x86-64 stream.
/// Worst-case bound for 32 spilled `Mul` nodes:
///   22 (prologue) + 9 (loop hdr) + 32*25 (body) + 16 (store) + 9 (latch) + 9 (epilogue) = 865 <= 1024.
pub const MAX_EMITTED_BYTES: usize = 1024;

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

/// True iff `node` directly reads SSA node index `j`.
pub open spec fn node_uses(node: ExprNode, j: int) -> bool {
    match node {
        ExprNode::Const(_) | ExprNode::ReadCol(_) => false,
        ExprNode::Add(a, b) | ExprNode::Sub(a, b) | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b) | ExprNode::And(a, b) | ExprNode::Or(a, b) =>
            (a as int) == j || (b as int) == j,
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
        match node_bin_parts_exec(nd) {
            Some((_, a, b_idx)) => {
                if k > last_use[a] {
                    last_use[a] = k;
                }
                if k > last_use[b_idx] {
                    last_use[b_idx] = k;
                }
            }
            None => {}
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
    let pref_a: Option<RegId> = match node_bin_parts(nd) {
        Some((_, a, _)) => if (a as int) < i {
            match locs[a as int] {
                AllocLoc::Reg(r) =>
                    if spec_loc_free_at(b, locs, i, AllocLoc::Reg(r)) { Some(r) } else { None },
                AllocLoc::Spill(_) => None,
            }
        } else { None },
        None => None,
    };
    let pref_b: Option<RegId> = match node_bin_parts(nd) {
        Some((op, _, b_idx)) => if bin_op_comm(op) && (b_idx as int) < i {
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
            let uses = match node_bin_parts_exec(nd) {
                Some((_, a, b_idx)) => a == j0 || b_idx == j0,
                None => false,
            };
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

        let pref_a: Option<RegId> = match node_bin_parts_exec(nd) {
            Some((_, a, _)) => if a < i {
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
        let pref_b: Option<RegId> = match node_bin_parts_exec(nd) {
            Some((op, _, b_idx)) => if bin_op_comm_exec(op) && b_idx < i {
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
                                ..st
                            }
                        } else {
                            X86State {
                                rip: (p + 7) as nat,
                                rsp: st.rsp + imm,
                                cf: spec_u64_mod(st.rsp) + spec_u64_mod(imm) >= 0x1_0000_0000_0000_0000int,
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
                            ..st
                        }
                    } else if b0 == 0x4Du8 && p + 3 <= code.len() && op == 0x01u8 && code[p + 2] == 0xC9u8 {
                        X86State { rip: (p + 3) as nat, r9: u64_add(st.r9, st.r9), cf: spec_add_cf(st.r9, st.r9), ..st }
                    } else if b0 == 0x4Du8 && p + 3 <= code.len() && op == 0x31u8 && code[p + 2] == 0xC0u8 {
                        X86State { rip: (p + 3) as nat, r8: u64_xor(st.r8, st.r8), cf: false, ..st }
                    } else if b0 == 0x4Du8 && p + 3 <= code.len() && op == 0x39u8 && code[p + 2] == 0xC8u8 {
                        X86State { rip: (p + 3) as nat, cf: st.r8 < st.r9, ..st }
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
                                    write_phys_reg(X86State { rip: (p + 8) as nat, cf, ..st }, dst, res)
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
                                        X86State { rip: (p + 9) as nat, cf: spec_imul_cf(lhs, rhs), ..st },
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
                                    X86State { rip: (p + 4) as nat, cf: spec_imul_cf(lhs, rhs), ..st },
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
                                    write_phys_reg(X86State { rip: (p + 3) as nat, cf, ..st }, dst, res)
                                }
                            }
                            _ => x86_fault(st),
                        }
                    } else {
                        x86_fault(st)
                    }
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

// ============================================================================
// Section 3b: Layout Bounds & Clean `matches_at` Slice Lemmas
// ============================================================================

proof fn lemma_emit_node_plan_bounds(node: ExprNode, plan: RegPlan, idx: int)
    ensures
        spec_emit_node_plan(node, plan, idx).len() <= 25,
        spec_node_insns_plan(node, plan, idx) <= 3,
{
}

proof fn lemma_emit_nodes_plan_bounds(nodes: Seq<ExprNode>, plan: RegPlan, k: int)
    requires 0 <= k <= nodes.len(),
    ensures
        spec_emit_nodes_plan(nodes, plan, k).len() <= k * 25,
        spec_nodes_insns_plan(nodes, plan, k) <= (k * 3) as nat,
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
            || op == 0x23u8 || op == 0x2Bu8 || op == 0x33u8,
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
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, d, a_loc);
    lemma_decode_alu_loc(code, pos + s1.len(), op, d, b_loc);
    lemma_stream_step_plain_2(code, pos, s1.len() as int, s2.len() as int, max_rem, target);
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
    lemma_matches_at_concat(code, pos, s1 + s2, s3);
    lemma_matches_at_concat(code, pos, s1, s2);
    lemma_decode_load_loc(code, pos, PhysReg::R10, a_loc);
    lemma_decode_alu_loc(code, pos + s1.len(), op, PhysReg::R10, b_loc);
    lemma_decode_store_spill(code, pos + s1.len() + s2.len(), PhysReg::R10, ds as nat);
    lemma_stream_step_plain_3(code, pos, s1.len() as int, s2.len() as int, s3.len() as int, max_rem, target);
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
    }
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
        lemma_decode_one_node_plan_chain(code, pos, b.nodes_spec()[k], plan, k, max_rem_end + rem_insns, target);
    }
}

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
        spec_step_x86(code, st) == (X86State { rip: st.rip + 7, rsp: st.rsp - 256, cf: spec_u64_mod(st.rsp) < 256int, ..st }),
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
        spec_step_x86(code, st) == (X86State { rip: st.rip + 7, rsp: st.rsp + 256, cf: spec_u64_mod(st.rsp) + 256int >= 0x1_0000_0000_0000_0000int, ..st }),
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
    let r8v = st.r8;
    assert((r8v ^ r8v) == 0u64) by (bit_vector);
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
        !st.halted && !st.faulted,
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
            X86State { rip: (st.rip + insn_alu_reg(op, dst, src).len()) as nat, cf: eval_bin_op_cf(op, lhs, rhs), ..st },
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
            X86State { rip: (st.rip + insn_alu_spill(op, dst, slot).len()) as nat, cf: eval_bin_op_cf(op, lhs, rhs), ..st },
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
            X86State { rip: (st.rip + insn_alu_loc(op, dst, src).len()) as nat, cf: eval_bin_op_cf(op, lhs, rhs), ..st },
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
    let pos = st.rip as int;
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys(dr);
            if a_loc == dst {
                lemma_exec_step(code, st, 1nat);
                lemma_step_alu_loc(code, st, op, d, b_loc);
            } else if b_loc == dst && bin_op_comm(op) {
                lemma_exec_step(code, st, 1nat);
                lemma_step_alu_loc(code, st, op, d, a_loc);
                lemma_bin_op_comm(op, va, vb);
            } else if b_loc == dst {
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
            } else {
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
        }
        AllocLoc::Spill(ds) => {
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
    }
}

/// Executing node `i` under a validated `RegPlan` computes `eval_node(..., i)` into
/// `plan.loc[i]` and preserves all other live SSA values `j < i`.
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
    lemma_emit_block_plan_node_slice(b, plan, i);
    let code = spec_emit_block_with_plan(b, plan);
    let node = b.nodes_spec()[i];
    let dst = plan.loc@[i];
    let pos = spec_node_offset_plan(b.nodes_spec(), plan, i);
    let val = eval_node(b.nodes_spec(), i, orig_s, row);
    assert(block_ir::node_wf_at(node, i, b.read_mask_spec()));

    let st_next = spec_exec_x86(code, st, spec_node_insns_plan(node, plan, i));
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
        _ => {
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
    }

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
    scratch0: Seq<u64>,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        spec_validate_reg_plan(b, plan),
        table_wf(s, nrows as int),
        scratch0.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block_with_plan(b, plan);
        let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0);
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
    let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0);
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
    scratch0: Seq<u64>,
)
    requires
        block_args_wf(b.nodes_spec(), b.node_count_spec(), b.read_mask_spec(), b.write_col_spec(), b.cap_mask_spec()),
        table_wf(s, nrows as int),
        scratch0.len() == MAX_NODES,
    ensures ({
        let code = spec_emit_block(b);
        let st0 = init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0);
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
    let start = *pos;
    match dst {
        AllocLoc::Reg(dr) => {
            let d = to_phys_exec(dr);
            if alloc_loc_eq(a_loc, dst) {
                emit_alu_loc(buf, pos, op, d, b_loc);
                1usize
            } else if alloc_loc_eq(b_loc, dst) && bin_op_comm_exec(op) {
                emit_alu_loc(buf, pos, op, d, a_loc);
                1usize
            } else if alloc_loc_eq(b_loc, dst) {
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
        AllocLoc::Spill(ds) => {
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
        *old(pos) + 25 <= MAX_EMITTED_BYTES,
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
        _ => match node_bin_parts_exec(node) {
            Some((op, a, b_idx)) => {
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
                &&& eb.write_col_spec() == b.write_col_spec()
                &&& validator::spec_stream_valid(eb.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int)
                &&& validator::spec_stream_branches_aligned(eb.bytes_spec(), 0)
                &&& !validator::spec_stream_uses_avx2(eb.bytes_spec(), 0)
                &&& eb.digest_spec() == validator::spec_block_digest(eb.bytes_spec())
                &&& forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, scratch0: Seq<u64>|
                    table_wf(s, nrows as int) && scratch0.len() == MAX_NODES ==> ({
                        let fin = spec_exec_x86(
                            eb.bytes_spec(),
                            #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0),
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
            pos as int <= spec_body_start(has_frame) + (i as int) * 25,
            insns as nat == spec_prologue_insns(has_frame) + 2nat + spec_nodes_insns_plan(b.nodes_spec(), *plan, i as int),
            insns <= 8 + i * 3,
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
        assert forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES implies ({
                let fin = spec_exec_x86(
                    buf@.subrange(0, pos as int),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0),
                    spec_block_steps_plan(*b, *plan, nrows),
                );
                &&& fin.halted
                &&& !fin.faulted
                &&& fin.rip == buf@.subrange(0, pos as int).len() - 2
                &&& fin.rsp == 0
                &&& fin.table =~= eval_block(*b, s, nrows as int)
            }) by {
            lemma_spec_emit_plan_exec_refines_ir_arb(*b, *plan, s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0);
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
        eb.write_col_spec() == b.write_col_spec(),
        validator::spec_stream_valid(eb.bytes_spec(), 0, validator::MAX_BLOCK_INSNS as int),
        validator::spec_stream_branches_aligned(eb.bytes_spec(), 0),
        !validator::spec_stream_uses_avx2(eb.bytes_spec(), 0),
        eb.digest_spec() == validator::spec_block_digest(eb.bytes_spec()),
        forall|s: Seq<Seq<u64>>, nrows: nat, rax0: u64, r8_0: u64, r9_0: u64, r10_0: u64, r11_0: u64, cf0: bool, scratch0: Seq<u64>|
            table_wf(s, nrows as int) && scratch0.len() == MAX_NODES ==> ({
                let fin = spec_exec_x86(
                    eb.bytes_spec(),
                    #[trigger] init_x86_state_arb(s, nrows, rax0, r8_0, r9_0, r10_0, r11_0, cf0, scratch0),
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
            }
        }
    }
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
