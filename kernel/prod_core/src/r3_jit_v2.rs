//! Dual-Wall Verified Ring-3 `Dom 3` Workstation Block Compiler & Runner (`Phase 16A`).
//!
//! Security scope (honest TCB boundary):
//!   - **Wall 1 (Formally Verified Compiler + Validator):**
//!     `OpV1 -> x86-64` code generation, read-only region confinement (`RO_INPUT_MASK`),
//!     4 KiB / 512-instruction bounds, byte-level x86-64 semantic refinement
//!     (`lemma_emit_v1_exec_refines_ir_v1`), and static machine-code admission
//!     (`validator::validate_block`) are executed by Verus-proved `block_emit_v1::emit_v1_ring3_into`
//!     and `validator::validate_block` (0 `unsafe`, 0 `assume`/`admit`, Gate 8 total).
//!   - **Wall 2 (Hardware Ring-3 Containment):**
//!     Emitted code runs at genuine `CPL=3, CS=0x33` in `Dom 3` with per-domain KPTI `CR3`,
//!     W^X-audited PML4 (`U_RX` code, `U_RW + NX` stack/data/priv), clean audited `XSAVE`,
//!     `IBPB` + `VERW`, and hardware LAPIC preemption timer (`VEC_BEAT_TIMER` = 64).
//!   - **Unverified Frontend Boundary:**
//!     Text parsing & lowering from `EditBuf` source lines into `block_ir_v1::OpV1` is
//!     `#![forbid(unsafe_code)]` safe Rust (not Verus-proved). Even if the parser were
//!     buggy, Wall 1 rejects any invalid IR, RO-region write, or non-validator-admitted
//!     machine code before staging, and Wall 2 hardware-confines execution.
//!
//! Zero floats, zero SIMD, zero signed division, zero heap allocation, zero 4 KiB stack frames.
#![forbid(unsafe_code)]

use block_emit_v1::{
    emit_v1_ring3_into, EmitV1Err, MAX_V1_EMIT_BYTES, MAX_V1_EMIT_OPS,
};
use block_ir_v1::{BinOpV1, OpV1, RedOp, UnOpV1};
use kernel_hal::cpu::rdtsc_serialized;
use kernel_hal::prod_kpti::{PROD_CODE_VA, PROD_DATA_VA, PROD_PRIV_VA};
use kernel_hal::types::ProdRuntime;
use sha256::sha256_bytes;
use validator::{validate_block, MAX_BLOCK_INSNS};

use crate::edit_buf_v2::EditBuf;

pub const MAX_JIT_UNITS: usize = 64;
const MAX_CONSTS: usize = 10;
const MAX_STMTS: usize = 24;
const VEC_UD: u64 = 6;

// `PROD_DATA_VA` (frame slot 2, 4,096 B `U_RW+NX`): 8 disjoint 512-byte regions (`64 x i64` each).
const REG_OUT: u8 = 0; // [0..512)
const REG_PX: u8 = 1;  // [512..1024)
const REG_VX: u8 = 2;  // [1024..1536)
const REG_HP: u8 = 3;  // [1536..2048)
const REG_PY: u8 = 4;  // [2048..2560)
const REG_VY: u8 = 5;  // [2560..3072)
const REG_VAL: u8 = 6; // [3072..3584)
const REG_IDX: u8 = 7; // [3584..4096) — strictly read-only (`RO_INPUT_MASK`)!

// `PROD_PRIV_VA` (frame slot 3, 4,096 B `U_RW+NX`):
//   [0..128)   : `AttemptCtxV1.region_ptrs[0..16]` (`RCX` points to `PROD_PRIV_VA`)
//   [128..136) : `AttemptCtxV1.scalar_out_ptr` = `PROD_PRIV_VA + 136`
//   [136..144) : `scalar_out` (`i64`, written by verified scalar export epilogue)
//   [512..2560): scratch regions `8..12` (`512 B` each)
const OFF_SCALAR_OUT_PTR: usize = 128;
const OFF_SCALAR_OUT: usize = 136;
const REG_TMP0: u8 = 8;  // [512..1024)
const REG_TMP1: u8 = 9;  // [1024..1536)
const REG_TMP2: u8 = 10; // [1536..2048)

/// Region `7` (`i` loop index) and unused slots `12..15` are strictly read-only to Wall 1!
const RO_INPUT_MASK: u16 =
    (1u16 << REG_IDX) | (1u16 << 12) | (1u16 << 13) | (1u16 << 14) | (1u16 << 15);

/// Scalar IR register `31` (`MAX_REGS - 1`) is reserved for final `Reduce(Add)` scalar export.
const EXPORT_SCALAR_REG: u8 = 31;
const MAX_CONST_SCALAR_REGS: usize = 31;

#[derive(Copy, Clone, PartialEq, Eq)]
enum VarId {
    Px,
    Vx,
    Hp,
    Py,
    Vy,
    Val,
    Out,
    Idx,
}

impl VarId {
    fn region_id(self) -> u8 {
        match self {
            VarId::Out => REG_OUT,
            VarId::Px => REG_PX,
            VarId::Vx => REG_VX,
            VarId::Hp => REG_HP,
            VarId::Py => REG_PY,
            VarId::Vy => REG_VY,
            VarId::Val => REG_VAL,
            VarId::Idx => REG_IDX,
        }
    }

    fn writable(self) -> bool {
        !matches!(self, VarId::Idx)
    }
}

#[derive(Copy, Clone)]
enum Operand {
    Var(VarId),
    Imm(i64),
}

#[derive(Copy, Clone)]
enum BinOp {
    Copy,
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Sar,
    Max,
    Min,
}

#[derive(Copy, Clone)]
struct Stmt {
    line: usize,
    dst: VarId,
    op: BinOp,
    lhs: Operand,
    rhs: Operand,
}

#[derive(Copy, Clone)]
struct ConstDef {
    name_len: u8,
    name: [u8; 16],
    value: i64,
}

impl ConstDef {
    const fn empty() -> Self {
        Self {
            name_len: 0,
            name: [0u8; 16],
            value: 0,
        }
    }
}

/// Static `.bss` scratch area (housed inside `KCell<JitScratch>`, zero stack bloat!).
#[derive(Copy, Clone)]
pub struct JitScratch {
    consts: [ConstDef; MAX_CONSTS],
    const_count: usize,
    stmts: [Stmt; MAX_STMTS],
    stmt_count: usize,
    ops: [OpV1; MAX_V1_EMIT_OPS],
    op_count: usize,
    scalar_const_vals: [i64; MAX_CONST_SCALAR_REGS],
    scalar_const_count: usize,
    code: [u8; MAX_V1_EMIT_BYTES],
    code_len: usize,
    insn_count: usize,
    code_sha_word0: u32,
    out_bytes: [u8; MAX_JIT_UNITS * 8],
}

impl JitScratch {
    pub const fn empty() -> Self {
        Self {
            consts: [ConstDef::empty(); MAX_CONSTS],
            const_count: 0,
            stmts: [Stmt {
                line: 1,
                dst: VarId::Out,
                op: BinOp::Copy,
                lhs: Operand::Imm(0),
                rhs: Operand::Imm(0),
            }; MAX_STMTS],
            stmt_count: 0,
            ops: [OpV1::SetConst { dst: 0, val: 0 }; MAX_V1_EMIT_OPS],
            op_count: 0,
            scalar_const_vals: [0i64; MAX_CONST_SCALAR_REGS],
            scalar_const_count: 0,
            code: [0u8; MAX_V1_EMIT_BYTES],
            code_len: 0,
            insn_count: 0,
            code_sha_word0: 0,
            out_bytes: [0u8; MAX_JIT_UNITS * 8],
        }
    }

    #[inline(never)]
    pub fn scrub_zero(&mut self) {
        let mut i = 0usize;
        while i < MAX_CONSTS {
            kernel_hal::secret::explicit_zero_slice(&mut self.consts[i].name);
            self.consts[i].name_len = 0;
            self.consts[i].value = 0;
            i += 1;
        }
        self.const_count = 0;
        self.stmt_count = 0;
        self.op_count = 0;
        let mut r = 0usize;
        while r < MAX_CONST_SCALAR_REGS {
            self.scalar_const_vals[r] = 0;
            r += 1;
        }
        self.scalar_const_count = 0;
        kernel_hal::secret::explicit_zero_slice(&mut self.code);
        self.code_len = 0;
        self.insn_count = 0;
        self.code_sha_word0 = 0;
        kernel_hal::secret::explicit_zero_slice(&mut self.out_bytes);
    }

    #[inline(never)]
    pub fn read_out_samples32(&self, dst: &mut [i64; 32]) {
        let mut i = 0usize;
        while i < 32 {
            let b = i * 8;
            let raw = u64::from_le_bytes([
                self.out_bytes[b],
                self.out_bytes[b + 1],
                self.out_bytes[b + 2],
                self.out_bytes[b + 3],
                self.out_bytes[b + 4],
                self.out_bytes[b + 5],
                self.out_bytes[b + 6],
                self.out_bytes[b + 7],
            ]);
            dst[i] = raw as i64;
            i += 1;
        }
    }
}

#[derive(Copy, Clone)]
pub struct R3CompileErr {
    pub line: usize, // 1-based line number
    pub msg: &'static [u8],
}

#[derive(Copy, Clone)]
pub struct R3RunReceipt {
    pub n: usize,
    pub insns: usize,
    pub code_bytes: usize,
    pub compile_us: u64,
    pub run_us: u64,
    pub scalar: i64,
    pub out8: [i64; 8],
    pub sha_word0: u32,
    pub code_sha_word0: u32,
}

fn trim_slice(mut s: &[u8]) -> &[u8] {
    while !s.is_empty() && (s[0] == b' ' || s[0] == b'\t') {
        s = &s[1..];
    }
    while !s.is_empty() && (s[s.len() - 1] == b' ' || s[s.len() - 1] == b'\t') {
        s = &s[..s.len() - 1];
    }
    s
}

fn strip_comment(s: &[u8]) -> &[u8] {
    let mut i = 0usize;
    while i + 1 < s.len() {
        if s[i] == b'/' && s[i + 1] == b'/' {
            return &s[..i];
        }
        i += 1;
    }
    s
}

fn is_ident_char(b: u8) -> bool {
    (b >= b'a' && b <= b'z')
        || (b >= b'A' && b <= b'Z')
        || (b >= b'0' && b <= b'9')
        || b == b'_'
}

fn lookup_var(tok: &[u8]) -> Option<VarId> {
    if tok == b"px" {
        Some(VarId::Px)
    } else if tok == b"vx" {
        Some(VarId::Vx)
    } else if tok == b"hp" {
        Some(VarId::Hp)
    } else if tok == b"py" {
        Some(VarId::Py)
    } else if tok == b"vy" {
        Some(VarId::Vy)
    } else if tok == b"val" {
        Some(VarId::Val)
    } else if tok == b"out" {
        Some(VarId::Out)
    } else if tok == b"i" {
        Some(VarId::Idx)
    } else {
        None
    }
}

#[inline(never)]
fn parse_i64_literal(tok: &[u8]) -> Option<i64> {
    if tok.is_empty() {
        return None;
    }
    let (neg, digits) = if tok[0] == b'-' {
        (true, &tok[1..])
    } else if tok[0] == b'+' {
        (false, &tok[1..])
    } else {
        (false, tok)
    };
    if digits.is_empty() || digits.len() > 14 {
        return None;
    }
    let mut mag: u64 = 0;
    let mut i = 0usize;
    while i < digits.len() {
        let b = digits[i];
        if b < b'0' || b > b'9' {
            return None;
        }
        mag = mag.wrapping_mul(10).wrapping_add((b - b'0') as u64);
        i += 1;
    }
    if mag > 1_000_000_000_000 {
        return None;
    }
    if neg {
        Some(0i64.wrapping_sub(mag as i64))
    } else {
        Some(mag as i64)
    }
}

fn lookup_const(scratch: &JitScratch, tok: &[u8]) -> Option<i64> {
    let mut i = 0usize;
    while i < scratch.const_count {
        let c = &scratch.consts[i];
        let n = (c.name_len as usize).min(16);
        if &c.name[..n] == tok {
            return Some(c.value);
        }
        i += 1;
    }
    None
}

#[inline(never)]
fn parse_operand(scratch: &JitScratch, raw: &[u8]) -> Option<Operand> {
    let tok = trim_slice(raw);
    if tok.is_empty() {
        return None;
    }
    if let Some(v) = lookup_var(tok) {
        return Some(Operand::Var(v));
    }
    if let Some(cv) = lookup_const(scratch, tok) {
        return Some(Operand::Imm(cv));
    }
    parse_i64_literal(tok).map(Operand::Imm)
}

fn find_byte(s: &[u8], needle: u8) -> Option<usize> {
    let mut i = 0usize;
    while i < s.len() {
        if s[i] == needle {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline(never)]
fn parse_rhs_expr(scratch: &JitScratch, raw: &[u8]) -> Option<(BinOp, Operand, Operand)> {
    let expr = trim_slice(raw);
    if expr.is_empty() {
        return None;
    }
    if (expr.starts_with(b"max(") || expr.starts_with(b"min(")) && expr[expr.len() - 1] == b')' {
        let op = if expr[1] == b'a' { BinOp::Max } else { BinOp::Min };
        let inner = &expr[4..expr.len() - 1];
        let comma = find_byte(inner, b',')?;
        let lhs = parse_operand(scratch, &inner[..comma])?;
        let rhs = parse_operand(scratch, &inner[comma + 1..])?;
        return Some((op, lhs, rhs));
    }
    let mut i = 1usize;
    while i + 1 < expr.len() {
        if expr[i] == b'<' && expr[i + 1] == b'<' {
            let lhs = parse_operand(scratch, &expr[..i])?;
            let rhs = parse_operand(scratch, &expr[i + 2..])?;
            return Some((BinOp::Shl, lhs, rhs));
        }
        if expr[i] == b'>' && expr[i + 1] == b'>' {
            let lhs = parse_operand(scratch, &expr[..i])?;
            let rhs = parse_operand(scratch, &expr[i + 2..])?;
            return Some((BinOp::Sar, lhs, rhs));
        }
        i += 1;
    }
    i = 1usize;
    while i < expr.len() {
        let op = match expr[i] {
            b'+' => Some(BinOp::Add),
            b'-' => Some(BinOp::Sub),
            b'*' => Some(BinOp::Mul),
            b'&' => Some(BinOp::BitAnd),
            b'|' => Some(BinOp::BitOr),
            b'^' => Some(BinOp::BitXor),
            _ => None,
        };
        if let Some(bop) = op {
            let lhs = parse_operand(scratch, &expr[..i])?;
            let rhs = parse_operand(scratch, &expr[i + 1..])?;
            return Some((bop, lhs, rhs));
        }
        i += 1;
    }
    let lhs = parse_operand(scratch, expr)?;
    Some((BinOp::Copy, lhs, Operand::Imm(0)))
}

#[inline(never)]
fn parse_program(edit: &EditBuf, scratch: &mut JitScratch) -> Result<usize, R3CompileErr> {
    scratch.const_count = 0;
    scratch.stmt_count = 0;

    let mut in_beat = false;
    let mut saw_beat = false;
    let mut closed_beat = false;
    let mut n_units: usize = 32;

    let lcnt = edit.line_count();
    let mut row = 0usize;
    while row < lcnt {
        let line_no = row + 1;
        let line = trim_slice(strip_comment(edit.line_bytes(row)));
        if line.is_empty() {
            row += 1;
            continue;
        }
        if !in_beat {
            if line.starts_with(b"const ") {
                let rest = trim_slice(&line[6..]);
                let rest = if !rest.is_empty() && rest[rest.len() - 1] == b';' {
                    trim_slice(&rest[..rest.len() - 1])
                } else {
                    return Err(R3CompileErr { line: line_no, msg: b"expected ';' after const" });
                };
                let eq = match find_byte(rest, b'=') {
                    Some(p) => p,
                    None => return Err(R3CompileErr { line: line_no, msg: b"expected '=' in const" }),
                };
                let name = trim_slice(&rest[..eq]);
                let val_s = trim_slice(&rest[eq + 1..]);
                if name.is_empty() || name.len() > 16 {
                    return Err(R3CompileErr { line: line_no, msg: b"invalid const name" });
                }
                let mut k = 0usize;
                while k < name.len() {
                    if !is_ident_char(name[k]) {
                        return Err(R3CompileErr { line: line_no, msg: b"bad char in const name" });
                    }
                    k += 1;
                }
                let val = match parse_i64_literal(val_s) {
                    Some(v) => v,
                    None => return Err(R3CompileErr { line: line_no, msg: b"expected integer in const" }),
                };
                if name == b"N" {
                    if val < 1 || val > MAX_JIT_UNITS as i64 {
                        return Err(R3CompileErr { line: line_no, msg: b"const N must be in 1..64" });
                    }
                    n_units = val as usize;
                }
                if scratch.const_count >= MAX_CONSTS {
                    return Err(R3CompileErr { line: line_no, msg: b"too many const defs (max 10)" });
                }
                let slot = &mut scratch.consts[scratch.const_count];
                slot.name_len = name.len() as u8;
                k = 0;
                while k < name.len() {
                    slot.name[k] = name[k];
                    k += 1;
                }
                slot.value = val;
                scratch.const_count += 1;
            } else if line.starts_with(b"beat ") && line[line.len() - 1] == b'{' {
                if saw_beat {
                    return Err(R3CompileErr { line: line_no, msg: b"duplicate beat block" });
                }
                in_beat = true;
                saw_beat = true;
            } else {
                return Err(R3CompileErr { line: line_no, msg: b"expected const or beat { ... }" });
            }
        } else if line == b"}" {
            in_beat = false;
            closed_beat = true;
        } else {
            if line[line.len() - 1] != b';' {
                return Err(R3CompileErr { line: line_no, msg: b"missing ';' at end of stmt" });
            }
            let body = trim_slice(&line[..line.len() - 1]);
            let eq = match find_byte(body, b'=') {
                Some(p) => p,
                None => return Err(R3CompileErr { line: line_no, msg: b"expected assignment 'var = expr;'" }),
            };
            let lhs_tok = trim_slice(&body[..eq]);
            let dst = match lookup_var(lhs_tok) {
                Some(v) if v.writable() => v,
                _ => return Err(R3CompileErr { line: line_no, msg: b"unknown or read-only dst var" }),
            };
            let (op, lhs, rhs) = match parse_rhs_expr(scratch, &body[eq + 1..]) {
                Some(parsed) => parsed,
                None => return Err(R3CompileErr { line: line_no, msg: b"bad expression on right of '='" }),
            };
            if scratch.stmt_count >= MAX_STMTS {
                return Err(R3CompileErr { line: line_no, msg: b"too many stmts in beat (max 24)" });
            }
            scratch.stmts[scratch.stmt_count] = Stmt { line: line_no, dst, op, lhs, rhs };
            scratch.stmt_count += 1;
        }
        row += 1;
    }

    if !saw_beat || !closed_beat {
        return Err(R3CompileErr { line: edit.line_count().max(1), msg: b"missing or unclosed beat { ... }" });
    }
    if scratch.stmt_count == 0 {
        return Err(R3CompileErr { line: edit.line_count().max(1), msg: b"beat body has 0 statements" });
    }
    Ok(n_units)
}

// ===========================================================================
// Verified Wall-1 Lowering (`Stmt` -> `block_ir_v1::OpV1` -> `block_emit_v1`)
// ===========================================================================

fn push_op(scratch: &mut JitScratch, op: OpV1, line: usize) -> Result<(), R3CompileErr> {
    if scratch.op_count >= MAX_V1_EMIT_OPS {
        return Err(R3CompileErr { line, msg: b"block exceeds 32 verified IR ops" });
    }
    scratch.ops[scratch.op_count] = op;
    scratch.op_count += 1;
    Ok(())
}

fn intern_scalar_const(scratch: &mut JitScratch, val: i64, line: usize) -> Result<u8, R3CompileErr> {
    let mut i = 0usize;
    while i < scratch.scalar_const_count {
        if scratch.scalar_const_vals[i] == val {
            return Ok(i as u8);
        }
        i += 1;
    }
    if scratch.scalar_const_count >= MAX_CONST_SCALAR_REGS {
        return Err(R3CompileErr { line, msg: b"too many distinct constants (max 31)" });
    }
    let reg = scratch.scalar_const_count as u8;
    scratch.scalar_const_vals[scratch.scalar_const_count] = val;
    scratch.scalar_const_count += 1;
    push_op(scratch, OpV1::SetConst { dst: reg, val }, line)?;
    Ok(reg)
}

fn materialize_operand(
    scratch: &mut JitScratch,
    opnd: Operand,
    tmp_region: u8,
    line: usize,
) -> Result<u8, R3CompileErr> {
    match opnd {
        Operand::Var(v) => Ok(v.region_id()),
        Operand::Imm(val) => {
            let sreg = intern_scalar_const(scratch, val, line)?;
            push_op(scratch, OpV1::Fill { dst: tmp_region, val_reg: sreg }, line)?;
            Ok(tmp_region)
        }
    }
}

fn map_emit_v1_err(e: EmitV1Err) -> R3CompileErr {
    let msg: &'static [u8] = match e {
        EmitV1Err::EmptyProgram => b"wall1: empty IR program",
        EmitV1Err::TooManyOps => b"wall1: exceeds 32 IR ops",
        EmitV1Err::UnsupportedOp => b"wall1: unsupported IR op",
        EmitV1Err::InvalidIndex => b"wall1: invalid region or reg",
        EmitV1Err::UninitializedScalarReg => b"wall1: uninitialized scalar reg",
        EmitV1Err::WritesReadOnlyRegion => b"wall1: RO region write rejected",
        EmitV1Err::InvalidScalarExport => b"wall1: invalid scalar export",
        EmitV1Err::ProgramTooLarge => b"wall1: exceeds 4 KiB / 512 insns",
        EmitV1Err::BufferOverflow => b"wall1: code buffer overflow",
        EmitV1Err::ValidatorRejected => b"wall1: validator rejected code",
    };
    R3CompileErr { line: 1, msg }
}

/// Lowers parsed `scratch.stmts` to `block_ir_v1::OpV1` and compiles + validates directly into
/// `scratch.code` via Verus-proved `block_emit_v1::emit_v1_ring3_into` (invoking
/// `validator::validate_block` inside the verified compiler).
#[inline(never)]
fn lower_and_emit_v1(scratch: &mut JitScratch) -> Result<(), R3CompileErr> {
    scratch.op_count = 0;
    scratch.scalar_const_count = 0;
    scratch.code_len = 0;
    scratch.insn_count = 0;
    scratch.code_sha_word0 = 0;

    let stmt_count = scratch.stmt_count;
    let mut s = 0usize;
    while s < stmt_count {
        let st = scratch.stmts[s];
        let dst = st.dst.region_id();
        match st.op {
            BinOp::Copy => match st.lhs {
                Operand::Var(v) => {
                    push_op(scratch, OpV1::MapUn { dst, src: v.region_id(), op: UnOpV1::Copy }, st.line)?;
                }
                Operand::Imm(val) => {
                    let sreg = intern_scalar_const(scratch, val, st.line)?;
                    push_op(scratch, OpV1::Fill { dst, val_reg: sreg }, st.line)?;
                }
            },
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let ra = materialize_operand(scratch, st.lhs, REG_TMP0, st.line)?;
                let rb = materialize_operand(scratch, st.rhs, REG_TMP1, st.line)?;
                let bop = match st.op {
                    BinOp::Add => BinOpV1::Add,
                    BinOp::Sub => BinOpV1::Sub,
                    BinOp::Mul => BinOpV1::Mul,
                    BinOp::BitAnd => BinOpV1::And,
                    BinOp::BitOr => BinOpV1::Or,
                    _ => BinOpV1::Xor,
                };
                push_op(scratch, OpV1::MapBin { dst, a: ra, b: rb, op: bop }, st.line)?;
            }
            BinOp::Shl => match st.rhs {
                Operand::Imm(k) if k >= 0 && k < 64 => {
                    let scale = (1u64.wrapping_shl(k as u32)) as i64;
                    let ra = materialize_operand(scratch, st.lhs, REG_TMP0, st.line)?;
                    let rb = materialize_operand(scratch, Operand::Imm(scale), REG_TMP1, st.line)?;
                    push_op(scratch, OpV1::MapBin { dst, a: ra, b: rb, op: BinOpV1::Mul }, st.line)?;
                }
                _ => {
                    return Err(R3CompileErr {
                        line: st.line,
                        msg: b"wall1: << requires const 0..63",
                    });
                }
            },
            BinOp::Sar => {
                return Err(R3CompileErr {
                    line: st.line,
                    msg: b"wall1: >> unsupported in IR v1",
                });
            }
            BinOp::Max => {
                let ra = materialize_operand(scratch, st.lhs, REG_TMP0, st.line)?;
                let rb = materialize_operand(scratch, st.rhs, REG_TMP1, st.line)?;
                push_op(scratch, OpV1::MapBin { dst: REG_TMP2, a: ra, b: rb, op: BinOpV1::LtS }, st.line)?;
                push_op(scratch, OpV1::MapSelect { dst, cond: REG_TMP2, t: rb, f: ra }, st.line)?;
            }
            BinOp::Min => {
                let ra = materialize_operand(scratch, st.lhs, REG_TMP0, st.line)?;
                let rb = materialize_operand(scratch, st.rhs, REG_TMP1, st.line)?;
                push_op(scratch, OpV1::MapBin { dst: REG_TMP2, a: ra, b: rb, op: BinOpV1::LtS }, st.line)?;
                push_op(scratch, OpV1::MapSelect { dst, cond: REG_TMP2, t: ra, f: rb }, st.line)?;
            }
        }
        s += 1;
    }

    // Export scalar = wrapping sum(out[0..N]) directly via verified `Reduce(Add)` -> `[rcx + 128]`.
    push_op(
        scratch,
        OpV1::Reduce { dst_reg: EXPORT_SCALAR_REG, src: REG_OUT, op: RedOp::Add },
        1,
    )?;

    let meta = match emit_v1_ring3_into(
        &scratch.ops[..scratch.op_count],
        RO_INPUT_MASK,
        true,
        EXPORT_SCALAR_REG,
        &mut scratch.code,
    ) {
        Ok(m) => m,
        Err(e) => return Err(map_emit_v1_err(e)),
    };

    scratch.code_len = meta.len;
    scratch.insn_count = meta.insn_count;
    scratch.code_sha_word0 = meta.sha256.words[0];
    Ok(())
}

/// Boot-time Wall-1 negative self-test: proves `emit_v1_ring3_into` rejects RO-region writes
/// and `validator::validate_block` rejects hostile machine code (`int 0x80`, `ret`, `syscall`).
#[inline(never)]
pub fn wall1_boot_selftest(scratch: &mut JitScratch) -> bool {
    let ro_attack = [OpV1::MapUn { dst: REG_IDX, src: REG_OUT, op: UnOpV1::Copy }];
    let ro_denied = matches!(
        emit_v1_ring3_into(&ro_attack, RO_INPUT_MASK, false, 0, &mut scratch.code),
        Err(EmitV1Err::WritesReadOnlyRegion)
    );
    let int80_denied = validate_block(&[0xCD, 0x80, 0x0F, 0x0B], MAX_BLOCK_INSNS).is_err();
    let ret_denied = validate_block(&[0xC3], MAX_BLOCK_INSNS).is_err();
    let syscall_denied = validate_block(&[0x0F, 0x05, 0x0F, 0x0B], MAX_BLOCK_INSNS).is_err();
    scratch.scrub_zero();
    ro_denied && int80_denied && ret_denied && syscall_denied
}

fn ticks_to_us(ticks: u64, tsc_hz: u64) -> u64 {
    let mhz = tsc_hz / 1_000_000;
    if mhz > 0 {
        ticks / mhz
    } else if tsc_hz > 0 {
        ticks.saturating_mul(1_000_000) / tsc_hz
    } else {
        0
    }
}

/// Compiles `edit` via Verus-proved Wall 1 (`block_emit_v1::emit_v1_ring3_into` +
/// `validator::validate_block`), stages into Wall 2 Ring-3 `Dom 3` (`U_RX` + `W^X` audited PML4),
/// runs real hardware `CPL=3` execution under LAPIC preemption exiting at the exact final `ud2`
/// (`#UD`, vector `6`), and hashes `out[0..N]` with Verus FIPS 180-4 SHA-256.
#[inline(never)]
pub fn compile_and_run_dom3(
    rt: &ProdRuntime,
    edit: &EditBuf,
    scratch: &mut JitScratch,
) -> Result<R3RunReceipt, R3CompileErr> {
    let tsc_hz = rt.timer_report().tsc_hz;

    let t0 = rdtsc_serialized().raw();
    let n_units = parse_program(edit, scratch)?;
    lower_and_emit_v1(scratch)?;
    let t1 = rdtsc_serialized().raw();

    if scratch.code_len < 2 || scratch.code_len > MAX_V1_EMIT_BYTES {
        return Err(R3CompileErr { line: 1, msg: b"wall1: invalid emitted length" });
    }

    // Stage freshly verified code into Ring-3 `Dom 3` with `map_priv = true` (`PROD_PRIV_VA` mapped `U_RW+NX`).
    let mut regs = match rt.stage_prod_domain(3, &scratch.code[..scratch.code_len], true) {
        Some(r) => r,
        None => return Err(R3CompileErr { line: 1, msg: b"Dom 3 W^X stage failed" }),
    };

    // Seed input columns into `Dom 3`'s `U_RW` data frame (slot 2 = `PROD_DATA_VA`).
    // `REG_OUT` (offset 0) and `REG_VAL` (offset 3072) are already zeroed by `stage_prod_domain`.
    let mut i = 0usize;
    while i < n_units {
        let off = i * 8;
        let px = (i as u64) * 4;
        let vx = 2 + ((i as u64) & 3);
        let hp = 100u64;
        let py = (i as u64) * 2;
        let vy = 1u64;
        let idx_val = i as u64;
        if !rt.write_prod_frame_u64(3, 2, (REG_PX as usize) * 512 + off, px)
            || !rt.write_prod_frame_u64(3, 2, (REG_VX as usize) * 512 + off, vx)
            || !rt.write_prod_frame_u64(3, 2, (REG_HP as usize) * 512 + off, hp)
            || !rt.write_prod_frame_u64(3, 2, (REG_PY as usize) * 512 + off, py)
            || !rt.write_prod_frame_u64(3, 2, (REG_VY as usize) * 512 + off, vy)
            || !rt.write_prod_frame_u64(3, 2, (REG_IDX as usize) * 512 + off, idx_val)
        {
            return Err(R3CompileErr { line: 1, msg: b"Dom 3 data seed failed" });
        }
        i += 1;
    }

    // Populate `AttemptCtxV1` in `Dom 3`'s private frame (slot 3 = `PROD_PRIV_VA`):
    //   region_ptrs[0..8]   -> `PROD_DATA_VA + r * 512`
    //   region_ptrs[8..12]  -> `PROD_PRIV_VA + 512 + (r - 8) * 512`
    //   region_ptrs[12..16] -> 0 (RO-protected unused slots)
    //   scalar_out_ptr      -> `PROD_PRIV_VA + 136`
    let mut r = 0usize;
    while r < 8 {
        if !rt.write_prod_frame_u64(3, 3, r * 8, PROD_DATA_VA + (r as u64) * 512) {
            return Err(R3CompileErr { line: 1, msg: b"Dom 3 ctx seed failed" });
        }
        r += 1;
    }
    while r < 12 {
        if !rt.write_prod_frame_u64(3, 3, r * 8, PROD_PRIV_VA + 512 + ((r - 8) as u64) * 512) {
            return Err(R3CompileErr { line: 1, msg: b"Dom 3 ctx scratch seed failed" });
        }
        r += 1;
    }
    if !rt.write_prod_frame_u64(3, 3, OFF_SCALAR_OUT_PTR, PROD_PRIV_VA + (OFF_SCALAR_OUT as u64))
        || !rt.write_prod_frame_u64(3, 3, OFF_SCALAR_OUT, 0)
    {
        return Err(R3CompileErr { line: 1, msg: b"Dom 3 scalar port seed failed" });
    }

    // `block_emit_v1` Win64/KPTI ABI: `RCX = AttemptCtxV1 VA`, `RDX = nrows`.
    regs.set_rcx_rdx(PROD_PRIV_VA, n_units as u64);

    // Execute REAL Hardware Ring-3 (`CPL=3, CS=0x33`, own `CR3`, `IBPB`, `VERW`, LAPIC timer) -> `ud2`!
    let t2 = rdtsc_serialized().raw();
    rt.run_prod_domain(&mut regs);
    let t3 = rdtsc_serialized().raw();

    let expected_ud2_rip = PROD_CODE_VA.wrapping_add((scratch.code_len as u64).wrapping_sub(2));
    if regs.trap_vec() != VEC_UD || regs.rip() != expected_ud2_rip {
        return Err(R3CompileErr { line: 1, msg: b"Ring-3 domain trapped unexpected fault" });
    }

    let scalar = rt.read_prod_frame_u64(3, 3, OFF_SCALAR_OUT).unwrap_or(0) as i64;
    let mut out8 = [0i64; 8];
    let mut j = 0usize;
    while j < n_units {
        let word = rt.read_prod_frame_u64(3, 2, j * 8).unwrap_or(0);
        if j < 8 {
            out8[j] = word as i64;
        }
        let le = word.to_le_bytes();
        let base = j * 8;
        let mut b = 0usize;
        while b < 8 {
            scratch.out_bytes[base + b] = le[b];
            b += 1;
        }
        j += 1;
    }

    // Hash exact Ring-3 output bytes with Verus FIPS 180-4 SHA-256!
    let digest = sha256_bytes(&scratch.out_bytes[..n_units * 8]);

    Ok(R3RunReceipt {
        n: n_units,
        insns: scratch.insn_count,
        code_bytes: scratch.code_len,
        compile_us: ticks_to_us(t1.wrapping_sub(t0), tsc_hz),
        run_us: ticks_to_us(t3.wrapping_sub(t2), tsc_hz),
        scalar,
        out8,
        sha_word0: digest.words[0],
        code_sha_word0: scratch.code_sha_word0,
    })
}

/// Safe signed `i64` decimal formatter (zero signed `/` or `%`!).
pub fn format_i64_dec(v: i64, out: &mut [u8; 24]) -> usize {
    let mut idx = 0usize;
    let mag: u64 = if v < 0 {
        out[0] = b'-';
        idx = 1;
        0u64.wrapping_sub(v as u64)
    } else {
        v as u64
    };
    if mag == 0 {
        out[idx] = b'0';
        return idx + 1;
    }
    let mut rev = [0u8; 20];
    let mut n = 0usize;
    let mut cur = mag;
    while cur > 0 && n < 20 {
        rev[n] = b'0' + (cur % 10) as u8;
        cur /= 10;
        n += 1;
    }
    let mut i = 0usize;
    while i < n {
        out[idx] = rev[n - 1 - i];
        idx += 1;
        i += 1;
    }
    idx
}

#[inline(never)]
pub fn format_u32_hex8(v: u32, out: &mut [u8; 8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut i = 0usize;
    while i < 8 {
        let shift = (7 - i) * 4;
        out[i] = HEX[((v >> shift) & 0xF) as usize];
        i += 1;
    }
}

#[inline(never)]
pub fn append_bytes(dst: &mut [u8], pos: &mut usize, src: &[u8]) {
    let mut i = 0usize;
    while i < src.len() && *pos < dst.len() {
        dst[*pos] = src[i];
        *pos += 1;
        i += 1;
    }
}

#[inline(never)]
pub fn append_i64(dst: &mut [u8], pos: &mut usize, v: i64) {
    let mut tmp = [0u8; 24];
    let n = format_i64_dec(v, &mut tmp);
    append_bytes(dst, pos, &tmp[..n]);
}

#[inline(never)]
pub fn append_u64(dst: &mut [u8], pos: &mut usize, mut v: u64) {
    if v == 0 {
        append_bytes(dst, pos, b"0");
        return;
    }
    let mut rev = [0u8; 20];
    let mut n = 0usize;
    while v > 0 && n < 20 {
        rev[n] = b'0' + (v % 10) as u8;
        v /= 10;
        n += 1;
    }
    let mut i = 0usize;
    while i < n && *pos < dst.len() {
        dst[*pos] = rev[n - 1 - i];
        *pos += 1;
        i += 1;
    }
}
