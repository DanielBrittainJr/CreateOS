//! Unverified Sandboxed Ring-3 `Dom 3` Demo Block-to-x86-64 Compiler & Runner.
//!
//! Security scope: this module is `#![forbid(unsafe_code)]` safe Rust, **NOT** Verus-verified
//! and **NOT** routed through `block_emit`/`validator`. Isolation relies on Wall 2 hardware
//! containment only (Ring-3 CPL=3, per-domain KPTI CR3, W^X audited PML4, clean XSAVE, and
//! hardware LAPIC preemption timer on `VEC_BEAT_TIMER` = 64). Zero floats, zero SIMD, zero
//! signed division, zero heap allocation, and zero hardcoded outputs.
//!
//! Pipeline:
//!   1. Parses live editable `EditBuf` (`const NAME = INT;`, `beat Name { ... }`, assignments,
//!      binary arithmetic `+ - * & | ^ << >>`, and `max(a, b)` / `min(a, b)`).
//!   2. Compiles directly to bounded native x86-64 machine code targeting `R8` (`PROD_DATA_VA`,
//!      `4,096 B` `U_RW`), returning `scalar = sum(out[0..N])` in `RDI` via `int 0x80`.
//!   3. Stages into Ring-3 `Dom 3` via `ProdRuntime::stage_prod_domain(3, code, false)` (`U_RX`
//!      code page, `W^X` audited PML4, clean `XSAVE`, own `CR3`), seeds `px/vx/hp/py/vy` into
//!      `Dom 3`'s `PROD_DATA_VA`, runs real hardware `CPL=3, CS=0x33` execution until `int 0x80`,
//!      reads back computed `out[0..N]`, and hashes `out[0..N]` with Verus FIPS 180-4 `sha256`!
#![forbid(unsafe_code)]

use kernel_hal::cpu::rdtsc_serialized;
use kernel_hal::types::ProdRuntime;
use sha256::sha256_bytes;

use crate::edit_buf_v2::EditBuf;

pub const MAX_JIT_UNITS: usize = 64;
const MAX_CONSTS: usize = 10;
const MAX_STMTS: usize = 24;
const MAX_CODE_BYTES: usize = 1024;
const VEC_SYSCALL: u64 = 0x80;

// `PROD_DATA_VA` (`R8`) 4,096-byte `U_RW` array layout (`64` x `i64` = `512 B` each):
const OFF_OUT: u32 = 0;
const OFF_PX: u32 = 512;
const OFF_VX: u32 = 1024;
const OFF_HP: u32 = 1536;
const OFF_PY: u32 = 2048;
const OFF_VY: u32 = 2560;

#[derive(Copy, Clone, PartialEq, Eq)]
enum VarId {
    Px,  // R9  (9)
    Vx,  // R10 (10)
    Hp,  // R12 (12)
    Py,  // R13 (13)
    Vy,  // R14 (14)
    Val, // R15 (15)
    Out, // RDX (2)
    Idx, // RCX (1, read-only loop index)
}

impl VarId {
    fn reg_code(self) -> u8 {
        match self {
            VarId::Px => 9,
            VarId::Vx => 10,
            VarId::Hp => 12,
            VarId::Py => 13,
            VarId::Vy => 14,
            VarId::Val => 15,
            VarId::Out => 2,
            VarId::Idx => 1,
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
    code: [u8; MAX_CODE_BYTES],
    code_len: usize,
    insn_count: usize,
    out_bytes: [u8; MAX_JIT_UNITS * 8],
}

impl JitScratch {
    pub const fn empty() -> Self {
        Self {
            consts: [ConstDef::empty(); MAX_CONSTS],
            const_count: 0,
            stmts: [Stmt {
                dst: VarId::Out,
                op: BinOp::Copy,
                lhs: Operand::Imm(0),
                rhs: Operand::Imm(0),
            }; MAX_STMTS],
            stmt_count: 0,
            code: [0u8; MAX_CODE_BYTES],
            code_len: 0,
            insn_count: 0,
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
        kernel_hal::secret::explicit_zero_slice(&mut self.code);
        self.code_len = 0;
        self.insn_count = 0;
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
    // Check `max(a, b)` or `min(a, b)`
    if (expr.starts_with(b"max(") || expr.starts_with(b"min(")) && expr[expr.len() - 1] == b')' {
        let op = if expr[1] == b'a' { BinOp::Max } else { BinOp::Min };
        let inner = &expr[4..expr.len() - 1];
        let comma = find_byte(inner, b',')?;
        let lhs = parse_operand(scratch, &inner[..comma])?;
        let rhs = parse_operand(scratch, &inner[comma + 1..])?;
        return Some((op, lhs, rhs));
    }
    // Check 2-char shift operators `<<` and `>>`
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
    // Check 1-char binary operators `+`, `-`, `*`, `&`, `|`, `^` (skipping leading unary sign at i==0)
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
    // Simple copy: `dst = operand`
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
            scratch.stmts[scratch.stmt_count] = Stmt { dst, op, lhs, rhs };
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
// Native x86-64 Machine-Code Emitter (Ring-3 `Dom 3`, `R8 = PROD_DATA_VA`)
// ===========================================================================

#[inline(never)]
fn emit_bytes(scratch: &mut JitScratch, bytes: &[u8]) -> bool {
    if scratch.code_len + bytes.len() > MAX_CODE_BYTES {
        return false;
    }
    let mut i = 0usize;
    while i < bytes.len() {
        scratch.code[scratch.code_len] = bytes[i];
        scratch.code_len += 1;
        i += 1;
    }
    scratch.insn_count += 1;
    true
}

#[inline(never)]
fn emit_load_r8_rcx8_disp(scratch: &mut JitScratch, dst: VarId, disp: u32) -> bool {
    let rc = dst.reg_code();
    let rex = 0x49u8 | ((rc >> 3) << 2);
    let modrm = 0x84u8 | ((rc & 7) << 3);
    let d = disp.to_le_bytes();
    emit_bytes(scratch, &[rex, 0x8B, modrm, 0xC8, d[0], d[1], d[2], d[3]])
}

#[inline(never)]
fn emit_store_r8_rcx8_disp(scratch: &mut JitScratch, src: VarId, disp: u32) -> bool {
    let rc = src.reg_code();
    let rex = 0x49u8 | ((rc >> 3) << 2);
    let modrm = 0x84u8 | ((rc & 7) << 3);
    let d = disp.to_le_bytes();
    emit_bytes(scratch, &[rex, 0x89, modrm, 0xC8, d[0], d[1], d[2], d[3]])
}

#[inline(never)]
fn emit_load_rax(scratch: &mut JitScratch, op: Operand) -> bool {
    match op {
        Operand::Var(v) => {
            let rc = v.reg_code();
            let rex = 0x48u8 | ((rc >> 3) << 2);
            let modrm = 0xC0u8 | ((rc & 7) << 3);
            emit_bytes(scratch, &[rex, 0x89, modrm])
        }
        Operand::Imm(imm) => {
            let b = (imm as u64).to_le_bytes();
            emit_bytes(scratch, &[0x48, 0xB8, b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
        }
    }
}

#[inline(never)]
fn emit_load_rbx(scratch: &mut JitScratch, op: Operand) -> bool {
    match op {
        Operand::Var(v) => {
            let rc = v.reg_code();
            let rex = 0x48u8 | ((rc >> 3) << 2);
            let modrm = 0xC3u8 | ((rc & 7) << 3);
            emit_bytes(scratch, &[rex, 0x89, modrm])
        }
        Operand::Imm(imm) => {
            let b = (imm as u64).to_le_bytes();
            emit_bytes(scratch, &[0x48, 0xBB, b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
        }
    }
}

#[inline(never)]
fn emit_store_dst_from_rax(scratch: &mut JitScratch, dst: VarId) -> bool {
    let rc = dst.reg_code();
    let rex = 0x48u8 | (rc >> 3);
    let modrm = 0xC0u8 | (rc & 7);
    emit_bytes(scratch, &[rex, 0x89, modrm])
}

#[inline(never)]
fn emit_x86_kernel(scratch: &mut JitScratch, n_units: usize) -> Result<(), R3CompileErr> {
    scratch.code_len = 0;
    scratch.insn_count = 0;

    // Prologue: rcx = 0 (i), r11 = 0 (scalar accumulator)
    let mut ok = emit_bytes(scratch, &[0x31, 0xC9]); // xor ecx, ecx
    ok &= emit_bytes(scratch, &[0x45, 0x31, 0xDB]);  // xor r11d, r11d

    // Loop header: load unit arrays from `[r8 + rcx*8 + disp]`
    let loop_start = scratch.code_len;
    ok &= emit_load_r8_rcx8_disp(scratch, VarId::Px, OFF_PX);
    ok &= emit_load_r8_rcx8_disp(scratch, VarId::Vx, OFF_VX);
    ok &= emit_load_r8_rcx8_disp(scratch, VarId::Hp, OFF_HP);
    ok &= emit_load_r8_rcx8_disp(scratch, VarId::Py, OFF_PY);
    ok &= emit_load_r8_rcx8_disp(scratch, VarId::Vy, OFF_VY);
    ok &= emit_bytes(scratch, &[0x45, 0x31, 0xFF]); // xor r15d, r15d (val = 0)
    ok &= emit_bytes(scratch, &[0x31, 0xD2]);       // xor edx, edx   (out = 0)

    // Compiled user statements
    let mut si = 0usize;
    while si < scratch.stmt_count && ok {
        let st = scratch.stmts[si];
        ok &= emit_load_rax(scratch, st.lhs);
        match st.op {
            BinOp::Copy => {}
            BinOp::Add => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x01, 0xD8]); // add rax, rbx
            }
            BinOp::Sub => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x29, 0xD8]); // sub rax, rbx
            }
            BinOp::Mul => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x0F, 0xAF, 0xC3]); // imul rax, rbx
            }
            BinOp::BitAnd => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x21, 0xD8]); // and rax, rbx
            }
            BinOp::BitOr => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x09, 0xD8]); // or rax, rbx
            }
            BinOp::BitXor => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x31, 0xD8]); // xor rax, rbx
            }
            BinOp::Shl => match st.rhs {
                Operand::Imm(sh) => {
                    let s = (sh as u8) & 63;
                    ok &= emit_bytes(scratch, &[0x48, 0xC1, 0xE0, s]); // shl rax, imm8
                }
                Operand::Var(_) => {
                    ok &= emit_load_rbx(scratch, st.rhs);
                    ok &= emit_bytes(scratch, &[0x51]);             // push rcx
                    ok &= emit_bytes(scratch, &[0x48, 0x89, 0xD9]); // mov rcx, rbx
                    ok &= emit_bytes(scratch, &[0x48, 0xD3, 0xE0]); // shl rax, cl
                    ok &= emit_bytes(scratch, &[0x59]);             // pop rcx
                }
            },
            BinOp::Sar => match st.rhs {
                Operand::Imm(sh) => {
                    let s = (sh as u8) & 63;
                    ok &= emit_bytes(scratch, &[0x48, 0xC1, 0xF8, s]); // sar rax, imm8
                }
                Operand::Var(_) => {
                    ok &= emit_load_rbx(scratch, st.rhs);
                    ok &= emit_bytes(scratch, &[0x51]);             // push rcx
                    ok &= emit_bytes(scratch, &[0x48, 0x89, 0xD9]); // mov rcx, rbx
                    ok &= emit_bytes(scratch, &[0x48, 0xD3, 0xF8]); // sar rax, cl
                    ok &= emit_bytes(scratch, &[0x59]);             // pop rcx
                }
            },
            BinOp::Max => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x39, 0xD8]);       // cmp rax, rbx
                ok &= emit_bytes(scratch, &[0x48, 0x0F, 0x4C, 0xC3]); // cmovl rax, rbx
            }
            BinOp::Min => {
                ok &= emit_load_rbx(scratch, st.rhs);
                ok &= emit_bytes(scratch, &[0x48, 0x39, 0xD8]);       // cmp rax, rbx
                ok &= emit_bytes(scratch, &[0x48, 0x0F, 0x4F, 0xC3]); // cmovg rax, rbx
            }
        }
        ok &= emit_store_dst_from_rax(scratch, st.dst);
        si += 1;
    }

    // Store unit results back into `Dom 3` `U_RW` data page + accumulate scalar in `r11`
    ok &= emit_store_r8_rcx8_disp(scratch, VarId::Out, OFF_OUT);
    ok &= emit_store_r8_rcx8_disp(scratch, VarId::Px, OFF_PX);
    ok &= emit_store_r8_rcx8_disp(scratch, VarId::Hp, OFF_HP);
    ok &= emit_bytes(scratch, &[0x49, 0x01, 0xD3]);                 // add r11, rdx
    ok &= emit_bytes(scratch, &[0x48, 0xFF, 0xC1]);                 // inc rcx
    ok &= emit_bytes(scratch, &[0x48, 0x83, 0xF9, n_units as u8]);  // cmp rcx, N
    let jl_pos = scratch.code_len;
    let rel32 = (loop_start as i32).wrapping_sub((jl_pos + 6) as i32).to_le_bytes();
    ok &= emit_bytes(scratch, &[0x0F, 0x8C, rel32[0], rel32[1], rel32[2], rel32[3]]); // jl loop_start

    // Ring-3 Epilogue: return `scalar` (`r11`) in `RDI`, `RAX = 0`, trap `int 0x80`!
    ok &= emit_bytes(scratch, &[0x4C, 0x89, 0xDF]); // mov rdi, r11
    ok &= emit_bytes(scratch, &[0x31, 0xC0]);       // xor eax, eax
    ok &= emit_bytes(scratch, &[0xCD, 0x80]);       // int 0x80 (CPL=3, CS=0x33!)
    ok &= emit_bytes(scratch, &[0x0F, 0x0B]);       // ud2

    if !ok {
        return Err(R3CompileErr { line: 1, msg: b"code exceeds 1024 B limit" });
    }
    Ok(())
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

/// Compiles `edit` to native x86-64, stages into Ring-3 `Dom 3` (`U_RX` + `W^X` audited PML4),
/// runs real hardware `CPL=3` execution exiting via `int 0x80`, and hashes `out[0..N]` with
/// Verus FIPS 180-4 SHA-256.
#[inline(never)]
pub fn compile_and_run_dom3(
    rt: &ProdRuntime,
    edit: &EditBuf,
    scratch: &mut JitScratch,
) -> Result<R3RunReceipt, R3CompileErr> {
    let tsc_hz = rt.timer_report().tsc_hz;

    let t0 = rdtsc_serialized().raw();
    let n_units = parse_program(edit, scratch)?;
    emit_x86_kernel(scratch, n_units)?;
    let t1 = rdtsc_serialized().raw();

    // Stage freshly compiled code into Ring-3 `Dom 3` (zeroes frames, audits PML4 W^X + XSAVE!)
    let mut regs = match rt.stage_prod_domain(3, &scratch.code[..scratch.code_len], false) {
        Some(r) => r,
        None => return Err(R3CompileErr { line: 1, msg: b"Dom 3 W^X stage failed" }),
    };

    // Seed input columns into `Dom 3`'s `U_RW` data frame (slot 2 = `PROD_DATA_VA`, R8)
    let mut i = 0usize;
    while i < n_units {
        let off = i * 8;
        let px = (i as u64) * 4;
        let vx = 2 + ((i as u64) & 3);
        let hp = 100u64;
        let py = (i as u64) * 2;
        let vy = 1u64;
        if !rt.write_prod_frame_u64(3, 2, (OFF_PX as usize) + off, px)
            || !rt.write_prod_frame_u64(3, 2, (OFF_VX as usize) + off, vx)
            || !rt.write_prod_frame_u64(3, 2, (OFF_HP as usize) + off, hp)
            || !rt.write_prod_frame_u64(3, 2, (OFF_PY as usize) + off, py)
            || !rt.write_prod_frame_u64(3, 2, (OFF_VY as usize) + off, vy)
        {
            return Err(R3CompileErr { line: 1, msg: b"Dom 3 data seed failed" });
        }
        i += 1;
    }

    // Execute REAL Hardware Ring-3 (`CPL=3, CS=0x33`, own `CR3`, `IBPB`, `VERW`) -> `int 0x80`!
    let t2 = rdtsc_serialized().raw();
    rt.run_prod_domain(&mut regs);
    let t3 = rdtsc_serialized().raw();

    if regs.trap_vec() != VEC_SYSCALL {
        return Err(R3CompileErr { line: 1, msg: b"Ring-3 domain trapped fault" });
    }

    let scalar = regs.rdi() as i64;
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
