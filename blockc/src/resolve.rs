//! Layer 3 Semantic Resolution, constant folding, signed/unsigned type inference,
//! capability containment, single-name `update`/`prev` shadow-slot allocation,
//! beat-order verification (`E0225`), and multi-beat carry soundness analysis.
//!
//! Pure and deterministic — never evaluates user runtime expressions.

use std::collections::{HashMap, HashSet};

use block_ir::{MAX_COLS, MAX_NODES};

use crate::ast::{
    BeatDecl, BinOp, BlockDecl, ColType, ConstDecl, Expr, ExprKind, ProgramAst, SchemaDecl,
    TopItem, UnaryOp,
};
use crate::span::{Diagnostic, Span};

#[derive(Copy, Clone, Debug, Default)]
pub struct CheckOptions {
    /// Reject blocks whose `declared_read_mask` includes unused input ports.
    pub strict_ports: bool,
    /// Reject beats that carry a column across beats (`read_before_write & written`) without `pre` in schema.
    pub strict_pre: bool,
}

#[derive(Clone, Debug)]
pub struct ResolvedScalar {
    pub agg: crate::ast::BeatScalarAgg,
    pub lets: Vec<ResolvedLet>,
    pub expr: ResolvedExpr,
}

#[derive(Clone, Debug)]
pub struct ResolvedSchema {
    pub name: String,
    pub is_table: bool,
    pub col_names: [Option<String>; MAX_COLS],
    pub col_types: [ColType; MAX_COLS],
    pub name_to_col: HashMap<String, u8>,
    /// For each physical slot `s`, `Some(logical_col)` if `s` is an auto-allocated `update` shadow buffer.
    pub shadow_of: [Option<u8>; MAX_COLS],
    /// For each logical column `c`, `Some(shadow_slot)` if `c` is updated in-place via `update`.
    pub logical_to_shadow: [Option<u8>; MAX_COLS],
    pub exported_mask: u8,
    pub pre_mask: u8,
}

impl ResolvedSchema {
    pub fn is_shadow_slot(&self, slot: usize) -> bool {
        slot < MAX_COLS && self.shadow_of[slot].is_some()
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ShiftKind {
    Shl,
    Shr,
    Sar,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BuiltinKind {
    Select,
    Slt,
    Sgt,
    Sle,
    Sge,
    Min,
    Max,
    Smin,
    Smax,
    Abs,
    Clamp,
    Sclamp,
    Q16Mul,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum ExprTy {
    Untyped,
    U64,
    I64,
    Q16,
}

impl ExprTy {
    fn from_col(c: ColType) -> Self {
        match c {
            ColType::U64 => ExprTy::U64,
            ColType::I64 => ExprTy::I64,
            ColType::Q16 => ExprTy::Q16,
        }
    }

    fn is_signed(self) -> bool {
        matches!(self, ExprTy::I64 | ExprTy::Q16)
    }

    fn is_q16(self) -> bool {
        matches!(self, ExprTy::Q16)
    }

    fn merge(self, other: Self) -> Self {
        if self.is_q16() || other.is_q16() {
            ExprTy::Q16
        } else if self.is_signed() || other.is_signed() {
            ExprTy::I64
        } else if matches!(self, ExprTy::U64) || matches!(other, ExprTy::U64) {
            ExprTy::U64
        } else {
            ExprTy::Untyped
        }
    }
}

fn is_zero_literal(e: &ResolvedExpr) -> bool {
    matches!(e, ResolvedExpr::IntLit(0))
}

fn check_q16_pair_compat(
    op_label: &str,
    l: &ResolvedExpr,
    lt: ExprTy,
    r: &ResolvedExpr,
    rt: ExprTy,
    span: Span,
) -> Result<(), Diagnostic> {
    if lt.is_q16() && !rt.is_q16() && !is_zero_literal(r) {
        return Err(Diagnostic::error(
            "E0229",
            format!(
                "FixedPointTypeMismatch: cannot mix `q16` fixed-point with integer in `{op_label}`; write a decimal literal like `10.0` (or `0`)"
            ),
            span,
        ));
    }
    if rt.is_q16() && !lt.is_q16() && !is_zero_literal(l) {
        return Err(Diagnostic::error(
            "E0229",
            format!(
                "FixedPointTypeMismatch: cannot mix integer with `q16` fixed-point in `{op_label}`; write a decimal literal like `10.0` (or `0`)"
            ),
            span,
        ));
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub enum ResolvedExpr {
    IntLit(u64),
    ColRef(u8),
    /// v1 current-beat column read (remapped to shadow slot if updated earlier in beat).
    CurrColRef(u8),
    /// v1 previous-beat column read (always remapped to logical slot).
    PrevColRef(u8),
    LocalRef(usize),
    Unary {
        op: UnaryOp,
        expr: Box<ResolvedExpr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<ResolvedExpr>,
        rhs: Box<ResolvedExpr>,
    },
    ShiftImm {
        op: ShiftKind,
        expr: Box<ResolvedExpr>,
        imm: u8,
    },
    Builtin {
        kind: BuiltinKind,
        args: Vec<ResolvedExpr>,
    },
}

#[derive(Clone, Debug)]
pub struct ResolvedLet {
    #[allow(dead_code)]
    pub name: String,
    pub rhs: ResolvedExpr,
}

#[derive(Clone, Debug)]
pub struct ResolvedBlock {
    pub name: String,
    pub declared_read_mask: u8,
    /// Reads referenced anywhere in the resolved block (including dead `let` bindings).
    #[allow(dead_code)]
    pub used_read_mask: u8,
    /// Reads transitively reachable from `ret_expr` (used for `--strict-ports` and beat carry).
    pub live_read_mask: u8,
    pub write_col: u8,
    pub domain_id: u8,
    pub cap_mask: u8,
    pub has_explicit_cap: bool,
    pub budget: usize,
    pub lets: Vec<ResolvedLet>,
    pub ret_expr: ResolvedExpr,
    pub span: Span,
    // v1 metadata for beat-level scheduling & single-name `update`/`prev` lowering
    pub is_v1: bool,
    pub v1_is_update: bool,
    pub v1_logical_write_col: u8,
    pub v1_read_curr_mask: u8,
    pub v1_read_prev_mask: u8,
}

#[derive(Clone, Debug)]
pub struct ResolvedBeat {
    pub name: String,
    pub scalar_export_name: Option<String>,
    pub scalar_export_span: Option<Span>,
    pub scalar_body: Option<ResolvedScalar>,
    pub step_block_indices: Vec<usize>,
    /// Concrete per-step resolved blocks (including verified `__commit_*` steps) for beats using v1 blocks.
    pub v1_steps: Option<Vec<ResolvedBlock>>,
    pub rbw_mask: u8,
    pub written_mask: u8,
    pub carry_mask: u8,
    pub effective_pre_mask: u8,
    pub exported_mask: u8,
}

#[derive(Clone, Debug)]
pub struct ResolvedProgram {
    pub schema: ResolvedSchema,
    pub blocks: Vec<ResolvedBlock>,
    pub beats: Vec<ResolvedBeat>,
    pub warnings: Vec<Diagnostic>,
}

#[derive(Copy, Clone, Debug)]
enum Binding {
    Col(u8, ColType),
    Local(usize, ExprTy),
    Const(u64, ExprTy),
}

pub fn resolve_program(
    ast: &ProgramAst,
    opts: CheckOptions,
) -> Result<ResolvedProgram, Diagnostic> {
    // Scalar beats have no legacy physical representation. Keep their logical
    // columns intact until lower_program reports E0304 or run-v1 assigns regions.
    let scalar = ast.items.iter().any(|item| matches!(item, TopItem::Beat(b) if b.scalar_export.is_some()));
    resolve_program_inner(ast, opts, scalar)
}

pub fn resolve_source_v1(ast: &ProgramAst) -> Result<ResolvedProgram, Diagnostic> {
    resolve_program_inner(ast, CheckOptions::default(), true)
}

fn resolve_program_inner(
    ast: &ProgramAst, opts: CheckOptions, logical: bool,
) -> Result<ResolvedProgram, Diagnostic> {
    let mut const_decls: Vec<&ConstDecl> = Vec::new();
    let mut schemas: Vec<&SchemaDecl> = Vec::new();
    let mut block_decls: Vec<&BlockDecl> = Vec::new();
    let mut beat_decls: Vec<&BeatDecl> = Vec::new();

    for item in &ast.items {
        match item {
            TopItem::Const(c) => const_decls.push(c),
            TopItem::Schema(s) => schemas.push(s),
            TopItem::Block(b) => block_decls.push(b),
            TopItem::Beat(bt) => beat_decls.push(bt),
        }
    }

    let consts = resolve_consts(&const_decls, logical)?;

    if schemas.is_empty() {
        return Err(Diagnostic::error(
            "E0201",
            "program must declare exactly one `table` or `schema` block",
            Span::new(0, 0),
        ));
    }
    if schemas.len() > 1 {
        return Err(Diagnostic::error(
            "E0201",
            "multiple `table`/`schema` declarations are not allowed in a single `.block` unit",
            schemas[1].span,
        ));
    }

    let mut schema = resolve_schema(schemas[0])?;

    // Check const names do not collide with schema columns
    for c in &const_decls {
        if schema.name_to_col.contains_key(&c.name) {
            return Err(Diagnostic::error(
                "E0227",
                format!(
                    "constant `{}` collides with column `{}` in `{}`",
                    c.name, c.name, schema.name
                ),
                c.name_span,
            ));
        }
    }

    // Allocate shadow physical slots for any logical columns updated via v1 `update`
    // or written by a plain v1 `write` before a `read prev(...)` in any named beat.
    if !logical {
        allocate_v1_shadow_slots(&mut schema, &block_decls, &beat_decls)?;
    }

    let mut warnings = Vec::new();

    let mut blocks = Vec::with_capacity(block_decls.len());
    let mut block_index: HashMap<String, usize> = HashMap::new();
    for b in block_decls {
        if block_index.contains_key(&b.name) {
            return Err(Diagnostic::error(
                "E0206",
                format!("duplicate block name `{}`", b.name),
                b.name_span,
            ));
        }
        let rb = if b.v1.is_some() {
            resolve_v1_block(b, &schema, &consts, opts, &mut warnings, logical)?
        } else {
            resolve_block(b, &schema, &consts, opts, &mut warnings)?
        };
        block_index.insert(b.name.clone(), blocks.len());
        blocks.push(rb);
    }

    let mut beats = Vec::with_capacity(beat_decls.len());
    let mut beat_names: HashSet<String> = HashSet::new();
    for bt in beat_decls {
        if !beat_names.insert(bt.name.clone()) {
            return Err(Diagnostic::error(
                "E0217",
                format!("duplicate beat name `{}`", bt.name),
                bt.name_span,
            ));
        }
        let rbt = resolve_beat(bt, &schema, &blocks, &block_index, &consts, opts, &mut warnings, logical)?;
        beats.push(rbt);
    }

    // Time-sensitive v1 blocks (`update` or `read prev(...)`) require a named `beat`
    // so shadow commits and beat-start snapshots have well-defined boundaries.
    if beats.is_empty() {
        if let Some(b) = blocks
            .iter()
            .find(|b| b.is_v1 && (b.v1_is_update || b.v1_read_prev_mask != 0))
        {
            return Err(Diagnostic::error(
                "E0231",
                format!(
                    "MissingBeatForTemporalBlock: block `{}` uses `update` or `prev(...)`, which requires a `beat` declaration",
                    b.name
                ),
                b.span,
            ));
        }
    }

    // Finalize standalone block expressions (CurrColRef/PrevColRef -> concrete ColRef)
    for b in &mut blocks {
        if b.is_v1 && !logical {
            finalize_standalone_v1_block(b);
        }
    }

    Ok(ResolvedProgram {
        schema,
        blocks,
        beats,
        warnings,
    })
}

fn resolve_consts(decls: &[&ConstDecl], wide: bool) -> Result<HashMap<String, (u64, ExprTy)>, Diagnostic> {
    let mut consts: HashMap<String, (u64, ExprTy)> = HashMap::new();
    for c in decls {
        if consts.contains_key(&c.name) {
            return Err(Diagnostic::error(
                "E0227",
                format!("duplicate constant `{}`", c.name),
                c.name_span,
            ));
        }
        let val = eval_const_expr(&c.expr, &consts, wide)?;
        consts.insert(c.name.clone(), val);
    }
    Ok(consts)
}

fn eval_const_expr(
    expr: &Expr,
    consts: &HashMap<String, (u64, ExprTy)>,
    wide: bool,
) -> Result<(u64, ExprTy), Diagnostic> {
    match &expr.kind {
        ExprKind::IntLit(v) => Ok((*v, ExprTy::Untyped)),
        ExprKind::FixedLit(v) => Ok((*v, ExprTy::Q16)),
        ExprKind::Ident(name) => consts.get(name).copied().ok_or_else(|| {
            Diagnostic::error(
                "E0227",
                format!("unknown constant `{name}` in `const` initializer"),
                expr.span,
            )
        }),
        ExprKind::Unary { op, expr: inner } => {
            let (v, ty) = eval_const_expr(inner, consts, wide)?;
            match op {
                UnaryOp::Neg => Ok((
                    0u64.wrapping_sub(v),
                    if ty.is_q16() { ExprTy::Q16 } else { ExprTy::I64 },
                )),
                UnaryOp::BitNot => Ok((v ^ u64::MAX, ty)),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (a, ta) = eval_const_expr(lhs, consts, wide)?;
            let (b, tb) = eval_const_expr(rhs, consts, wide)?;
            let tm = ta.merge(tb);
            let res = match op {
                BinOp::Add => {
                    if (ta.is_q16() && !tb.is_q16() && b != 0) || (tb.is_q16() && !ta.is_q16() && a != 0) {
                        return Err(Diagnostic::error(
                            "E0229",
                            "FixedPointTypeMismatch: cannot mix `q16` and integer in `const` `+`; write a decimal literal like `1.0`",
                            expr.span,
                        ));
                    }
                    (a.wrapping_add(b), tm)
                }
                BinOp::Sub => {
                    if (ta.is_q16() && !tb.is_q16() && b != 0) || (tb.is_q16() && !ta.is_q16() && a != 0) {
                        return Err(Diagnostic::error(
                            "E0229",
                            "FixedPointTypeMismatch: cannot mix `q16` and integer in `const` `-`; write a decimal literal like `1.0`",
                            expr.span,
                        ));
                    }
                    (a.wrapping_sub(b), tm)
                }
                BinOp::Mul => {
                    if ta.is_q16() && tb.is_q16() {
                        let wide_res = block_ir_v1::total_q16_mul_wide(a as i64, b as i64);
                        if !wide {
                            let narrow = (a as i64).wrapping_mul(b as i64) >> 16;
                            if narrow != wide_res {
                                return Err(Diagnostic::error(
                                    "E0232",
                                    format!("legacy v0 narrow q16 constant product ({narrow}) differs from IR v1 Q16MulWide ({wide_res}). Use `blockc run-v1`"),
                                    expr.span,
                                ));
                            }
                        }
                        (wide_res as u64, ExprTy::Q16)
                    } else {
                        (a.wrapping_mul(b), tm)
                    }
                }
                BinOp::Xor => (a ^ b, tm),
                BinOp::And => (a & b, tm),
                BinOp::Or => (a | b, tm),
                BinOp::Shl => {
                    if b >= 64 {
                        return Err(Diagnostic::error(
                            "E0216",
                            format!("InvalidShiftImm: const shift amount `{b}` must be in 0..64"),
                            rhs.span,
                        ));
                    }
                    (a.wrapping_shl(b as u32), ta)
                }
                BinOp::Shr => {
                    if b >= 64 {
                        return Err(Diagnostic::error(
                            "E0216",
                            format!("InvalidShiftImm: const shift amount `{b}` must be in 0..64"),
                            rhs.span,
                        ));
                    }
                    (a.wrapping_shr(b as u32), ExprTy::U64)
                }
                BinOp::Sar => {
                    if b >= 64 {
                        return Err(Diagnostic::error(
                            "E0216",
                            format!("InvalidShiftImm: const shift amount `{b}` must be in 0..64"),
                            rhs.span,
                        ));
                    }
                    (((a as i64) >> (b as u32)) as u64, ExprTy::I64)
                }
                _ => {
                    return Err(Diagnostic::error(
                        "E0227",
                        "unsupported operator in `const` initializer",
                        expr.span,
                    ));
                }
            };
            if wide && matches!(op, BinOp::Shl | BinOp::Shr | BinOp::Sar) {
                return Err(Diagnostic::error("E0402", "Ring-3 v1 does not support shifts", expr.span));
            }
            Ok(res)
        }
        ExprKind::Call { name, args } if wide && name == "q16_mul" && args.len() == 2 => {
            let (a, ta) = eval_const_expr(&args[0], consts, wide)?;
            let (b, tb) = eval_const_expr(&args[1], consts, wide)?;
            let ty = if ta.merge(tb).is_q16() { ExprTy::Q16 } else { ExprTy::I64 };
            Ok((block_ir_v1::total_q16_mul_wide(a as i64, b as i64) as u64, ty))
        }
        _ => Err(Diagnostic::error(
            "E0227",
            "`const` initializer must be a compile-time constant expression",
            expr.span,
        )),
    }
}

fn resolve_schema(decl: &SchemaDecl) -> Result<ResolvedSchema, Diagnostic> {
    if decl.fields.len() > MAX_COLS {
        return Err(Diagnostic::error(
            "E0202",
            format!(
                "{} `{}` declares {} columns, exceeding MAX_COLS ({MAX_COLS})",
                if decl.is_table { "table" } else { "schema" },
                decl.name,
                decl.fields.len()
            ),
            decl.fields[MAX_COLS].span,
        ));
    }

    let mut col_names: [Option<String>; MAX_COLS] = Default::default();
    let mut col_types = [ColType::U64; MAX_COLS];
    let mut name_to_col: HashMap<String, u8> = HashMap::new();
    let mut used_slots = [false; MAX_COLS];
    let mut exported_mask = 0u8;
    let mut pre_mask = 0u8;

    let mut seen_names: HashSet<&str> = HashSet::with_capacity(decl.fields.len());
    for f in &decl.fields {
        if !seen_names.insert(f.name.as_str()) {
            return Err(Diagnostic::error(
                "E0203",
                format!("duplicate column `{}` in `{}`", f.name, decl.name),
                f.name_span,
            ));
        }
    }

    for f in &decl.fields {
        if let Some((slot_val, slot_span)) = f.slot {
            if slot_val >= MAX_COLS as u64 {
                return Err(Diagnostic::error(
                    "E0204",
                    format!(
                        "slot index `{slot_val}` out of bounds (must be 0..={})",
                        MAX_COLS - 1
                    ),
                    slot_span,
                ));
            }
            let idx = slot_val as usize;
            if used_slots[idx] {
                return Err(Diagnostic::error(
                    "E0205",
                    format!("duplicate slot index `@{idx}` in `{}`", decl.name),
                    slot_span,
                ));
            }
            used_slots[idx] = true;
            col_names[idx] = Some(f.name.clone());
            col_types[idx] = f.col_type;
            name_to_col.insert(f.name.clone(), idx as u8);
            if f.is_export {
                exported_mask |= 1u8 << (idx as u8);
            }
            if f.is_pre {
                pre_mask |= 1u8 << (idx as u8);
            }
        }
    }

    for f in &decl.fields {
        if f.slot.is_none() {
            let idx = (0..MAX_COLS)
                .find(|&s| !used_slots[s])
                .expect("fields.len() <= MAX_COLS guarantees a free slot");
            used_slots[idx] = true;
            col_names[idx] = Some(f.name.clone());
            col_types[idx] = f.col_type;
            name_to_col.insert(f.name.clone(), idx as u8);
            if f.is_export {
                exported_mask |= 1u8 << (idx as u8);
            }
            if f.is_pre {
                pre_mask |= 1u8 << (idx as u8);
            }
        }
    }

    Ok(ResolvedSchema {
        name: decl.name.clone(),
        is_table: decl.is_table,
        col_names,
        col_types,
        name_to_col,
        shadow_of: [None; MAX_COLS],
        logical_to_shadow: [None; MAX_COLS],
        exported_mask,
        pre_mask,
    })
}

enum ShadowReason {
    Update,
    ProtectedPlainWrite(String),
}

fn allocate_v1_shadow_slots(
    schema: &mut ResolvedSchema,
    blocks: &[&BlockDecl],
    beats: &[&BeatDecl],
) -> Result<(), Diagnostic> {
    let mut shadow_reqs: Vec<(u8, Span, ShadowReason)> = Vec::new();
    let mut seen = 0u8;

    for b in blocks {
        if let Some(v1) = &b.v1 {
            if v1.table_name != schema.name {
                continue;
            }
            if v1.is_update {
                if let Some(&cid) = schema.name_to_col.get(&b.out_port.0) {
                    let bit = 1u8 << cid;
                    if (seen & bit) == 0 {
                        seen |= bit;
                        shadow_reqs.push((cid, b.out_port.1, ShadowReason::Update));
                    }
                }
            }
        }
    }

    // Pre-scan named beats in declaration order to find plain v1 `write` columns that are
    // later read via `prev(...)` in the same beat; allocate shadows BEFORE resolving `cap`.
    let mut block_map: HashMap<&str, &BlockDecl> = HashMap::new();
    for b in blocks {
        block_map.entry(b.name.as_str()).or_insert(*b);
    }
    for bt in beats {
        let mut plain_seen = 0u8;
        let mut plain_span: [Option<Span>; MAX_COLS] = [None; MAX_COLS];
        for (bname, step_span) in &bt.steps {
            let Some(&b) = block_map.get(bname.as_str()) else {
                continue;
            };
            let Some(v1) = &b.v1 else {
                continue;
            };
            if v1.table_name != schema.name {
                continue;
            }
            let mut step_prev = 0u8;
            for (cname, _) in &v1.read_prev {
                if let Some(&cid) = schema.name_to_col.get(cname) {
                    step_prev |= 1u8 << cid;
                }
            }
            if v1.is_update {
                if let Some(&cid) = schema.name_to_col.get(&b.out_port.0) {
                    step_prev |= 1u8 << cid;
                }
            }
            let newly_protected = plain_seen & step_prev;
            if newly_protected != 0 {
                for c in 0..MAX_COLS {
                    let bit = 1u8 << (c as u8);
                    if (newly_protected & bit) != 0 && (seen & bit) == 0 {
                        seen |= bit;
                        shadow_reqs.push((
                            c as u8,
                            plain_span[c].unwrap_or(*step_span),
                            ShadowReason::ProtectedPlainWrite(bt.name.clone()),
                        ));
                    }
                }
            }
            if !v1.is_update {
                if let Some(&cid) = schema.name_to_col.get(&b.out_port.0) {
                    let bit = 1u8 << cid;
                    plain_seen |= bit;
                    if plain_span[cid as usize].is_none() {
                        plain_span[cid as usize] = Some(*step_span);
                    }
                }
            }
        }
    }

    // Deterministic ascending logical-slot order for shadow assignment
    shadow_reqs.sort_by_key(|(cid, _, _)| *cid);

    for (cid, sp, reason) in shadow_reqs {
        let free = (0..MAX_COLS).find(|&s| schema.col_names[s].is_none());
        let Some(shadow_idx) = free else {
            let cname = schema.col_names[cid as usize]
                .as_deref()
                .unwrap_or("col");
            let msg = match reason {
                ShadowReason::Update => format!(
                    "PhysicalSlotOverflow: double-buffering `update {cname}` in `{}` requires more than MAX_COLS ({MAX_COLS}) physical slots",
                    schema.name
                ),
                ShadowReason::ProtectedPlainWrite(beat_name) => format!(
                    "PhysicalSlotOverflow: staging plain `write {cname}` before `read prev({cname})` in beat `{beat_name}` of `{}` requires a shadow slot exceeding MAX_COLS ({MAX_COLS})",
                    schema.name
                ),
            };
            return Err(Diagnostic::error("E0226", msg, sp));
        };
        let cname = schema.col_names[cid as usize]
            .clone()
            .unwrap_or_else(|| format!("col{cid}"));
        schema.col_names[shadow_idx] = Some(format!("__next_{cname}"));
        schema.col_types[shadow_idx] = schema.col_types[cid as usize];
        schema.shadow_of[shadow_idx] = Some(cid);
        schema.logical_to_shadow[cid as usize] = Some(shadow_idx as u8);
        if matches!(reason, ShadowReason::Update) {
            schema.pre_mask |= 1u8 << cid;
        }
    }

    Ok(())
}

fn resolve_block(
    decl: &BlockDecl,
    schema: &ResolvedSchema,
    consts: &HashMap<String, (u64, ExprTy)>,
    opts: CheckOptions,
    warnings: &mut Vec<Diagnostic>,
) -> Result<ResolvedBlock, Diagnostic> {

    let mut declared_read_mask = 0u8;
    for (col_name, sp) in &decl.in_ports {
        let Some(&col_id) = schema.name_to_col.get(col_name) else {
            return Err(Diagnostic::error(
                "E0207",
                format!("unknown input column `{col_name}` in schema `{}`", schema.name),
                *sp,
            ));
        };
        let bit = 1u8 << col_id;
        if (declared_read_mask & bit) != 0 {
            return Err(Diagnostic::error(
                "E0208",
                format!("duplicate input port `{col_name}` on block `{}`", decl.name),
                *sp,
            ));
        }
        declared_read_mask |= bit;
    }

    let Some(&write_col) = schema.name_to_col.get(&decl.out_port.0) else {
        return Err(Diagnostic::error(
            "E0207",
            format!(
                "unknown output column `{}` in schema `{}`",
                decl.out_port.0, schema.name
            ),
            decl.out_port.1,
        ));
    };
    let write_bit = 1u8 << write_col;

    if (declared_read_mask & write_bit) != 0 {
        return Err(Diagnostic::error(
            "E0211",
            format!(
                "ReadWriteOverlap: block `{}` cannot both read and write column `{}`",
                decl.name, decl.out_port.0
            ),
            decl.out_port.1,
        ));
    }

    let (domain_id, budget, cap_mask, has_explicit_cap) =
        resolve_block_clauses(decl, schema, declared_read_mask, write_bit)?;

    let mut env: HashMap<String, Binding> = HashMap::new();
    for (cname, &cid) in &schema.name_to_col {
        env.insert(cname.clone(), Binding::Col(cid, schema.col_types[cid as usize]));
    }
    for (k, &(v, ty)) in consts {
        env.insert(k.clone(), Binding::Const(v, ty));
    }

    let mut used_read_mask = 0u8;
    let mut resolved_lets = Vec::with_capacity(decl.lets.len());
    for stmt in &decl.lets {
        let (rhs, rhs_ty) = resolve_expr_v0(
            &stmt.rhs,
            &env,
            declared_read_mask,
            &decl.name,
            &mut used_read_mask,
        )?;
        if env.contains_key(&stmt.name) {
            return Err(Diagnostic::error(
                "E0214",
                format!(
                    "DuplicateBinding: `{}` is already defined in block `{}` or its schema",
                    stmt.name, decl.name
                ),
                stmt.name_span,
            ));
        }
        let local_id = resolved_lets.len();
        env.insert(stmt.name.clone(), Binding::Local(local_id, rhs_ty));
        resolved_lets.push(ResolvedLet {
            name: stmt.name.clone(),
            rhs,
        });
    }

    let (ret_expr, _) = resolve_expr_v0(
        &decl.ret_expr,
        &env,
        declared_read_mask,
        &decl.name,
        &mut used_read_mask,
    )?;

    let live_read_mask = compute_live_read_mask(&resolved_lets, &ret_expr);

    if live_read_mask != declared_read_mask {
        let unused = declared_read_mask & !live_read_mask;
        let msg = format!(
            "block `{}` declares unused input port(s) (mask {unused:#04x})",
            decl.name
        );
        if opts.strict_ports {
            return Err(Diagnostic::error("E0220", msg, decl.name_span));
        }
        warnings.push(Diagnostic::warning("W0201", msg, decl.name_span));
    }

    Ok(ResolvedBlock {
        name: decl.name.clone(),
        declared_read_mask,
        used_read_mask,
        live_read_mask,
        write_col,
        domain_id,
        cap_mask,
        has_explicit_cap,
        budget,
        lets: resolved_lets,
        ret_expr,
        span: decl.span,
        is_v1: false,
        v1_is_update: false,
        v1_logical_write_col: write_col,
        v1_read_curr_mask: 0,
        v1_read_prev_mask: 0,
    })
}

fn resolve_v1_block(
    decl: &BlockDecl,
    schema: &ResolvedSchema,
    consts: &HashMap<String, (u64, ExprTy)>,
    opts: CheckOptions,
    warnings: &mut Vec<Diagnostic>,
    logical: bool,
) -> Result<ResolvedBlock, Diagnostic> {
    let v1 = decl.v1.as_ref().expect("v1 metadata");

    if v1.table_name != schema.name {
        return Err(Diagnostic::error(
            if logical { "E0222" } else { "E0224" },
            format!(
                "block `{}` iterates over unknown table `{}` (declared table is `{}`)",
                decl.name, v1.table_name, schema.name
            ),
            v1.table_span,
        ));
    }

    let Some(&logical_write_col) = schema.name_to_col.get(&decl.out_port.0) else {
        return Err(Diagnostic::error(
            "E0207",
            format!(
                "unknown target column `{}` in table `{}`",
                decl.out_port.0, schema.name
            ),
            decl.out_port.1,
        ));
    };

    let mut read_curr_mask = 0u8;
    let mut read_prev_mask = 0u8;

    for (cname, sp) in &v1.read_curr {
        let Some(&cid) = schema.name_to_col.get(cname) else {
            return Err(Diagnostic::error(
                "E0207",
                format!("unknown column `{cname}` in table `{}`", schema.name),
                *sp,
            ));
        };
        let bit = 1u8 << cid;
        if ((read_curr_mask | read_prev_mask) & bit) != 0 {
            return Err(Diagnostic::error(
                "E0208",
                format!("duplicate `read` declaration for `{}.{cname}` on block `{}`", v1.row_name, decl.name),
                *sp,
            ));
        }
        if cid == logical_write_col {
            if v1.is_update {
                return Err(Diagnostic::error(
                    "E0208",
                    format!(
                        "`update {}.{cname}` already includes reading the previous value; remove duplicate `read`",
                        v1.row_name
                    ),
                    *sp,
                ));
            }
            return Err(Diagnostic::error(
                "E0211",
                format!(
                    "ReadWriteOverlap: block `{}` cannot both `read` and `write` `{}.{cname}`; use `update {}.{cname}` instead",
                    decl.name, v1.row_name, v1.row_name
                ),
                *sp,
            ));
        }
        read_curr_mask |= bit;
    }

    for (cname, sp) in &v1.read_prev {
        let Some(&cid) = schema.name_to_col.get(cname) else {
            return Err(Diagnostic::error(
                "E0207",
                format!("unknown column `{cname}` in table `{}`", schema.name),
                *sp,
            ));
        };
        let bit = 1u8 << cid;
        if ((read_curr_mask | read_prev_mask) & bit) != 0 {
            return Err(Diagnostic::error(
                "E0208",
                format!("duplicate `read prev` declaration for `{}.{cname}` on block `{}`", v1.row_name, decl.name),
                *sp,
            ));
        }
        if cid == logical_write_col {
            if v1.is_update {
                return Err(Diagnostic::error(
                    "E0208",
                    format!(
                        "`update {}.{cname}` already reads `prev({}.{cname})`; remove duplicate `read prev`",
                        v1.row_name, v1.row_name
                    ),
                    *sp,
                ));
            }
            return Err(Diagnostic::error(
                "E0211",
                format!(
                    "ReadWriteOverlap: block `{}` cannot both `read prev` and `write` `{}.{cname}`; use `update {}.{cname}` instead",
                    decl.name, v1.row_name, v1.row_name
                ),
                *sp,
            ));
        }
        read_prev_mask |= bit;
    }

    if v1.is_update {
        read_prev_mask |= 1u8 << logical_write_col;
    }

    let physical_write_col = if v1.is_update && !logical {
        schema.logical_to_shadow[logical_write_col as usize]
            .expect("update column must have allocated shadow slot")
    } else {
        logical_write_col
    };

    let logical_declared_reads = read_curr_mask | read_prev_mask;
    let write_bit = 1u8 << physical_write_col;

    // Resolve optional domain / budget / cap clauses
    let (domain_id, budget, cap_mask, has_explicit_cap) =
        resolve_block_clauses(decl, schema, logical_declared_reads, write_bit)?;

    // Lexical environment for v1 blocks: constants + locals (columns MUST use `<row>.<col>`!)
    let mut env: HashMap<String, Binding> = HashMap::new();
    for (k, &(v, ty)) in consts {
        env.insert(k.clone(), Binding::Const(v, ty));
    }

    let mut used_logical_reads = 0u8;
    let mut resolved_lets = Vec::with_capacity(decl.lets.len());
    for stmt in &decl.lets {
        let (rhs, rhs_ty) = resolve_expr_v1(
            &stmt.rhs,
            &env,
            schema,
            &v1.row_name,
            read_curr_mask,
            read_prev_mask,
            &decl.name,
            &mut used_logical_reads,
        )?;
        if env.contains_key(&stmt.name) {
            return Err(Diagnostic::error(
                "E0214",
                format!(
                    "DuplicateBinding: `{}` is already defined in block `{}`",
                    stmt.name, decl.name
                ),
                stmt.name_span,
            ));
        }
        let local_id = resolved_lets.len();
        env.insert(stmt.name.clone(), Binding::Local(local_id, rhs_ty));
        resolved_lets.push(ResolvedLet {
            name: stmt.name.clone(),
            rhs,
        });
    }

    let (ret_expr, ret_ty) = resolve_expr_v1(
        &decl.ret_expr,
        &env,
        schema,
        &v1.row_name,
        read_curr_mask,
        read_prev_mask,
        &decl.name,
        &mut used_logical_reads,
    )?;
    let out_col_ty = schema.col_types[logical_write_col as usize];
    if logical && !out_col_ty.is_q16() && ret_ty.is_q16() {
        return Err(Diagnostic::error("E0229", "cannot assign q16 to an integer column", decl.ret_expr.span));
    }
    if out_col_ty.is_q16() && !ret_ty.is_q16() && !is_zero_literal(&ret_expr) {
        return Err(Diagnostic::error(
            "E0229",
            format!(
                "FixedPointTypeMismatch: cannot assign non-`q16` integer to `q16` column `{}`; write a decimal literal like `10.0` (or `0`)",
                decl.out_port.0
            ),
            decl.ret_expr.span,
        ));
    }

    let live_logical_reads = compute_live_read_mask(&resolved_lets, &ret_expr);
    // An `update` column is allowed to overwrite without reading its old value (no false unused warning on `update`)
    let explicit_reads = read_curr_mask | (read_prev_mask & !(if v1.is_update { 1u8 << logical_write_col } else { 0 }));
    if (explicit_reads & !live_logical_reads) != 0 {
        let unused = explicit_reads & !live_logical_reads;
        let msg = format!(
            "block `{}` declares unused `read` column(s) (mask {unused:#04x})",
            decl.name
        );
        if opts.strict_ports {
            return Err(Diagnostic::error("E0220", msg, decl.name_span));
        }
        warnings.push(Diagnostic::warning("W0201", msg, decl.name_span));
    }

    Ok(ResolvedBlock {
        name: decl.name.clone(),
        declared_read_mask: logical_declared_reads,
        used_read_mask: used_logical_reads,
        live_read_mask: live_logical_reads,
        write_col: physical_write_col,
        domain_id,
        cap_mask,
        has_explicit_cap,
        budget,
        lets: resolved_lets,
        ret_expr,
        span: decl.span,
        is_v1: true,
        v1_is_update: v1.is_update,
        v1_logical_write_col: logical_write_col,
        v1_read_curr_mask: read_curr_mask,
        v1_read_prev_mask: read_prev_mask,
    })
}

fn resolve_block_clauses(
    decl: &BlockDecl,
    schema: &ResolvedSchema,
    declared_read_mask: u8,
    write_bit: u8,
) -> Result<(u8, usize, u8, bool), Diagnostic> {
    let domain_id = match decl.domain {
        Some((d, sp)) => {
            if d > u8::MAX as u64 {
                return Err(Diagnostic::error(
                    "E0209",
                    format!("domain id `{d}` exceeds u8 range (0..=255)"),
                    sp,
                ));
            }
            d as u8
        }
        None => 0u8,
    };

    let budget = match decl.budget {
        Some((b, sp)) => {
            if b == 0 || b > MAX_NODES as u64 {
                return Err(Diagnostic::error(
                    "E0210",
                    format!("budget `{b}` must be within 1..={MAX_NODES}"),
                    sp,
                ));
            }
            b as usize
        }
        None => MAX_NODES,
    };

    let (cap_mask, has_explicit_cap) = match &decl.cap {
        Some((caps, cap_span)) => {
            let mut m = 0u8;
            for (cname, sp) in caps {
                let Some(&cid) = schema.name_to_col.get(cname) else {
                    return Err(Diagnostic::error(
                        "E0207",
                        format!("unknown capability column `{cname}` in `{}`", schema.name),
                        *sp,
                    ));
                };
                let bit = 1u8 << cid;
                if (m & bit) != 0 {
                    return Err(Diagnostic::error(
                        "E0223",
                        format!("duplicate capability column `{cname}` in block `{}`", decl.name),
                        *sp,
                    ));
                }
                m |= bit;
                if let Some(shadow) = schema.logical_to_shadow[cid as usize] {
                    m |= 1u8 << shadow;
                }
            }
            let footprint = declared_read_mask | write_bit;
            if (footprint & !m) != 0 {
                return Err(Diagnostic::error(
                    "E0212",
                    format!(
                        "UnauthorizedFootprint: block `{}` footprint {footprint:#04x} exceeds cap mask {m:#04x}",
                        decl.name
                    ),
                    *cap_span,
                ));
            }
            (m, true)
        }
        None => (declared_read_mask | write_bit, false),
    };

    Ok((domain_id, budget, cap_mask, has_explicit_cap))
}

fn resolve_expr_v0(
    expr: &Expr,
    env: &HashMap<String, Binding>,
    declared_read_mask: u8,
    block_name: &str,
    used_read_mask: &mut u8,
) -> Result<(ResolvedExpr, ExprTy), Diagnostic> {
    match &expr.kind {
        ExprKind::IntLit(v) => Ok((ResolvedExpr::IntLit(*v), ExprTy::Untyped)),
        ExprKind::FixedLit(v) => Ok((ResolvedExpr::IntLit(*v), ExprTy::Q16)),
        ExprKind::Ident(name) => match env.get(name) {
            Some(Binding::Col(cid, cty)) => {
                let bit = 1u8 << *cid;
                if (declared_read_mask & bit) == 0 {
                    return Err(Diagnostic::error(
                        "E0215",
                        format!(
                            "UndeclaredColumnRead: column `{name}` (slot {cid}) is read in block `{block_name}` but not listed in `in (...)`"
                        ),
                        expr.span,
                    ));
                }
                *used_read_mask |= bit;
                Ok((ResolvedExpr::ColRef(*cid), ExprTy::from_col(*cty)))
            }
            Some(Binding::Local(id, ty)) => Ok((ResolvedExpr::LocalRef(*id), *ty)),
            Some(Binding::Const(v, ty)) => Ok((ResolvedExpr::IntLit(*v), *ty)),
            None => Err(Diagnostic::error(
                "E0213",
                format!("unknown identifier `{name}` in block `{block_name}`"),
                expr.span,
            )),
        },
        ExprKind::Field { row, col } => Err(Diagnostic::error(
            "E0213",
            format!("field syntax `{row}.{col}` requires a `for each {row} in <table>` block"),
            expr.span,
        )),
        ExprKind::Prev { row, col } => Err(Diagnostic::error(
            "E0213",
            format!("`prev({row}.{col})` requires a `for each {row} in <table>` block"),
            expr.span,
        )),
        ExprKind::Unary { op, expr: inner } => {
            let (r, ty) = resolve_expr_v0(inner, env, declared_read_mask, block_name, used_read_mask)?;
            let out_ty = match op {
                UnaryOp::Neg => if ty.is_q16() { ExprTy::Q16 } else { ExprTy::I64 },
                UnaryOp::BitNot => ty,
            };
            Ok((
                ResolvedExpr::Unary {
                    op: *op,
                    expr: Box::new(r),
                },
                out_ty,
            ))
        }
        ExprKind::Binary { op, lhs, rhs } => {
            resolve_binary(
                *op,
                lhs,
                rhs,
                expr.span,
                |e, u| resolve_expr_v0(e, env, declared_read_mask, block_name, u),
                used_read_mask,
            )
        }
        ExprKind::If {
            cond,
            then_expr,
            else_expr,
        } => {
            let (c, _) = resolve_expr_v0(cond, env, declared_read_mask, block_name, used_read_mask)?;
            let (t, tt) =
                resolve_expr_v0(then_expr, env, declared_read_mask, block_name, used_read_mask)?;
            let (e, et) =
                resolve_expr_v0(else_expr, env, declared_read_mask, block_name, used_read_mask)?;
            Ok((
                ResolvedExpr::Builtin {
                    kind: BuiltinKind::Select,
                    args: vec![c, t, e],
                },
                tt.merge(et),
            ))
        }
        ExprKind::Call { name, args } => {
            resolve_call(
                name,
                args,
                expr.span,
                block_name,
                false,
                |e, u| resolve_expr_v0(e, env, declared_read_mask, block_name, u),
                used_read_mask,
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_expr_v1(
    expr: &Expr,
    env: &HashMap<String, Binding>,
    schema: &ResolvedSchema,
    row_name: &str,
    read_curr_mask: u8,
    read_prev_mask: u8,
    block_name: &str,
    used_read_mask: &mut u8,
) -> Result<(ResolvedExpr, ExprTy), Diagnostic> {
    match &expr.kind {
        ExprKind::IntLit(v) => Ok((ResolvedExpr::IntLit(*v), ExprTy::Untyped)),
        ExprKind::FixedLit(v) => Ok((ResolvedExpr::IntLit(*v), ExprTy::Q16)),
        ExprKind::Ident(name) => match env.get(name) {
            Some(Binding::Local(id, ty)) => Ok((ResolvedExpr::LocalRef(*id), *ty)),
            Some(Binding::Const(v, ty)) => Ok((ResolvedExpr::IntLit(*v), *ty)),
            _ => {
                if schema.name_to_col.contains_key(name) {
                    Err(Diagnostic::error(
                        "E0213",
                        format!(
                            "column `{name}` must be referenced as `{row_name}.{name}` in block `{block_name}`"
                        ),
                        expr.span,
                    ))
                } else {
                    Err(Diagnostic::error(
                        "E0213",
                        format!("unknown identifier `{name}` in block `{block_name}`"),
                        expr.span,
                    ))
                }
            }
        },
        ExprKind::Field { row, col } => {
            if row != row_name {
                return Err(Diagnostic::error(
                    "E0224",
                    format!(
                        "unknown row binding `{row}` in block `{block_name}` (expected `{row_name}`)"
                    ),
                    expr.span,
                ));
            }
            let Some(&cid) = schema.name_to_col.get(col) else {
                return Err(Diagnostic::error(
                    "E0207",
                    format!("unknown column `{col}` in table `{}`", schema.name),
                    expr.span,
                ));
            };
            let bit = 1u8 << cid;
            let ty = ExprTy::from_col(schema.col_types[cid as usize]);
            if (read_curr_mask & bit) != 0 {
                *used_read_mask |= bit;
                Ok((ResolvedExpr::CurrColRef(cid), ty))
            } else if (read_prev_mask & bit) != 0 {
                *used_read_mask |= bit;
                Ok((ResolvedExpr::PrevColRef(cid), ty))
            } else {
                Err(Diagnostic::error(
                    "E0215",
                    format!(
                        "UndeclaredColumnRead: `{row_name}.{col}` is read in block `{block_name}` but not declared via `read` or `update`"
                    ),
                    expr.span,
                ))
            }
        }
        ExprKind::Prev { row, col } => {
            if row != row_name {
                return Err(Diagnostic::error(
                    "E0224",
                    format!(
                        "unknown row binding `{row}` in block `{block_name}` (expected `{row_name}`)"
                    ),
                    expr.span,
                ));
            }
            let Some(&cid) = schema.name_to_col.get(col) else {
                return Err(Diagnostic::error(
                    "E0207",
                    format!("unknown column `{col}` in table `{}`", schema.name),
                    expr.span,
                ));
            };
            let bit = 1u8 << cid;
            if (read_prev_mask & bit) == 0 {
                return Err(Diagnostic::error(
                    "E0215",
                    format!(
                        "UndeclaredColumnRead: `prev({row_name}.{col})` is read in block `{block_name}` but not declared via `read prev({row_name}.{col})` or `update {row_name}.{col}`"
                    ),
                    expr.span,
                ));
            }
            *used_read_mask |= bit;
            Ok((
                ResolvedExpr::PrevColRef(cid),
                ExprTy::from_col(schema.col_types[cid as usize]),
            ))
        }
        ExprKind::Unary { op, expr: inner } => {
            let (r, ty) = resolve_expr_v1(
                inner,
                env,
                schema,
                row_name,
                read_curr_mask,
                read_prev_mask,
                block_name,
                used_read_mask,
            )?;
            let out_ty = match op {
                UnaryOp::Neg => if ty.is_q16() { ExprTy::Q16 } else { ExprTy::I64 },
                UnaryOp::BitNot => ty,
            };
            Ok((
                ResolvedExpr::Unary {
                    op: *op,
                    expr: Box::new(r),
                },
                out_ty,
            ))
        }
        ExprKind::Binary { op, lhs, rhs } => resolve_binary(
            *op,
            lhs,
            rhs,
            expr.span,
            |e, u| {
                resolve_expr_v1(
                    e,
                    env,
                    schema,
                    row_name,
                    read_curr_mask,
                    read_prev_mask,
                    block_name,
                    u,
                )
            },
            used_read_mask,
        ),
        ExprKind::If {
            cond,
            then_expr,
            else_expr,
        } => {
            let (c, _) = resolve_expr_v1(
                cond,
                env,
                schema,
                row_name,
                read_curr_mask,
                read_prev_mask,
                block_name,
                used_read_mask,
            )?;
            let (t, tt) = resolve_expr_v1(
                then_expr,
                env,
                schema,
                row_name,
                read_curr_mask,
                read_prev_mask,
                block_name,
                used_read_mask,
            )?;
            let (e, et) = resolve_expr_v1(
                else_expr,
                env,
                schema,
                row_name,
                read_curr_mask,
                read_prev_mask,
                block_name,
                used_read_mask,
            )?;
            check_q16_pair_compat("if/else", &t, tt, &e, et, expr.span)?;
            Ok((
                ResolvedExpr::Builtin {
                    kind: BuiltinKind::Select,
                    args: vec![c, t, e],
                },
                tt.merge(et),
            ))
        }
        ExprKind::Call { name, args } => resolve_call(
            name,
            args,
            expr.span,
            block_name,
            true,
            |e, u| {
                resolve_expr_v1(
                    e,
                    env,
                    schema,
                    row_name,
                    read_curr_mask,
                    read_prev_mask,
                    block_name,
                    u,
                )
            },
            used_read_mask,
        ),
    }
}

fn resolve_binary<F>(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    span: Span,
    mut rec: F,
    used_read_mask: &mut u8,
) -> Result<(ResolvedExpr, ExprTy), Diagnostic>
where
    F: FnMut(&Expr, &mut u8) -> Result<(ResolvedExpr, ExprTy), Diagnostic>,
{
    match op {
        BinOp::Shl | BinOp::Shr | BinOp::Sar => {
            let (l, lt) = rec(lhs, used_read_mask)?;
            let (r_val, _) = rec(rhs, used_read_mask)?;
            let imm = match r_val {
                ResolvedExpr::IntLit(v) if v < 64 => v as u8,
                ResolvedExpr::IntLit(v) => {
                    return Err(Diagnostic::error(
                        "E0216",
                        format!("InvalidShiftImm: shift amount `{v}` must be an integer constant in 0..64"),
                        rhs.span,
                    ));
                }
                _ => {
                    return Err(Diagnostic::error(
                        "E0216",
                        "InvalidShiftImm: shift right-hand side must be a constant integer literal in 0..64",
                        rhs.span,
                    ));
                }
            };
            let (sk, out_ty) = match op {
                BinOp::Shl => (ShiftKind::Shl, lt),
                BinOp::Shr => (ShiftKind::Shr, ExprTy::U64),
                _ => (ShiftKind::Sar, ExprTy::I64),
            };
            Ok((
                ResolvedExpr::ShiftImm {
                    op: sk,
                    expr: Box::new(l),
                    imm,
                },
                out_ty,
            ))
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (l, lt) = rec(lhs, used_read_mask)?;
            let (r, rt) = rec(rhs, used_read_mask)?;
            let sym = match op {
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                _ => ">=",
            };
            check_q16_pair_compat(sym, &l, lt, &r, rt, span)?;
            if lt.is_signed() || rt.is_signed() {
                let kind = match op {
                    BinOp::Lt => BuiltinKind::Slt,
                    BinOp::Le => BuiltinKind::Sle,
                    BinOp::Gt => BuiltinKind::Sgt,
                    _ => BuiltinKind::Sge,
                };
                Ok((
                    ResolvedExpr::Builtin {
                        kind,
                        args: vec![l, r],
                    },
                    ExprTy::U64,
                ))
            } else {
                Ok((
                    ResolvedExpr::Binary {
                        op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    },
                    ExprTy::U64,
                ))
            }
        }
        BinOp::Mul => {
            let (l, lt) = rec(lhs, used_read_mask)?;
            let (r, rt) = rec(rhs, used_read_mask)?;
            if lt.is_q16() && rt.is_q16() {
                Ok((
                    ResolvedExpr::Builtin {
                        kind: BuiltinKind::Q16Mul,
                        args: vec![l, r],
                    },
                    ExprTy::Q16,
                ))
            } else {
                Ok((
                    ResolvedExpr::Binary {
                        op: BinOp::Mul,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    },
                    lt.merge(rt),
                ))
            }
        }
        _ => {
            let (l, lt) = rec(lhs, used_read_mask)?;
            let (r, rt) = rec(rhs, used_read_mask)?;
            match op {
                BinOp::Add => check_q16_pair_compat("+", &l, lt, &r, rt, span)?,
                BinOp::Sub => check_q16_pair_compat("-", &l, lt, &r, rt, span)?,
                BinOp::Eq => check_q16_pair_compat("==", &l, lt, &r, rt, span)?,
                BinOp::Ne => check_q16_pair_compat("!=", &l, lt, &r, rt, span)?,
                _ => {}
            }
            let out_ty = match op {
                BinOp::Eq | BinOp::Ne => ExprTy::U64,
                _ => lt.merge(rt),
            };
            Ok((
                ResolvedExpr::Binary {
                    op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                },
                out_ty,
            ))
        }
    }
}

fn resolve_call<F>(
    name: &str,
    args: &[Expr],
    span: Span,
    block_name: &str,
    v1: bool,
    mut rec: F,
    used_read_mask: &mut u8,
) -> Result<(ResolvedExpr, ExprTy), Diagnostic>
where
    F: FnMut(&Expr, &mut u8) -> Result<(ResolvedExpr, ExprTy), Diagnostic>,
{
    if matches!(name, "shl" | "shr" | "sar") {
        if args.len() != 2 {
            return Err(Diagnostic::error(
                "E0222",
                format!("builtin `{name}` expects 2 arguments, got {}", args.len()),
                span,
            ));
        }
        let (l, lt) = rec(&args[0], used_read_mask)?;
        let (r_val, _) = rec(&args[1], used_read_mask)?;
        let imm = match r_val {
            ResolvedExpr::IntLit(v) if v < 64 => v as u8,
            _ => {
                return Err(Diagnostic::error(
                    "E0216",
                    format!("InvalidShiftImm: `{name}` shift amount must be a constant integer literal in 0..64"),
                    args[1].span,
                ));
            }
        };
        let (sk, out_ty) = match name {
            "shl" => (ShiftKind::Shl, lt),
            "shr" => (ShiftKind::Shr, ExprTy::U64),
            _ => (ShiftKind::Sar, ExprTy::I64),
        };
        return Ok((
            ResolvedExpr::ShiftImm {
                op: sk,
                expr: Box::new(l),
                imm,
            },
            out_ty,
        ));
    }

    let expected_arity = match name {
        "select" | "clamp" | "sclamp" => 3,
        "slt" | "sgt" | "sle" | "sge" | "min" | "max" | "smin" | "smax" | "q16_mul" => 2,
        "abs" => 1,
        _ => {
            return Err(Diagnostic::error(
                "E0221",
                format!("unknown builtin `{name}` in block `{block_name}`"),
                span,
            ));
        }
    };
    if args.len() != expected_arity {
        return Err(Diagnostic::error(
            "E0222",
            format!("builtin `{name}` expects {expected_arity} argument(s), got {}", args.len()),
            span,
        ));
    }
    let mut rargs = Vec::with_capacity(args.len());
    let mut arg_tys = Vec::with_capacity(args.len());
    let mut merged = ExprTy::Untyped;
    for a in args {
        let (ra, ty) = rec(a, used_read_mask)?;
        merged = merged.merge(ty);
        arg_tys.push(ty);
        rargs.push(ra);
    }
    // A zero first argument can be compatible with either bound while the
    // bounds disagree. Check all three source operands against the merged type.
    if matches!(name, "clamp" | "sclamp") && merged.is_q16() {
        for (arg, ty) in args.iter().zip(&arg_tys) {
            if !ty.is_q16() && !matches!(arg.kind, ExprKind::IntLit(0)) {
                return Err(Diagnostic::error(
                    "E0229",
                    format!("FixedPointTypeMismatch: `{name}` with q16 requires q16 arguments or literal 0"),
                    arg.span,
                ));
            }
        }
    }
    if v1 && matches!(name, "slt" | "sgt" | "sle" | "sge" | "smin" | "smax") {
        check_q16_pair_compat(name, &rargs[0], arg_tys[0], &rargs[1], arg_tys[1], span)?;
    }
    let (kind, out_ty) = match name {
        "select" => {
            check_q16_pair_compat("select", &rargs[1], arg_tys[1], &rargs[2], arg_tys[2], span)?;
            (BuiltinKind::Select, arg_tys[1].merge(arg_tys[2]))
        }
        "slt" => (BuiltinKind::Slt, ExprTy::U64),
        "sgt" => (BuiltinKind::Sgt, ExprTy::U64),
        "sle" => (BuiltinKind::Sle, ExprTy::U64),
        "sge" => (BuiltinKind::Sge, ExprTy::U64),
        "min" => {
            check_q16_pair_compat("min", &rargs[0], arg_tys[0], &rargs[1], arg_tys[1], span)?;
            if merged.is_signed() {
                (BuiltinKind::Smin, merged)
            } else {
                (BuiltinKind::Min, merged)
            }
        }
        "max" => {
            check_q16_pair_compat("max", &rargs[0], arg_tys[0], &rargs[1], arg_tys[1], span)?;
            if merged.is_signed() {
                (BuiltinKind::Smax, merged)
            } else {
                (BuiltinKind::Max, merged)
            }
        }
        "smin" => (BuiltinKind::Smin, if merged.is_q16() { ExprTy::Q16 } else { ExprTy::I64 }),
        "smax" => (BuiltinKind::Smax, if merged.is_q16() { ExprTy::Q16 } else { ExprTy::I64 }),
        "abs" => (BuiltinKind::Abs, if arg_tys[0].is_q16() { ExprTy::Q16 } else { ExprTy::I64 }),
        "clamp" => {
            if merged.is_signed() {
                (BuiltinKind::Sclamp, merged)
            } else {
                (BuiltinKind::Clamp, merged)
            }
        }
        "sclamp" => (BuiltinKind::Sclamp, if merged.is_q16() { ExprTy::Q16 } else { ExprTy::I64 }),
        "q16_mul" => (BuiltinKind::Q16Mul, if merged.is_q16() { ExprTy::Q16 } else { ExprTy::I64 }),
        _ => unreachable!(),
    };
    Ok((ResolvedExpr::Builtin { kind, args: rargs }, out_ty))
}

fn remap_expr_slots(expr: &ResolvedExpr, curr_map: &[u8; MAX_COLS]) -> ResolvedExpr {
    match expr {
        ResolvedExpr::IntLit(v) => ResolvedExpr::IntLit(*v),
        ResolvedExpr::ColRef(c) => ResolvedExpr::ColRef(*c),
        ResolvedExpr::CurrColRef(c) => ResolvedExpr::ColRef(curr_map[*c as usize]),
        ResolvedExpr::PrevColRef(c) => ResolvedExpr::ColRef(*c),
        ResolvedExpr::LocalRef(id) => ResolvedExpr::LocalRef(*id),
        ResolvedExpr::Unary { op, expr: inner } => ResolvedExpr::Unary {
            op: *op,
            expr: Box::new(remap_expr_slots(inner, curr_map)),
        },
        ResolvedExpr::Binary { op, lhs, rhs } => ResolvedExpr::Binary {
            op: *op,
            lhs: Box::new(remap_expr_slots(lhs, curr_map)),
            rhs: Box::new(remap_expr_slots(rhs, curr_map)),
        },
        ResolvedExpr::ShiftImm { op, expr: inner, imm } => ResolvedExpr::ShiftImm {
            op: *op,
            expr: Box::new(remap_expr_slots(inner, curr_map)),
            imm: *imm,
        },
        ResolvedExpr::Builtin { kind, args } => ResolvedExpr::Builtin {
            kind: *kind,
            args: args.iter().map(|a| remap_expr_slots(a, curr_map)).collect(),
        },
    }
}

fn finalize_standalone_v1_block(b: &mut ResolvedBlock) {
    let mut id_map = [0u8; MAX_COLS];
    for i in 0..MAX_COLS {
        id_map[i] = i as u8;
    }
    for l in &mut b.lets {
        l.rhs = remap_expr_slots(&l.rhs, &id_map);
    }
    b.ret_expr = remap_expr_slots(&b.ret_expr, &id_map);
    b.live_read_mask = compute_live_read_mask(&b.lets, &b.ret_expr);
    b.declared_read_mask = b.live_read_mask | b.declared_read_mask;
    if !b.has_explicit_cap {
        b.cap_mask = b.declared_read_mask | (1u8 << b.write_col);
    }
}

fn resolve_scalar(
    ex: &crate::ast::BeatScalarExport,
    schema: &ResolvedSchema,
    consts: &HashMap<String, (u64, ExprTy)>,
) -> Result<ResolvedScalar, Diagnostic> {
    if ex.table_name != schema.name || !schema.is_table {
        return Err(Diagnostic::error("E0222", format!("unknown table `{}`", ex.table_name), ex.table_span));
    }
    let mut env: HashMap<_, _> =
        consts.iter().map(|(name, &(v, ty))| (name.clone(), Binding::Const(v, ty))).collect();
    // Both masks are open here only. Field selects beat-end, explicit Prev selects beat-start.
    let resolve = |expr: &Expr, env: &HashMap<String, Binding>| {
        resolve_expr_v1(expr, env, schema, &ex.row_name, u8::MAX, u8::MAX, &ex.name, &mut 0)
    };
    let mut lets = Vec::new();
    for stmt in &ex.lets {
        if env.contains_key(&stmt.name) || stmt.name == ex.row_name {
            return Err(Diagnostic::error(
                "E0210",
                format!("duplicate binding `{}`", stmt.name),
                stmt.name_span,
            ));
        }
        let (rhs, ty) = resolve(&stmt.rhs, &env)?;
        env.insert(stmt.name.clone(), Binding::Local(lets.len(), ty));
        lets.push(ResolvedLet { name: stmt.name.clone(), rhs });
    }
    let (expr, _) = resolve(&ex.expr, &env)?;
    Ok(ResolvedScalar { agg: ex.agg, lets, expr })
}

fn resolve_beat(
    decl: &BeatDecl,
    schema: &ResolvedSchema,
    blocks: &[ResolvedBlock],
    block_index: &HashMap<String, usize>,
    consts: &HashMap<String, (u64, ExprTy)>,
    opts: CheckOptions,
    warnings: &mut Vec<Diagnostic>,
    logical: bool,
) -> Result<ResolvedBeat, Diagnostic> {
    let scalar_body = decl.scalar_export.as_ref().map(|ex| resolve_scalar(ex, schema, consts)).transpose()?;
    let mut step_block_indices = Vec::with_capacity(decl.steps.len());
    let mut any_v1 = false;
    let mut first_legacy_in_beat: Option<(usize, Span)> = None;

    for (bname, sp) in &decl.steps {
        let Some(&idx) = block_index.get(bname) else {
            return Err(Diagnostic::error(
                "E0218",
                format!("unknown block `{bname}` referenced in beat `{}`", decl.name),
                *sp,
            ));
        };
        if blocks[idx].is_v1 {
            any_v1 = true;
        } else if first_legacy_in_beat.is_none() {
            first_legacy_in_beat = Some((idx, *sp));
        }
        step_block_indices.push(idx);
    }

    if !any_v1 {
        let mut rbw_mask = 0u8;
        let mut written_mask = 0u8;
        for &idx in &step_block_indices {
            let b = &blocks[idx];
            rbw_mask |= b.live_read_mask & !written_mask;
            written_mask |= 1u8 << b.write_col;
        }
        let carry_mask = rbw_mask & written_mask;
        let missing_pre = carry_mask & !schema.pre_mask;
        if missing_pre != 0 {
            let msg = format!(
                "beat `{}` carries column(s) {missing_pre:#04x} across beats without `pre` in schema `{}`",
                decl.name, schema.name
            );
            if opts.strict_pre {
                return Err(Diagnostic::error("E0219", msg, decl.name_span));
            }
            warnings.push(Diagnostic::warning("W0202", msg, decl.name_span));
        }
        let effective_pre_mask = schema.pre_mask | carry_mask;
        return Ok(ResolvedBeat {
            name: decl.name.clone(),
            step_block_indices,
            scalar_export_name: decl.scalar_export.as_ref().map(|e| e.name.clone()),
            scalar_export_span: decl.scalar_export.as_ref().map(|e| e.span),
            scalar_body,
            v1_steps: None,
            rbw_mask,
            written_mask,
            carry_mask,
            effective_pre_mask,
            exported_mask: schema.exported_mask,
        });
    }

    // v1 beat scheduling:
    // 0. Reject mixed legacy v0 + v1 blocks in the same beat (legacy `ColRef` has no curr/prev split).
    if let Some((leg_idx, leg_span)) = first_legacy_in_beat {
        return Err(Diagnostic::error(
            "E0230",
            format!(
                "MixedLegacyV1Beat: beat `{}` cannot mix legacy block `{}` with v1 `for each` blocks; rewrite all blocks in the beat using `for each`",
                decl.name, blocks[leg_idx].name
            ),
            leg_span,
        ));
    }

    // 1. Collect all logical columns written/updated anywhere in this beat & reject duplicate writes.
    let mut written_anywhere = 0u8;
    for (step_pos, &idx) in step_block_indices.iter().enumerate() {
        let b = &blocks[idx];
        let wbit = 1u8 << b.v1_logical_write_col;
        if (written_anywhere & wbit) != 0 {
            let cname = schema.col_names[b.v1_logical_write_col as usize]
                .as_deref()
                .unwrap_or("col");
            return Err(Diagnostic::error(
                "E0228",
                format!(
                    "DuplicateColumnWrite: column `{}.{cname}` is written more than once in beat `{}` (by `{}`)",
                    schema.name, decl.name, b.name
                ),
                decl.steps[step_pos].1,
            ));
        }
        written_anywhere |= wbit;
    }

    // 1b. Scan beat in order to find plain v1 writes whose beat-start value is read later via `prev(...)`.
    let mut plain_seen = 0u8;
    let mut protected_in_beat = 0u8;
    for &idx in &step_block_indices {
        let b = &blocks[idx];
        protected_in_beat |= plain_seen & b.v1_read_prev_mask;
        if !b.v1_is_update {
            plain_seen |= 1u8 << b.v1_logical_write_col;
        }
    }

    // 2. Walk beat in order: enforce E0225 ordering, remap `read` -> shadow slot once staged,
    //    keep `read prev(...)` & `update` reads on logical slot, and stage both `update` and
    //    protected plain `write` columns onto their shadow slot before committing at beat end.
    let mut staged_so_far = 0u8;
    let mut written_so_far = 0u8;
    let mut producer_domain = [0u8; MAX_COLS];
    let mut producer_cap_mask = [0u8; MAX_COLS];
    let mut producer_has_explicit_cap = [false; MAX_COLS];
    let mut producer_span = [decl.span; MAX_COLS];
    let mut curr_slot_map = [0u8; MAX_COLS];
    for c in 0..MAX_COLS {
        curr_slot_map[c] = c as u8;
    }

    let mut concrete_steps: Vec<ResolvedBlock> = Vec::with_capacity(step_block_indices.len() + MAX_COLS);
    let mut rbw_mask = 0u8;
    let mut written_mask = 0u8;

    for (step_pos, &idx) in step_block_indices.iter().enumerate() {
        let orig = &blocks[idx];
        let step_span = decl.steps[step_pos].1;

        // Check ordering: any same-beat `read` of a column that gets written LATER in this beat fails E0225!
        for c in 0..MAX_COLS {
            let bit = 1u8 << (c as u8);
            if (orig.v1_read_curr_mask & bit) != 0
                && (written_anywhere & bit) != 0
                && (written_so_far & bit) == 0
            {
                let cname = schema.col_names[c].as_deref().unwrap_or("col");
                return Err(Diagnostic::error(
                    "E0225",
                    format!(
                        "OrderViolation: block `{}` reads `{}.{cname}` before it is updated in beat `{}`; move its producer earlier or use `read prev(...)`",
                        orig.name, schema.name, decl.name
                    ),
                    step_span,
                ));
            }
        }

        if logical {
            rbw_mask |= orig.v1_read_prev_mask | (orig.v1_read_curr_mask & !written_so_far);
            written_so_far |= 1u8 << orig.v1_logical_write_col;
            written_mask = written_so_far;
            continue;
        }
        let remapped_lets: Vec<ResolvedLet> = orig
            .lets
            .iter()
            .map(|l| ResolvedLet {
                name: l.name.clone(),
                rhs: remap_expr_slots(&l.rhs, &curr_slot_map),
            })
            .collect();
        let remapped_ret = remap_expr_slots(&orig.ret_expr, &curr_slot_map);
        let phys_live_reads = compute_live_read_mask(&remapped_lets, &remapped_ret);

        let mut phys_decl_reads = phys_live_reads;
        for c in 0..MAX_COLS {
            let bit = 1u8 << (c as u8);
            if (orig.v1_read_curr_mask & bit) != 0 {
                phys_decl_reads |= 1u8 << curr_slot_map[c];
            }
            if (orig.v1_read_prev_mask & bit) != 0 {
                phys_decl_reads |= bit;
            }
        }

        let lcol = orig.v1_logical_write_col as usize;
        let lbit = 1u8 << (lcol as u8);
        let staged_here = orig.v1_is_update || ((protected_in_beat & lbit) != 0);
        let step_write_col = if staged_here {
            schema.logical_to_shadow[lcol]
                .expect("staged v1 column must have allocated shadow slot")
        } else {
            orig.write_col
        };

        let step_footprint = phys_decl_reads | (1u8 << step_write_col);
        let phys_cap = if orig.has_explicit_cap {
            if (step_footprint & !orig.cap_mask) != 0 {
                return Err(Diagnostic::error(
                    "E0212",
                    format!(
                        "UnauthorizedFootprint: beat `{}` step `{}` physical footprint {step_footprint:#04x} exceeds cap mask {:#04x}",
                        decl.name, orig.name, orig.cap_mask
                    ),
                    step_span,
                ));
            }
            orig.cap_mask
        } else {
            step_footprint
        };

        let mut step_block = orig.clone();
        step_block.lets = remapped_lets;
        step_block.ret_expr = remapped_ret;
        step_block.write_col = step_write_col;
        step_block.live_read_mask = phys_live_reads;
        step_block.declared_read_mask = phys_decl_reads;
        step_block.used_read_mask = phys_live_reads;
        step_block.cap_mask = phys_cap;

        rbw_mask |= step_block.live_read_mask & !written_mask;
        written_mask |= 1u8 << step_block.write_col;
        concrete_steps.push(step_block);

        written_so_far |= lbit;
        if staged_here {
            curr_slot_map[lcol] = step_write_col;
            staged_so_far |= lbit;
            producer_domain[lcol] = orig.domain_id;
            producer_cap_mask[lcol] = phys_cap;
            producer_has_explicit_cap[lcol] = orig.has_explicit_cap;
            producer_span[lcol] = step_span;
        }
    }

    // 3. Append verified 1-node `__commit_<col>` steps (shadow -> logical) at beat end
    for c in 0..MAX_COLS {
        let lbit = 1u8 << (c as u8);
        if (staged_so_far & lbit) != 0 {
            let shadow = schema.logical_to_shadow[c].expect("shadow slot");
            let cname = schema.col_names[c].as_deref().unwrap_or("col");
            let sbit = 1u8 << shadow;
            let commit_cap = sbit | lbit;
            if producer_has_explicit_cap[c] && (commit_cap & !producer_cap_mask[c]) != 0 {
                return Err(Diagnostic::error(
                    "E0212",
                    format!(
                        "UnauthorizedFootprint: beat `{}` commit `__commit_{cname}` footprint {commit_cap:#04x} exceeds producer cap mask {:#04x}",
                        decl.name, producer_cap_mask[c]
                    ),
                    producer_span[c],
                ));
            }
            let commit_block = ResolvedBlock {
                name: format!("__commit_{cname}"),
                declared_read_mask: sbit,
                used_read_mask: sbit,
                live_read_mask: sbit,
                write_col: c as u8,
                domain_id: producer_domain[c],
                cap_mask: commit_cap,
                has_explicit_cap: producer_has_explicit_cap[c],
                budget: 1,
                lets: Vec::new(),
                ret_expr: ResolvedExpr::ColRef(shadow),
                span: decl.span,
                is_v1: true,
                v1_is_update: false,
                v1_logical_write_col: c as u8,
                v1_read_curr_mask: 0,
                v1_read_prev_mask: 0,
            };
            rbw_mask |= sbit & !written_mask;
            written_mask |= lbit;
            concrete_steps.push(commit_block);
        }
    }

    let carry_mask = rbw_mask & written_mask;
    let effective_pre_mask = schema.pre_mask | carry_mask;

    Ok(ResolvedBeat {
        name: decl.name.clone(),
        scalar_export_name: decl.scalar_export.as_ref().map(|e| e.name.clone()),
        scalar_export_span: decl.scalar_export.as_ref().map(|e| e.span),
        scalar_body,
        step_block_indices,
        v1_steps: if logical { None } else { Some(concrete_steps) },
        rbw_mask,
        written_mask,
        carry_mask,
        effective_pre_mask,
        exported_mask: schema.exported_mask,
    })
}

fn mark_live_locals_and_reads(expr: &ResolvedExpr, live: &mut [bool], read_mask: &mut u8) {
    match expr {
        ResolvedExpr::IntLit(_) => {}
        ResolvedExpr::ColRef(c) | ResolvedExpr::CurrColRef(c) | ResolvedExpr::PrevColRef(c) => {
            *read_mask |= 1u8 << *c;
        }
        ResolvedExpr::LocalRef(id) => live[*id] = true,
        ResolvedExpr::Unary { expr: inner, .. } | ResolvedExpr::ShiftImm { expr: inner, .. } => {
            mark_live_locals_and_reads(inner, live, read_mask);
        }
        ResolvedExpr::Binary { lhs, rhs, .. } => {
            mark_live_locals_and_reads(lhs, live, read_mask);
            mark_live_locals_and_reads(rhs, live, read_mask);
        }
        ResolvedExpr::Builtin { args, .. } => {
            for a in args {
                mark_live_locals_and_reads(a, live, read_mask);
            }
        }
    }
}

fn compute_live_read_mask(lets: &[ResolvedLet], ret_expr: &ResolvedExpr) -> u8 {
    let mut live = vec![false; lets.len()];
    let mut read_mask = 0u8;
    mark_live_locals_and_reads(ret_expr, &mut live, &mut read_mask);
    for i in (0..lets.len()).rev() {
        if live[i] {
            mark_live_locals_and_reads(&lets[i].rhs, &mut live, &mut read_mask);
        }
    }
    read_mask
}
