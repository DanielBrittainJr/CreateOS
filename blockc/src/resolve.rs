//! Layer 3: Name resolution, static effect inference (`MAXEFF`), capability checks,
//! and multi-beat cross-beat carry soundness analysis.
//!
//! Pure and deterministic — never evaluates user expressions.

use std::collections::{HashMap, HashSet};

use block_ir::{MAX_COLS, MAX_NODES};

use crate::ast::{
    BeatDecl, BinOp, BlockDecl, Expr, ExprKind, ProgramAst, SchemaDecl, TopItem, UnaryOp,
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
pub struct ResolvedSchema {
    pub name: String,
    pub col_names: [Option<String>; MAX_COLS],
    pub name_to_col: HashMap<String, u8>,
    pub exported_mask: u8,
    pub pre_mask: u8,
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

#[derive(Clone, Debug)]
pub enum ResolvedExpr {
    IntLit(u64),
    ColRef(u8),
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
    pub budget: usize,
    pub lets: Vec<ResolvedLet>,
    pub ret_expr: ResolvedExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ResolvedBeat {
    pub name: String,
    pub step_block_indices: Vec<usize>,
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
    Col(u8),
    Local(usize),
}

pub fn resolve_program(
    ast: &ProgramAst,
    opts: CheckOptions,
) -> Result<ResolvedProgram, Diagnostic> {
    let mut schemas: Vec<&SchemaDecl> = Vec::new();
    let mut block_decls: Vec<&BlockDecl> = Vec::new();
    let mut beat_decls: Vec<&BeatDecl> = Vec::new();

    for item in &ast.items {
        match item {
            TopItem::Schema(s) => schemas.push(s),
            TopItem::Block(b) => block_decls.push(b),
            TopItem::Beat(bt) => beat_decls.push(bt),
        }
    }

    if schemas.is_empty() {
        return Err(Diagnostic::error(
            "E0201",
            "program must declare exactly one `schema` block in v0",
            Span::new(0, 0),
        ));
    }
    if schemas.len() > 1 {
        return Err(Diagnostic::error(
            "E0201",
            "multiple `schema` declarations are not allowed in a single v0 `.block` unit",
            schemas[1].span,
        ));
    }

    let schema = resolve_schema(schemas[0])?;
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
        let rb = resolve_block(b, &schema, opts, &mut warnings)?;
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
        let rbt = resolve_beat(bt, &schema, &blocks, &block_index, opts, &mut warnings)?;
        beats.push(rbt);
    }

    Ok(ResolvedProgram {
        schema,
        blocks,
        beats,
        warnings,
    })
}

fn resolve_schema(decl: &SchemaDecl) -> Result<ResolvedSchema, Diagnostic> {
    if decl.fields.len() > MAX_COLS {
        return Err(Diagnostic::error(
            "E0202",
            format!(
                "schema `{}` declares {} columns, exceeding MAX_COLS ({MAX_COLS})",
                decl.name,
                decl.fields.len()
            ),
            decl.fields[MAX_COLS].span,
        ));
    }

    let mut col_names: [Option<String>; MAX_COLS] = Default::default();
    let mut name_to_col: HashMap<String, u8> = HashMap::new();
    let mut used_slots = [false; MAX_COLS];
    let mut exported_mask = 0u8;
    let mut pre_mask = 0u8;

    // Pass 0: validate column name uniqueness across ALL fields (both explicit and implicit slots)
    let mut seen_names: HashSet<&str> = HashSet::with_capacity(decl.fields.len());
    for f in &decl.fields {
        if !seen_names.insert(f.name.as_str()) {
            return Err(Diagnostic::error(
                "E0203",
                format!("duplicate column `{}` in schema `{}`", f.name, decl.name),
                f.name_span,
            ));
        }
    }

    // Pass 1: reserve explicit `@ slot` indices first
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
                    format!("duplicate slot index `@{idx}` in schema `{}`", decl.name),
                    slot_span,
                ));
            }
            used_slots[idx] = true;
            col_names[idx] = Some(f.name.clone());
            name_to_col.insert(f.name.clone(), idx as u8);
            if f.is_export {
                exported_mask |= 1u8 << (idx as u8);
            }
            if f.is_pre {
                pre_mask |= 1u8 << (idx as u8);
            }
        }
    }

    // Pass 2: assign sequential lowest-available slots to fields without explicit `@ slot`
    for f in &decl.fields {
        if f.slot.is_none() {
            let idx = (0..MAX_COLS)
                .find(|&s| !used_slots[s])
                .expect("fields.len() <= MAX_COLS guarantees a free slot");
            used_slots[idx] = true;
            col_names[idx] = Some(f.name.clone());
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
        col_names,
        name_to_col,
        exported_mask,
        pre_mask,
    })
}

fn resolve_block(
    decl: &BlockDecl,
    schema: &ResolvedSchema,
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

    // Disjointness invariant: write_col cannot overlap declared read_mask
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

    let cap_mask = match &decl.cap {
        Some((caps, cap_span)) => {
            let mut m = 0u8;
            for (cname, sp) in caps {
                let Some(&cid) = schema.name_to_col.get(cname) else {
                    return Err(Diagnostic::error(
                        "E0207",
                        format!("unknown capability column `{cname}` in schema `{}`", schema.name),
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
            m
        }
        None => declared_read_mask | write_bit,
    };

    // Lexical scope: seed with schema columns; each `let` RHS resolves in the OLD env before binding.
    let mut env: HashMap<String, Binding> = HashMap::new();
    for (cname, &cid) in &schema.name_to_col {
        env.insert(cname.clone(), Binding::Col(cid));
    }

    let mut used_read_mask = 0u8;
    let mut resolved_lets = Vec::with_capacity(decl.lets.len());
    for stmt in &decl.lets {
        // Resolve RHS in OLD env BEFORE inserting `stmt.name` (prevents `let x = x + 1;` self-read!)
        let rhs = resolve_expr(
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
        env.insert(stmt.name.clone(), Binding::Local(local_id));
        resolved_lets.push(ResolvedLet {
            name: stmt.name.clone(),
            rhs,
        });
    }

    let ret_expr = resolve_expr(
        &decl.ret_expr,
        &env,
        declared_read_mask,
        &decl.name,
        &mut used_read_mask,
    )?;

    // Derive live dependencies reachable from `ret_expr` (reverse liveness over acyclic `let`s).
    // All `let`s (including dead ones) were already resolved & validated above so invalid dead code
    // still fails with E0215/E0213/E0216, while `--strict-ports` and beat analysis see true live reads.
    let live_read_mask = compute_live_read_mask(&resolved_lets, &ret_expr);

    // Check unused declared input ports against live dependencies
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
        budget,
        lets: resolved_lets,
        ret_expr,
        span: decl.span,
    })
}

fn resolve_expr(
    expr: &Expr,
    env: &HashMap<String, Binding>,
    declared_read_mask: u8,
    block_name: &str,
    used_read_mask: &mut u8,
) -> Result<ResolvedExpr, Diagnostic> {
    match &expr.kind {
        ExprKind::IntLit(v) => Ok(ResolvedExpr::IntLit(*v)),
        ExprKind::Ident(name) => match env.get(name) {
            Some(Binding::Col(cid)) => {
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
                Ok(ResolvedExpr::ColRef(*cid))
            }
            Some(Binding::Local(id)) => Ok(ResolvedExpr::LocalRef(*id)),
            None => Err(Diagnostic::error(
                "E0213",
                format!("unknown identifier `{name}` in block `{block_name}`"),
                expr.span,
            )),
        },
        ExprKind::Unary { op, expr: inner } => {
            let r = resolve_expr(inner, env, declared_read_mask, block_name, used_read_mask)?;
            Ok(ResolvedExpr::Unary {
                op: *op,
                expr: Box::new(r),
            })
        }
        ExprKind::Binary { op, lhs, rhs } => {
            match op {
                BinOp::Shl | BinOp::Shr | BinOp::Sar => {
                    let l = resolve_expr(lhs, env, declared_read_mask, block_name, used_read_mask)?;
                    let imm = match rhs.kind {
                        ExprKind::IntLit(v) if v < 64 => v as u8,
                        ExprKind::IntLit(v) => {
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
                    let sk = match op {
                        BinOp::Shl => ShiftKind::Shl,
                        BinOp::Shr => ShiftKind::Shr,
                        _ => ShiftKind::Sar,
                    };
                    Ok(ResolvedExpr::ShiftImm {
                        op: sk,
                        expr: Box::new(l),
                        imm,
                    })
                }
                _ => {
                    let l = resolve_expr(lhs, env, declared_read_mask, block_name, used_read_mask)?;
                    let r = resolve_expr(rhs, env, declared_read_mask, block_name, used_read_mask)?;
                    Ok(ResolvedExpr::Binary {
                        op: *op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    })
                }
            }
        }
        ExprKind::Call { name, args } => {
            if matches!(name.as_str(), "shl" | "shr" | "sar") {
                if args.len() != 2 {
                    return Err(Diagnostic::error(
                        "E0222",
                        format!("builtin `{name}` expects 2 arguments, got {}", args.len()),
                        expr.span,
                    ));
                }
                let l = resolve_expr(&args[0], env, declared_read_mask, block_name, used_read_mask)?;
                let imm = match args[1].kind {
                    ExprKind::IntLit(v) if v < 64 => v as u8,
                    _ => {
                        return Err(Diagnostic::error(
                            "E0216",
                            format!("InvalidShiftImm: `{name}` shift amount must be a constant integer literal in 0..64"),
                            args[1].span,
                        ));
                    }
                };
                let sk = match name.as_str() {
                    "shl" => ShiftKind::Shl,
                    "shr" => ShiftKind::Shr,
                    _ => ShiftKind::Sar,
                };
                return Ok(ResolvedExpr::ShiftImm {
                    op: sk,
                    expr: Box::new(l),
                    imm,
                });
            }
            let (kind, expected_arity) = match name.as_str() {
                "select" => (BuiltinKind::Select, 3),
                "slt" => (BuiltinKind::Slt, 2),
                "sgt" => (BuiltinKind::Sgt, 2),
                "sle" => (BuiltinKind::Sle, 2),
                "sge" => (BuiltinKind::Sge, 2),
                "min" => (BuiltinKind::Min, 2),
                "max" => (BuiltinKind::Max, 2),
                "smin" => (BuiltinKind::Smin, 2),
                "smax" => (BuiltinKind::Smax, 2),
                "abs" => (BuiltinKind::Abs, 1),
                "clamp" => (BuiltinKind::Clamp, 3),
                "sclamp" => (BuiltinKind::Sclamp, 3),
                "q16_mul" => (BuiltinKind::Q16Mul, 2),
                _ => {
                    return Err(Diagnostic::error(
                        "E0221",
                        format!("unknown builtin `{name}` in block `{block_name}`"),
                        expr.span,
                    ));
                }
            };
            if args.len() != expected_arity {
                return Err(Diagnostic::error(
                    "E0222",
                    format!("builtin `{name}` expects {expected_arity} argument(s), got {}", args.len()),
                    expr.span,
                ));
            }
            let mut rargs = Vec::with_capacity(args.len());
            for a in args {
                rargs.push(resolve_expr(a, env, declared_read_mask, block_name, used_read_mask)?);
            }
            Ok(ResolvedExpr::Builtin { kind, args: rargs })
        }
    }
}

fn resolve_beat(
    decl: &BeatDecl,
    schema: &ResolvedSchema,
    blocks: &[ResolvedBlock],
    block_index: &HashMap<String, usize>,
    opts: CheckOptions,
    warnings: &mut Vec<Diagnostic>,
) -> Result<ResolvedBeat, Diagnostic> {
    let mut step_block_indices = Vec::with_capacity(decl.steps.len());
    let mut rbw_mask = 0u8;
    let mut written_mask = 0u8;

    for (bname, sp) in &decl.steps {
        let Some(&idx) = block_index.get(bname) else {
            return Err(Diagnostic::error(
                "E0218",
                format!("unknown block `{bname}` referenced in beat `{}`", decl.name),
                *sp,
            ));
        };
        let b = &blocks[idx];
        rbw_mask |= b.live_read_mask & !written_mask;
        written_mask |= 1u8 << b.write_col;
        step_block_indices.push(idx);
    }

    // Any column read before being written AND later written in the same beat carries state
    // from Beat t-1 to Beat t+1. Always preserve it in `effective_pre_mask`!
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

    Ok(ResolvedBeat {
        name: decl.name.clone(),
        step_block_indices,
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
        ResolvedExpr::ColRef(c) => *read_mask |= 1u8 << *c,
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
