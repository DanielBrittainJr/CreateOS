//! Layer 4 Lowering (`ResolvedProgram` -> Verus-verified `BlockIr` & `EmittedBlock`)
//! plus live-interval inspection, beat fusion eligibility, and auto-derived Permission Cards.
//!
//! Zero unverified algebraic rewrites happen here: every optimization and fusion
//! is delegated strictly to Verus-verified `block_emit::optimize_block_x86`,
//! `block_ir::fuse_adjacent_in_beat`, and `block_emit::compile_fused_adjacent_x86`.

use block_emit::{compile_fused_adjacent_x86, emit_block_x86, optimize_block_x86, EmittedBlock};
use block_ir::{
    derive_system_context, fuse_adjacent_in_beat, BlockIr, ExprNode, FusionReject,
    IrReject, SystemContext, MAX_COLS, MAX_NODES,
};

use crate::ast::{BinOp, UnaryOp};
use crate::resolve::{BuiltinKind, ResolvedBeat, ResolvedBlock, ResolvedExpr, ResolvedProgram, ResolvedSchema, ShiftKind};
use crate::span::Diagnostic;

#[derive(Copy, Clone, Debug)]
pub struct LowerOptions {
    /// Reuse an already-emitted `ReadCol(c)` node within the same block.
    /// Default `false` matches raw `build_workload1/2()` node-for-node (`let` still DAG-shares!).
    pub dedup_reads: bool,
    /// Prune unreachable `let` bindings before lowering (100% sound by Law 1 totality).
    pub prune_unused_lets: bool,
}

impl Default for LowerOptions {
    fn default() -> Self {
        Self {
            dedup_reads: false,
            prune_unused_lets: true,
        }
    }
}

#[derive(Clone)]
pub struct LoweredBlock {
    pub name: String,
    pub budget: usize,
    pub ir: BlockIr,
}

pub struct LoweredProgram {
    pub schema: ResolvedSchema,
    pub blocks: Vec<LoweredBlock>,
    pub beats: Vec<ResolvedBeat>,
    /// Lowered concrete steps per beat (matches `beats[i]`; includes v1 shadow remapping & verified commits).
    pub beat_steps: Vec<Vec<LoweredBlock>>,
    pub warnings: Vec<Diagnostic>,
}

impl LoweredProgram {
    pub fn steps_for_beat(&self, beat_idx: usize) -> &[LoweredBlock] {
        &self.beat_steps[beat_idx]
    }
}

pub fn lower_program(
    prog: &ResolvedProgram,
    opts: LowerOptions,
) -> Result<LoweredProgram, Diagnostic> {
    for beat in &prog.beats {
        if let Some(name) = &beat.scalar_export_name {
            return Err(Diagnostic::error(
                "E0304",
                format!("beat `{}` exports `{name}`. Use `blockc run-v1` for scalar exports", beat.name),
                beat.scalar_export_span.unwrap_or_default(),
            ));
        }
    }
    let mut lowered_blocks = Vec::with_capacity(prog.blocks.len());
    for b in &prog.blocks {
        let ir = lower_block(b, opts)?;
        lowered_blocks.push(LoweredBlock {
            name: b.name.clone(),
            budget: b.budget,
            ir,
        });
    }

    let mut beat_steps = Vec::with_capacity(prog.beats.len());
    for bt in &prog.beats {
        if let Some(ref v1_steps) = bt.v1_steps {
            let mut steps = Vec::with_capacity(v1_steps.len());
            for sb in v1_steps {
                let ir = lower_block(sb, opts)?;
                steps.push(LoweredBlock {
                    name: sb.name.clone(),
                    budget: sb.budget,
                    ir,
                });
            }
            beat_steps.push(steps);
        } else {
            let steps: Vec<LoweredBlock> = bt
                .step_block_indices
                .iter()
                .map(|&idx| lowered_blocks[idx].clone())
                .collect();
            beat_steps.push(steps);
        }
    }

    Ok(LoweredProgram {
        schema: prog.schema.clone(),
        blocks: lowered_blocks,
        beats: prog.beats.clone(),
        beat_steps,
        warnings: prog.warnings.clone(),
    })
}

pub fn lower_block(b: &ResolvedBlock, opts: LowerOptions) -> Result<BlockIr, Diagnostic> {
    let live_lets = compute_live_lets(b, opts.prune_unused_lets);

    let mut nodes: Vec<ExprNode> = Vec::with_capacity(MAX_NODES);
    let mut local_node: Vec<Option<u8>> = vec![None; b.lets.len()];
    let mut col_cache: [Option<u8>; MAX_COLS] = [None; MAX_COLS];

    for (id, l) in b.lets.iter().enumerate() {
        if !live_lets[id] {
            continue;
        }
        let idx = lower_expr(&l.rhs, &mut nodes, &local_node, &mut col_cache, opts, b)?;
        local_node[id] = Some(idx);
    }

    let root_idx = lower_expr(&b.ret_expr, &mut nodes, &local_node, &mut col_cache, opts, b)?;

    // In BlockIr, the block output is always `nodes[node_count - 1]`.
    // When `prune_unused_lets == false`, an unused trailing `let` could leave `root_idx` earlier;
    // preserve exact semantics by forwarding `root_idx + 0` as the final node.
    if (root_idx as usize) + 1 != nodes.len() {
        let z = emit_node(&mut nodes, ExprNode::Const(0), b)?;
        let _ = emit_node(&mut nodes, ExprNode::Add(root_idx, z), b)?;
    }

    if nodes.is_empty() {
        return Err(Diagnostic::error(
            "E0302",
            format!("block `{}` lowered to 0 IR nodes", b.name),
            b.span,
        ));
    }
    if nodes.len() > b.budget {
        return Err(Diagnostic::error(
            "E0301",
            format!(
                "BudgetExceeded: block `{}` lowered to {} IR nodes, exceeding declared `budget <= {}`",
                b.name,
                nodes.len(),
                b.budget
            ),
            b.span,
        ));
    }

    let mut arr = [ExprNode::Const(0); MAX_NODES];
    let mut ir_read_mask = 0u8;
    for (i, &n) in nodes.iter().enumerate() {
        arr[i] = n;
        if let ExprNode::ReadCol(c) = n {
            ir_read_mask |= 1u8 << c;
        }
    }

    if (ir_read_mask & !b.declared_read_mask) != 0 {
        return Err(Diagnostic::error(
            "E0303",
            format!(
                "internal lowering invariant violated: block `{}` IR read_mask {ir_read_mask:#04x} exceeds declared_read_mask {:#04x}",
                b.name, b.declared_read_mask
            ),
            b.span,
        ));
    }

    BlockIr::new(
        arr,
        nodes.len(),
        ir_read_mask,
        b.write_col,
        b.domain_id,
        b.cap_mask,
    )
    .map_err(|e| {
        Diagnostic::error(
            "E0303",
            format!(
                "verified Gate 8 BlockIr::new rejected block `{}`: {}",
                b.name,
                fmt_ir_reject_local(e)
            ),
            b.span,
        )
    })
}

fn emit_node(
    nodes: &mut Vec<ExprNode>,
    node: ExprNode,
    b: &ResolvedBlock,
) -> Result<u8, Diagnostic> {
    if nodes.len() >= MAX_NODES {
        return Err(Diagnostic::error(
            "E0302",
            format!(
                "NodeCapacityExceeded: block `{}` exceeds MAX_NODES ({MAX_NODES})",
                b.name
            ),
            b.span,
        ));
    }
    let idx = nodes.len() as u8;
    nodes.push(node);
    Ok(idx)
}

fn lower_expr(
    expr: &ResolvedExpr,
    nodes: &mut Vec<ExprNode>,
    local_node: &[Option<u8>],
    col_cache: &mut [Option<u8>; MAX_COLS],
    opts: LowerOptions,
    b: &ResolvedBlock,
) -> Result<u8, Diagnostic> {
    match expr {
        ResolvedExpr::IntLit(v) => emit_node(nodes, ExprNode::Const(*v), b),
        ResolvedExpr::ColRef(c) | ResolvedExpr::CurrColRef(c) | ResolvedExpr::PrevColRef(c) => {
            if opts.dedup_reads {
                if let Some(cached) = col_cache[*c as usize] {
                    return Ok(cached);
                }
            }
            let idx = emit_node(nodes, ExprNode::ReadCol(*c), b)?;
            if opts.dedup_reads {
                col_cache[*c as usize] = Some(idx);
            }
            Ok(idx)
        }
        ResolvedExpr::LocalRef(id) => Ok(local_node[*id].expect("referenced local must be lowered")),
        ResolvedExpr::Unary { op, expr: inner } => match (op, inner.as_ref()) {
            (UnaryOp::Neg, ResolvedExpr::IntLit(v)) => {
                emit_node(nodes, ExprNode::Const(0u64.wrapping_sub(*v)), b)
            }
            (UnaryOp::BitNot, ResolvedExpr::IntLit(v)) => {
                emit_node(nodes, ExprNode::Const(!*v), b)
            }
            (UnaryOp::Neg, _) => {
                // -e => 0 - e
                let z = emit_node(nodes, ExprNode::Const(0), b)?;
                let a = lower_expr(inner, nodes, local_node, col_cache, opts, b)?;
                emit_node(nodes, ExprNode::Sub(z, a), b)
            }
            (UnaryOp::BitNot, _) => {
                // ~e => e ^ u64::MAX
                let a = lower_expr(inner, nodes, local_node, col_cache, opts, b)?;
                let m = emit_node(nodes, ExprNode::Const(u64::MAX), b)?;
                emit_node(nodes, ExprNode::Xor(a, m), b)
            }
        },
        ResolvedExpr::Binary { op, lhs, rhs } => {
            let a = lower_expr(lhs, nodes, local_node, col_cache, opts, b)?;
            let r = lower_expr(rhs, nodes, local_node, col_cache, opts, b)?;
            match op {
                BinOp::Add => emit_node(nodes, ExprNode::Add(a, r), b),
                BinOp::Sub => emit_node(nodes, ExprNode::Sub(a, r), b),
                BinOp::Mul => emit_node(nodes, ExprNode::Mul(a, r), b),
                BinOp::Xor => emit_node(nodes, ExprNode::Xor(a, r), b),
                BinOp::And => emit_node(nodes, ExprNode::And(a, r), b),
                BinOp::Or => emit_node(nodes, ExprNode::Or(a, r), b),
                BinOp::Eq => emit_node(nodes, ExprNode::Eq(a, r), b),
                BinOp::Ne => {
                    let eq = emit_node(nodes, ExprNode::Eq(a, r), b)?;
                    let z = emit_node(nodes, ExprNode::Const(0), b)?;
                    emit_node(nodes, ExprNode::Eq(eq, z), b)
                }
                BinOp::Lt => emit_node(nodes, ExprNode::Lt(a, r), b),
                BinOp::Gt => emit_node(nodes, ExprNode::Lt(r, a), b),
                BinOp::Le => {
                    let gt = emit_node(nodes, ExprNode::Lt(r, a), b)?;
                    let z = emit_node(nodes, ExprNode::Const(0), b)?;
                    emit_node(nodes, ExprNode::Eq(gt, z), b)
                }
                BinOp::Ge => {
                    let lt = emit_node(nodes, ExprNode::Lt(a, r), b)?;
                    let z = emit_node(nodes, ExprNode::Const(0), b)?;
                    emit_node(nodes, ExprNode::Eq(lt, z), b)
                }
                BinOp::Shl | BinOp::Shr | BinOp::Sar => {
                    unreachable!("shifts are lowered via ResolvedExpr::ShiftImm")
                }
            }
        }
        ResolvedExpr::ShiftImm { op, expr: inner, imm } => {
            let a = lower_expr(inner, nodes, local_node, col_cache, opts, b)?;
            let node = match op {
                ShiftKind::Shl => ExprNode::Shl(a, *imm),
                ShiftKind::Shr => ExprNode::Shr(a, *imm),
                ShiftKind::Sar => ExprNode::Sar(a, *imm),
            };
            emit_node(nodes, node, b)
        }
        ResolvedExpr::Builtin { kind, args } => match kind {
            BuiltinKind::Select => {
                let c = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let t = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let f = lower_expr(&args[2], nodes, local_node, col_cache, opts, b)?;
                emit_node(nodes, ExprNode::Select(c, t, f), b)
            }
            BuiltinKind::Slt => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                emit_node(nodes, ExprNode::Slt(a, r), b)
            }
            BuiltinKind::Sgt => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                emit_node(nodes, ExprNode::Slt(r, a), b)
            }
            BuiltinKind::Sle => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let gt = emit_node(nodes, ExprNode::Slt(r, a), b)?;
                let z = emit_node(nodes, ExprNode::Const(0), b)?;
                emit_node(nodes, ExprNode::Eq(gt, z), b)
            }
            BuiltinKind::Sge => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let lt = emit_node(nodes, ExprNode::Slt(a, r), b)?;
                let z = emit_node(nodes, ExprNode::Const(0), b)?;
                emit_node(nodes, ExprNode::Eq(lt, z), b)
            }
            BuiltinKind::Min => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let c = emit_node(nodes, ExprNode::Lt(a, r), b)?;
                emit_node(nodes, ExprNode::Select(c, a, r), b)
            }
            BuiltinKind::Max => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let c = emit_node(nodes, ExprNode::Lt(r, a), b)?;
                emit_node(nodes, ExprNode::Select(c, a, r), b)
            }
            BuiltinKind::Smin => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let c = emit_node(nodes, ExprNode::Slt(a, r), b)?;
                emit_node(nodes, ExprNode::Select(c, a, r), b)
            }
            BuiltinKind::Smax => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let c = emit_node(nodes, ExprNode::Slt(r, a), b)?;
                emit_node(nodes, ExprNode::Select(c, a, r), b)
            }
            BuiltinKind::Abs => {
                let x = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let z = emit_node(nodes, ExprNode::Const(0), b)?;
                let neg_x = emit_node(nodes, ExprNode::Sub(z, x), b)?;
                let is_neg = emit_node(nodes, ExprNode::Slt(x, z), b)?;
                emit_node(nodes, ExprNode::Select(is_neg, neg_x, x), b)
            }
            BuiltinKind::Clamp => {
                let x = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let lo = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let hi = lower_expr(&args[2], nodes, local_node, col_cache, opts, b)?;
                let c1 = emit_node(nodes, ExprNode::Lt(lo, x), b)?;
                let m = emit_node(nodes, ExprNode::Select(c1, x, lo), b)?;
                let c2 = emit_node(nodes, ExprNode::Lt(m, hi), b)?;
                emit_node(nodes, ExprNode::Select(c2, m, hi), b)
            }
            BuiltinKind::Sclamp => {
                let x = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let lo = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let hi = lower_expr(&args[2], nodes, local_node, col_cache, opts, b)?;
                let c1 = emit_node(nodes, ExprNode::Slt(lo, x), b)?;
                let m = emit_node(nodes, ExprNode::Select(c1, x, lo), b)?;
                let c2 = emit_node(nodes, ExprNode::Slt(m, hi), b)?;
                emit_node(nodes, ExprNode::Select(c2, m, hi), b)
            }
            BuiltinKind::Q16Mul => {
                let a = lower_expr(&args[0], nodes, local_node, col_cache, opts, b)?;
                let r = lower_expr(&args[1], nodes, local_node, col_cache, opts, b)?;
                let prod = emit_node(nodes, ExprNode::Mul(a, r), b)?;
                emit_node(nodes, ExprNode::Sar(prod, 16), b)
            }
        },
    }
}

fn compute_live_lets(b: &ResolvedBlock, prune: bool) -> Vec<bool> {
    if !prune {
        return vec![true; b.lets.len()];
    }
    let mut live = vec![false; b.lets.len()];
    mark_used_locals(&b.ret_expr, &mut live);
    // Reverse walk propagates liveness transitively through acyclic `let` dependencies
    for i in (0..b.lets.len()).rev() {
        if live[i] {
            mark_used_locals(&b.lets[i].rhs, &mut live);
        }
    }
    live
}

fn mark_used_locals(expr: &ResolvedExpr, live: &mut [bool]) {
    match expr {
        ResolvedExpr::IntLit(_) | ResolvedExpr::ColRef(_) | ResolvedExpr::CurrColRef(_) | ResolvedExpr::PrevColRef(_) => {}
        ResolvedExpr::LocalRef(id) => live[*id] = true,
        ResolvedExpr::Unary { expr: inner, .. } => mark_used_locals(inner, live),
        ResolvedExpr::Binary { lhs, rhs, .. } => {
            mark_used_locals(lhs, live);
            mark_used_locals(rhs, live);
        }
        ResolvedExpr::ShiftImm { expr: inner, .. } => mark_used_locals(inner, live),
        ResolvedExpr::Builtin { args, .. } => {
            for a in args {
                mark_used_locals(a, live);
            }
        }
    }
}

/// Compute exact live intervals `[def, last_use]` for each node in `b`, with synthetic root
/// `last_use[node_count - 1] = node_count` (Stage B1 regalloc preparation & `blockc dump`).
pub fn compute_live_intervals(b: &BlockIr) -> Vec<(usize, usize)> {
    let n = b.node_count();
    let mut last_use: Vec<usize> = (0..n).collect();
    if n > 0 {
        last_use[n - 1] = n; // synthetic output store use
    }
    for i in 0..n {
        if let Some(node) = b.node_at(i) {
            match node {
                ExprNode::Const(_) | ExprNode::ReadCol(_) => {}
                ExprNode::Add(a, c)
                | ExprNode::Sub(a, c)
                | ExprNode::Mul(a, c)
                | ExprNode::Xor(a, c)
                | ExprNode::And(a, c)
                | ExprNode::Or(a, c)
                | ExprNode::Eq(a, c)
                | ExprNode::Lt(a, c)
                | ExprNode::Slt(a, c) => {
                    let ai = a as usize;
                    let ci = c as usize;
                    if ai < n && i > last_use[ai] {
                        last_use[ai] = i;
                    }
                    if ci < n && i > last_use[ci] {
                        last_use[ci] = i;
                    }
                }
                ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => {
                    let ai = a as usize;
                    if ai < n && i > last_use[ai] {
                        last_use[ai] = i;
                    }
                }
                ExprNode::Select(c, t, f) => {
                    for u in [c as usize, t as usize, f as usize] {
                        if u < n && i > last_use[u] {
                            last_use[u] = i;
                        }
                    }
                }
            }
        }
    }
    (0..n).map(|i| (i, last_use[i])).collect()
}

/// Check the explicit 3-part adjacent fusion guard from spec §5.1 step 5 before invoking
/// Verus-verified `fuse_adjacent_in_beat`:
///   1. `A.write_col != B.write_col`,
///   2. `A.write_col` is NOT in `derived_observer_view(ctx)`,
///   3. `(A.read_mask & (1 << B.write_col)) == 0` (prevents `col0->col1` + `col1->col0` self-overlap).
pub fn can_fuse_adjacent(
    beat_blocks: &[BlockIr],
    idx: usize,
    exported_mask: u8,
    effective_pre_mask: u8,
) -> (bool, SystemContext) {
    if idx + 1 >= beat_blocks.len() {
        return (
            false,
            SystemContext {
                exported_mask,
                pre_mask: effective_pre_mask,
                other_readers_mask: 0,
            },
        );
    }
    let ctx = derive_system_context(beat_blocks, idx, idx + 1, exported_mask, effective_pre_mask);
    let a = &beat_blocks[idx];
    let b = &beat_blocks[idx + 1];
    let obs = ctx.exported_mask | ctx.pre_mask | ctx.other_readers_mask;
    let a_wbit = 1u8 << a.write_col();
    let b_wbit = 1u8 << b.write_col();
    let ok = a.domain_id() == b.domain_id()
        && a.cap_mask() == b.cap_mask()
        && a.write_col() != b.write_col()
        && (a_wbit & obs) == 0
        && (a.read_mask() & b_wbit) == 0
        && (b.read_mask() & a_wbit) != 0;
    (ok, ctx)
}

pub struct CompiledBeatStep {
    pub label: String,
    pub ir: BlockIr,
    pub emitted: EmittedBlock,
    pub was_fused: bool,
    /// When `was_fused`, the dead intermediate column written by producer `A` that fusion legally eliminated.
    pub eliminated_write_col: Option<u8>,
}

/// Compile a beat with greedy verified adjacent fusion (`compile_fused_adjacent_x86`)
/// and per-block verified optimization (`optimize_block` + `emit_block_x86`).
pub fn compile_beat(
    prog: &LoweredProgram,
    beat: &ResolvedBeat,
    enable_opt: bool,
    enable_fuse: bool,
) -> Result<Vec<CompiledBeatStep>, String> {
    compile_beat_with_observers(prog, beat, 0, enable_opt, enable_fuse)
}

/// Like `compile_beat`, while also marking `extra_observer_mask` columns as observed
/// so callers such as all-fields `trace` never eliminate recorded intermediate columns.
pub fn compile_beat_with_observers(
    prog: &LoweredProgram,
    beat: &ResolvedBeat,
    extra_observer_mask: u8,
    enable_opt: bool,
    enable_fuse: bool,
) -> Result<Vec<CompiledBeatStep>, String> {
    let beat_idx = prog
        .beats
        .iter()
        .position(|b| b.name == beat.name)
        .ok_or_else(|| format!("beat `{}` not found in lowered program", beat.name))?;
    let lowered_steps = prog.steps_for_beat(beat_idx);
    let raw_blocks: Vec<BlockIr> = lowered_steps.iter().map(|s| s.ir).collect();
    let names: Vec<&str> = lowered_steps.iter().map(|s| s.name.as_str()).collect();
    let observed_exports = beat.exported_mask | extra_observer_mask;

    let mut out = Vec::new();
    let mut i = 0usize;
    while i < raw_blocks.len() {
        if enable_fuse && i + 1 < raw_blocks.len() {
            let (eligible, _) = can_fuse_adjacent(
                &raw_blocks,
                i,
                observed_exports,
                beat.effective_pre_mask,
            );
            if eligible {
                if enable_opt {
                    if let Ok((fused_ir, eb)) = compile_fused_adjacent_x86(
                        &raw_blocks,
                        i,
                        observed_exports,
                        beat.effective_pre_mask,
                    ) {
                        out.push(CompiledBeatStep {
                            label: format!("fused_opt({} + {})", names[i], names[i + 1]),
                            ir: fused_ir,
                            emitted: eb,
                            was_fused: true,
                            eliminated_write_col: Some(raw_blocks[i].write_col()),
                        });
                        i += 2;
                        continue;
                    }
                } else if let Ok(fused_ir) = fuse_adjacent_in_beat(
                    &raw_blocks,
                    i,
                    observed_exports,
                    beat.effective_pre_mask,
                ) {
                    let eb = emit_block_x86(&fused_ir);
                    out.push(CompiledBeatStep {
                        label: format!("fused_raw({} + {})", names[i], names[i + 1]),
                        ir: fused_ir,
                        emitted: eb,
                        was_fused: true,
                        eliminated_write_col: Some(raw_blocks[i].write_col()),
                    });
                    i += 2;
                    continue;
                }
            }
        }

        let (ir, eb) = if enable_opt {
            optimize_block_x86(&raw_blocks[i])
        } else {
            let r = raw_blocks[i];
            let e = emit_block_x86(&r);
            (r, e)
        };
        out.push(CompiledBeatStep {
            label: if enable_opt {
                format!("opt({})", names[i])
            } else {
                names[i].to_string()
            },
            ir,
            emitted: eb,
            was_fused: false,
            eliminated_write_col: None,
        });
        i += 1;
    }

    Ok(out)
}

/// Format a human-readable column list from an 8-bit mask using schema names.
pub fn format_col_mask(schema: &ResolvedSchema, mask: u8) -> String {
    let mut parts = Vec::new();
    for c in 0..MAX_COLS {
        if ((mask >> (c as u8)) & 1) != 0 {
            match &schema.col_names[c] {
                Some(name) => parts.push(format!("{name}(@{c})")),
                None => parts.push(format!("col{c}")),
            }
        }
    }
    if parts.is_empty() {
        "none".into()
    } else {
        parts.join(", ")
    }
}

/// Print an unforgeable Permission Card derived strictly from verified `BlockIr` masks.
pub fn print_permission_card(prog: &LoweredProgram) {
    let mut total_reads = 0u8;
    let mut total_writes = 0u8;
    let mut total_caps = 0u8;
    let mut max_row_ops = 0usize;
    let mut sum_row_ops = 0usize;

    for b in &prog.blocks {
        total_reads |= b.ir.read_mask();
        total_writes |= 1u8 << b.ir.write_col();
        total_caps |= b.ir.cap_mask();
        max_row_ops = max_row_ops.max(b.ir.node_count());
        sum_row_ops += b.ir.node_count();
    }
    for steps in &prog.beat_steps {
        for s in steps {
            total_reads |= s.ir.read_mask();
            total_writes |= 1u8 << s.ir.write_col();
            total_caps |= s.ir.cap_mask();
            max_row_ops = max_row_ops.max(s.ir.node_count());
        }
    }

    let kind_label = if prog.schema.is_table { "table" } else { "schema" };
    println!("=== Verified Permission Card ({kind_label} `{}`) ===", prog.schema.name);
    println!("  Network / Syscalls / Heap : NONE (pure total v0 compute)");
    println!("  Reads                     : {}", format_col_mask(&prog.schema, total_reads));
    println!("  Writes                    : {}", format_col_mask(&prog.schema, total_writes));
    println!("  Exported (Observable)     : {}", format_col_mask(&prog.schema, prog.schema.exported_mask));
    println!("  Declared Carry (`pre`)    : {}", format_col_mask(&prog.schema, prog.schema.pre_mask));
    let shadow_list: Vec<String> = (0..MAX_COLS)
        .filter_map(|s| {
            prog.schema.shadow_of[s].map(|lc| {
                let lname = prog.schema.col_names[lc as usize].as_deref().unwrap_or("col");
                format!("{lname}(@{lc}) -> __next_{lname}(@{s})")
            })
        })
        .collect();
    if !shadow_list.is_empty() {
        println!("  Auto Double-Buffer Slots  : {}", shadow_list.join(", "));
    }
    println!("  Capability Footprint      : {} ({total_caps:#04x})", format_col_mask(&prog.schema, total_caps));
    println!(
        "  Blocks / Work Bound       : {} block(s), max {max_row_ops} ops/row, sum {sum_row_ops} ops/row (<= {MAX_NODES}/block)",
        prog.blocks.len()
    );
    for (bi, bt) in prog.beats.iter().enumerate() {
        let phys_steps = prog.steps_for_beat(bi);
        let beat_ops: usize = phys_steps.iter().map(|s| s.ir.node_count()).sum();
        println!(
            "  Beat `{}`                 : {} logical / {} physical step(s) ({beat_ops} ops/row), rbw={}, written={}, auto-carry={}, effective_pre={}",
            bt.name,
            bt.step_block_indices.len(),
            phys_steps.len(),
            format_col_mask(&prog.schema, bt.rbw_mask),
            format_col_mask(&prog.schema, bt.written_mask),
            format_col_mask(&prog.schema, bt.carry_mask),
            format_col_mask(&prog.schema, bt.effective_pre_mask),
        );
    }
}

pub fn fmt_ir_reject_local(r: IrReject) -> &'static str {
    match r {
        IrReject::EmptyOrOverflowNodes => "EmptyOrOverflowNodes",
        IrReject::InvalidWriteCol => "InvalidWriteCol",
        IrReject::ReadWriteOverlap => "ReadWriteOverlap",
        IrReject::UnauthorizedFootprint => "UnauthorizedFootprint",
        IrReject::InvalidNodeRef => "InvalidNodeRef",
        IrReject::UnauthorizedReadCol => "UnauthorizedReadCol",
        IrReject::InvalidShiftImm => "InvalidShiftImm",
    }
}

#[allow(dead_code)]
pub fn fmt_fusion_reject_local(r: FusionReject) -> &'static str {
    match r {
        FusionReject::DomainMismatch => "DomainMismatch",
        FusionReject::CapMismatch => "CapMismatch",
        FusionReject::WriteColCollision => "WriteColCollision",
        FusionReject::NotDataDependent => "NotDataDependent",
        FusionReject::IntermediateObserved => "IntermediateObserved",
        FusionReject::SelfCycleReadWrite => "SelfCycleReadWrite",
        FusionReject::NodeCapacityExceeded => "NodeCapacityExceeded",
        FusionReject::InvalidBeatIndex => "InvalidBeatIndex",
    }
}
