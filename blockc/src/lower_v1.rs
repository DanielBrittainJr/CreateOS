//! SourceBeat lowering. Logical reads stay distinct until region assignment.
//! Only the final chunk can publish a scalar. No register survives a chunk boundary.
use crate::ast::{BeatScalarAgg, BinOp, ColType, ProgramAst, TopItem, UnaryOp};
use crate::resolve::{resolve_source_v1, BuiltinKind as K, ResolvedExpr as E, ResolvedLet};
use crate::span::{Diagnostic, Span};
use beat_pub::{MAX_PUB_COLS, MAX_PUB_ROWS};
use block_emit_v1::{emit_v1_ring3, EmitV1Err, EmittedV1Block, MAX_V1_EMIT_OPS};
use block_ir_v1::{
    certify_prog_v1_checked, BinOpV1 as B, OpV1 as Op, RedOp, RegionDesc, UnOpV1 as U, MAX_REGIONS,
};

pub const EXPORT_REG: u8 = 31;
pub const Q16_MODE: &str = "q16=wide-v1";

pub struct SourceBeatCol {
    pub name: String,
    pub ty: ColType,
    pub ro_region: Option<u8>,
    pub out_region: u8,
}

pub struct CompiledV1Chunk {
    pub range: std::ops::Range<usize>,
    pub emitted: EmittedV1Block,
}

pub struct CompiledSourceBeatV1 {
    pub name: String,
    pub cols: Vec<SourceBeatCol>,
    pub scalar_export: Option<String>,
    pub ro_input_mask: u16,
    pub original: Option<Vec<Op>>,
    pub whole_ops: Vec<Op>,
    pub chunks: Vec<CompiledV1Chunk>,
    pub program_digest: [u8; 32],
    // Certified at the publisher's maximum row count. Runtime rechecks the actual shape.
    pub work_bound: u64,
    pub model_parallel_span: u64,
}

pub fn regions(n: usize) -> [RegionDesc; MAX_REGIONS] {
    std::array::from_fn(|i| RegionDesc { offset: i * n, len: n })
}

// Check the selected beat before liveness can discard any expression. Follow
// local definitions once at their binding sites, including dead chains.
fn validate_body(lets: &[ResolvedLet], result: &E, span: Span) -> Result<(), Diagnostic> {
    fn check(expr: &E, span: Span) -> Result<(), Diagnostic> {
        match expr {
            E::ShiftImm { .. } | E::Binary { op: BinOp::Shl | BinOp::Shr | BinOp::Sar, .. } => {
                Err(Diagnostic::error("E0402", "Ring-3 v1 does not support shifts", span))
            }
            E::ColRef(_) => Err(Diagnostic::error("E0408", "legacy physical column in v1 beat", span)),
            E::Unary { expr, .. } => check(expr, span),
            E::Binary { lhs, rhs, .. } => {
                check(lhs, span)?;
                check(rhs, span)
            }
            E::Builtin { args, .. } => args.iter().try_for_each(|arg| check(arg, span)),
            E::CurrColRef(_) | E::PrevColRef(_) | E::LocalRef(_) | E::IntLit(_) => Ok(()),
        }
    }
    for binding in lets {
        check(&binding.rhs, span)?;
    }
    check(result, span)
}

// Plan the live expression trees once. All maps are pure and total. Each
// operator has at most three children, so sorting the children is O(1) per node.
struct Plan<'a> {
    expr: &'a E,
    need: usize,
    children: Vec<(usize, Plan<'a>)>,
}

impl<'a> Plan<'a> {
    fn new(expr: &'a E, uses: &mut [usize], previous: &mut u8) -> Self {
        let mut children = Vec::new();
        let mut child = |index, e| children.push((index, Self::new(e, uses, previous)));
        match expr {
            E::LocalRef(i) => uses[*i] += 1,
            E::PrevColRef(c) => *previous |= 1 << c,
            E::Unary { expr, .. } | E::ShiftImm { expr, .. } => child(0, expr.as_ref()),
            E::Binary { lhs, rhs, .. } => {
                child(0, lhs.as_ref());
                child(1, rhs.as_ref());
            }
            E::Builtin { args, .. } => {
                for (i, arg) in args.iter().enumerate() {
                    child(i, arg);
                }
            }
            E::CurrColRef(_) | E::ColRef(_) | E::IntLit(_) => {}
        }
        let held = children.iter().filter(|(_, c)| c.need > 0).count();
        // Inputs and locals already have storage. A map can reuse its last
        // consumed operand. Min/max also need a comparison while both operands
        // are live, and abs keeps a negated copy for that comparison.
        let mut need = match expr {
            E::CurrColRef(_) | E::PrevColRef(_) | E::LocalRef(_) => 0,
            E::Builtin { kind: K::Abs, .. } => held + 2,
            E::Builtin { kind: K::Min | K::Max | K::Smin | K::Smax, .. } => held + 1,
            E::Builtin { kind: K::Clamp | K::Sclamp, .. } => {
                (held + 1).max(2 + usize::from(children[2].1.need > 0))
            }
            _ => 1,
        };
        children.sort_by_key(|(_, c)| std::cmp::Reverse(c.need));
        for (i, (_, c)) in children.iter().enumerate() {
            if c.need > 0 {
                need = need.max(i + c.need);
            }
        }
        Self { expr, need, children }
    }
}

struct Body<'a> {
    bindings: Vec<Option<(Plan<'a>, usize)>>,
    result: Plan<'a>,
    previous: u8,
}

impl<'a> Body<'a> {
    fn new(lets: &'a [ResolvedLet], expr: &'a E) -> Self {
        let mut uses = vec![0; lets.len()];
        let mut previous = 0;
        let result = Plan::new(expr, &mut uses, &mut previous);
        // A let can refer only to earlier lets. Walk backwards so dead chains
        // never contribute reads, scratch pressure or operations.
        let mut bindings = Vec::with_capacity(lets.len());
        for (i, l) in lets.iter().enumerate().rev() {
            let n = uses[i];
            bindings.push((n != 0).then(|| (Plan::new(&l.rhs, &mut uses, &mut previous), n)));
        }
        bindings.reverse();
        Self { bindings, result, previous }
    }
}

pub fn compile_source_beat_v1(
    ast: &ProgramAst,
    beat_name: Option<&str>,
) -> Result<CompiledSourceBeatV1, Diagnostic> {
    compile_with_cache(ast, beat_name, None)
}

pub fn compile_source_beat_v1_opt(
    ast: &ProgramAst, beat_name: Option<&str>,
) -> Result<CompiledSourceBeatV1, Diagnostic> {
    compile_with_cache(ast, beat_name, Some(&mut crate::rewrite_v1::RewriteCacheSet::default()))
}

pub fn compile_with_cache(
    ast: &ProgramAst, beat_name: Option<&str>, cache: Option<&mut crate::rewrite_v1::RewriteCacheSet>,
) -> Result<CompiledSourceBeatV1, Diagnostic> {
    let p = resolve_source_v1(ast)?;
    compile_resolved(ast, &p, beat_name, cache)
}

// Keep validation at the resolver boundary so malformed physical references
// are rejected even in dead bindings and scalar exports.
pub fn compile_resolved(
    ast: &ProgramAst, p: &crate::resolve::ResolvedProgram, beat_name: Option<&str>,
    cache: Option<&mut crate::rewrite_v1::RewriteCacheSet>,
) -> Result<CompiledSourceBeatV1, Diagnostic> {
    let beat = match beat_name {
        Some(name) => p.beats.iter().find(|b| b.name == name),
        None if p.beats.len() == 1 => p.beats.first(),
        _ => None,
    }
    .ok_or_else(|| {
        Diagnostic::error("E0218", "select one declared beat with --beat NAME", Span::default())
    })?;
    let span = beat
        .scalar_export_span
        .or_else(|| beat.step_block_indices.first().map(|&i| p.blocks[i].span))
        .unwrap_or_default();
    if !p.schema.is_table || !(1..=MAX_PUB_COLS).contains(&p.schema.name_to_col.len()) {
        return Err(Diagnostic::error("E0202", "run-v1 needs one table with 1..=8 columns", span));
    }
    // The resolver indexes blocks in source order. Use the original clauses
    // so explicit defaults (domain 0 or a full-size budget) are visible too.
    let declarations: Vec<_> = ast
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Block(b) => Some(b),
            _ => None,
        })
        .collect();
    let mut ro = !beat.written_mask;
    for &idx in &beat.step_block_indices {
        let b = &p.blocks[idx];
        if !b.is_v1 {
            return Err(Diagnostic::error("E0230", "run-v1 needs for-each blocks", b.span));
        }
        let decl = declarations[idx];
        if let Some((domain, at)) = decl.domain {
            return Err(Diagnostic::error(
                "E0406",
                format!("run-v1 cannot enforce explicit domain {domain} on block `{}`", b.name),
                at,
            ));
        }
        if let Some((budget, at)) = decl.budget {
            return Err(Diagnostic::error(
                "E0407",
                format!("run-v1 cannot enforce budget <= {budget} on block `{}`", b.name),
                at,
            ));
        }
        validate_body(&b.lets, &b.ret_expr, b.span)?;
        ro |= b.v1_read_prev_mask;
    }
    if let Some(ex) = &beat.scalar_body {
        validate_body(&ex.lets, &ex.expr, span)?;
    }
    let export = beat.scalar_body.as_ref().map(|ex| Body::new(&ex.lets, &ex.expr));
    if let Some(body) = &export {
        ro |= body.previous;
    }

    let mut start = [None; MAX_PUB_COLS];
    let mut end = [0; MAX_PUB_COLS];
    let mut next = 0u8;
    for (i, name) in p.schema.col_names.iter().enumerate() {
        if name.is_some() && ro & (1 << i) != 0 {
            start[i] = Some(next);
            next += 1;
        }
    }
    let ro_input_mask = (1u16 << next) - 1;
    let mut cols = Vec::new();
    for (i, name) in p.schema.col_names.iter().enumerate() {
        let Some(name) = name else { continue };
        end[i] = if beat.written_mask & (1 << i) != 0 {
            next += 1;
            next - 1
        } else {
            start[i].expect("carried column has a start region")
        };
        cols.push(SourceBeatCol {
            name: name.clone(),
            ty: p.schema.col_types[i],
            ro_region: start[i],
            out_region: end[i],
        });
    }
    let mut lower = Lower {
        ops: Vec::new(),
        start,
        end,
        free: (next..MAX_REGIONS as u8).rev().collect(),
        locals: Vec::new(),
        refs: [0; MAX_REGIONS],
        span,
    };
    for &idx in &beat.step_block_indices {
        let b = &p.blocks[idx];
        lower.span = b.span;
        let dst = end[b.v1_logical_write_col as usize];
        let val = lower.body(Body::new(&b.lets, &b.ret_expr), Some(dst))?;
        if val.id != dst {
            lower.ops.push(Op::MapUn { dst, op: U::Copy, src: val.id });
        }
        lower.release(val);
    }
    if let (Some(ex), Some(body)) = (&beat.scalar_body, export) {
        lower.span = span;
        let mut v = lower.body(body, None)?;
        if ex.agg == BeatScalarAgg::CountRows && !v.boolean {
            v = lower.un(U::LogNot, v, None)?;
            v = lower.un(U::LogNot, v, None)?;
        }
        lower.ops.push(Op::Reduce { dst_reg: EXPORT_REG, src: v.id, op: RedOp::Add });
        lower.release(v);
    }
    let whole_ops = lower.ops;
    if whole_ops.is_empty() {
        return Err(Diagnostic::error("E0401", "beat has no executable steps or export", span));
    }
    let cert = certify_prog_v1_checked(&whole_ops, &regions(MAX_PUB_ROWS), MAX_REGIONS * MAX_PUB_ROWS)
        .map_err(|_| Diagnostic::error("E0403", "IR v1 program failed certification", span))?;
    let chunks = partition(&whole_ops, ro_input_mask, beat.scalar_body.is_some(), span)?;

    let mut original = None;
    let contract = contract_for(&cols, ro_input_mask, beat.scalar_body.is_some(), MAX_PUB_ROWS);
    check_f2(&cols, contract.obs_mask, span)?;
    let opt = cache.and_then(|cache| cache.optimize(&whole_ops, &contract, &chunks, cert.work_bound, span));
    let (whole_ops, chunks, work_bound, model_parallel_span) = match opt {
        Some(result) => { original = Some(whole_ops); result }
        None => (whole_ops, chunks, cert.work_bound, cert.model_parallel_span),
    };

    let mut result = CompiledSourceBeatV1 {
        name: beat.name.clone(),
        cols,
        scalar_export: beat.scalar_export_name.clone(),
        ro_input_mask,
        whole_ops,
        chunks,
        program_digest: [0; 32],
        original,
        work_bound,
        model_parallel_span,
    };
    result.program_digest = beat_digest(&result);
    Ok(result)
}

pub fn beat_digest(p: &CompiledSourceBeatV1) -> [u8;32] {
    // Fixed-width hashes in execution order, including the chunk count and region layout.
    let mut data = b"SourceBeat/v1\0".to_vec();
    data.extend_from_slice(Q16_MODE.as_bytes());
    data.push(0);
    data.extend_from_slice(p.name.as_bytes());
    data.push(0);
    data.extend_from_slice(&p.ro_input_mask.to_be_bytes());
    data.extend_from_slice(&(p.chunks.len() as u32).to_be_bytes());
    for col in &p.cols {
        data.extend_from_slice(col.ty.as_str().as_bytes());
        data.push(0);
        data.extend_from_slice(col.name.as_bytes());
        data.extend_from_slice(&[0, col.ro_region.unwrap_or(255), col.out_region]);
    }
    data.push(0);
    if let Some(name) = &p.scalar_export {
        data.extend_from_slice(name.as_bytes());
    }
    data.push(0);
    for chunk in &p.chunks {
        for word in chunk.emitted.sha256().words {
            data.extend_from_slice(&word.to_be_bytes());
        }
    }
    let mut program_digest = [0; 32];
    for (dst, word) in program_digest.chunks_exact_mut(4).zip(sha256::sha256_bytes(&data).words) {
        dst.copy_from_slice(&word.to_be_bytes());
    }
    program_digest
}

// A proof for fewer observations would allow DCE of a published column.
pub fn check_f2(cols: &[SourceBeatCol], obs_mask: u16, span: Span) -> Result<(), Diagnostic> {
    let mut declared_mask = 0u16;
    for col in cols {
        declared_mask |= 1u16.checked_shl(col.out_region.into())
            .ok_or_else(|| Diagnostic::error("E0409", "invalid output region", span))?;
    }
    if declared_mask & !obs_mask != 0 {
        return Err(Diagnostic::error("E0409", "F2: rewrite omits a published column", span));
    }
    Ok(())
}

pub fn contract_for(cols: &[SourceBeatCol], ro: u16, export: bool, n: usize) -> block_rewrite_v1::RwContract {
    block_rewrite_v1::RwContract {
        regions: regions(n),
        mem_len: MAX_REGIONS * n,
        nrows: n,
        ro_input_mask: ro,
        obs_mask: cols.iter().fold(0, |m, col| m | (1 << col.out_region)),
        has_obs_reg: export,
        obs_reg: EXPORT_REG,
    }
}

// Greedily take the longest legal suffix so the last chunk includes as much
// of the scalar's producer chain as possible. The emitter's exact byte and
// instruction budgets include prologue, epilogue and any final scalar store.
pub fn partition(ops: &[Op], ro: u16, export: bool, span: Span) -> Result<Vec<CompiledV1Chunk>, Diagnostic> {
    let mut chunks = Vec::new();
    let mut hi = ops.len();
    while hi > 0 {
        let mut lo = hi.saturating_sub(MAX_V1_EMIT_OPS);
        loop {
            if hi == lo {
                return Err(Diagnostic::error("E0403", "no complete operation fits in a chunk", span));
            }
            if !matches!(ops[lo], Op::Fill { .. }) {
                match emit_v1_ring3(&ops[lo..hi], ro, export && hi == ops.len(), EXPORT_REG) {
                    Ok(emitted) => {
                        chunks.push(CompiledV1Chunk { range: lo..hi, emitted });
                        hi = lo;
                        break;
                    }
                    Err(EmitV1Err::ProgramTooLarge) => {}
                    Err(_) => return Err(Diagnostic::error("E0403", "Ring-3 emitter rejected chunk", span)),
                }
            }
            lo += 1;
        }
    }
    chunks.reverse();
    Ok(chunks)
}

// Temporary references are counted through consumption, including aliases.
// Internal borrows (e.g. the min/max comparison) never consume an operand.
#[derive(Clone, Copy)]
struct Value {
    id: u8,
    temporary: bool,
    boolean: bool,
}

impl Value {
    fn borrowed(id: u8) -> Self {
        Self { id, temporary: false, boolean: false }
    }
    fn borrow(&self) -> Self {
        Self { boolean: self.boolean, ..Self::borrowed(self.id) }
    }
}

struct Lower {
    ops: Vec<Op>,
    start: [Option<u8>; MAX_PUB_COLS],
    end: [u8; MAX_PUB_COLS],
    free: Vec<u8>,
    locals: Vec<Option<Value>>,
    refs: [usize; MAX_REGIONS],
    span: Span,
}

impl Lower {
    fn body(&mut self, body: Body<'_>, dst: Option<u8>) -> Result<Value, Diagnostic> {
        debug_assert_eq!(self.refs, [0; MAX_REGIONS]);
        self.locals.clear();
        for binding in body.bindings {
            let value = if let Some((rhs, uses)) = binding {
                let v = self.expr(&rhs, None)?;
                // Transfer the RHS reference to the first use. An alias can
                // extend the lifetime of a region owned by an earlier let.
                if v.temporary {
                    self.refs[v.id as usize] += uses - 1;
                }
                Some(v)
            } else {
                None
            };
            self.locals.push(value);
        }
        self.expr(&body.result, dst)
    }

    fn release(&mut self, v: Value) -> u8 {
        if v.temporary {
            let remaining = &mut self.refs[v.id as usize];
            *remaining -= 1;
            if *remaining == 0 {
                self.free.push(v.id);
            }
        }
        v.id
    }

    fn dest(&mut self, dst: Option<u8>, boolean: bool) -> Result<Value, Diagnostic> {
        let id = match dst {
            Some(r) => r,
            None => self.free.pop().ok_or_else(|| {
                Diagnostic::error("E0401", "expression needs more than 16 live regions", self.span)
            })?,
        };
        if dst.is_none() {
            self.refs[id as usize] = 1;
        }
        Ok(Value { id, temporary: dst.is_none(), boolean })
    }

    fn un(&mut self, op: U, v: Value, dst: Option<u8>) -> Result<Value, Diagnostic> {
        let src = self.release(v);
        let out = self.dest(dst, matches!(op, U::LogNot))?;
        self.ops.push(Op::MapUn { dst: out.id, src, op });
        Ok(out)
    }

    fn bin(&mut self, op: B, x: Value, y: Value, dst: Option<u8>) -> Result<Value, Diagnostic> {
        let a = self.release(x);
        let b = self.release(y);
        let out = self.dest(dst, matches!(op, B::Eq | B::LtS | B::LtU))?;
        self.ops.push(Op::MapBin { dst: out.id, a, b, op });
        Ok(out)
    }

    fn select(&mut self, c: Value, x: Value, y: Value, dst: Option<u8>) -> Result<Value, Diagnostic> {
        let boolean = x.boolean && y.boolean;
        let cond = self.release(c);
        let t = self.release(x);
        let f = self.release(y);
        let out = self.dest(dst, boolean)?;
        self.ops.push(Op::MapSelect { dst: out.id, cond, t, f });
        Ok(out)
    }

    fn extreme(
        &mut self,
        lt: B,
        max: bool,
        a: Value,
        b: Value,
        dst: Option<u8>,
    ) -> Result<Value, Diagnostic> {
        let c = self.bin(lt, a.borrow(), b.borrow(), None)?;
        if max {
            self.select(c, b, a, dst)
        } else {
            self.select(c, a, b, dst)
        }
    }

    fn expr(&mut self, plan: &Plan<'_>, dst: Option<u8>) -> Result<Value, Diagnostic> {
        use BinOp::*;
        // Evaluate the heaviest subtree first but index by source position.
        let mut operands = [None; 3];
        for (pos, child) in &plan.children {
            operands[*pos] = Some(self.expr(child, None)?);
        }
        let arg = |i: usize| operands[i].expect("resolved operator arity");
        match plan.expr {
            E::IntLit(x) => {
                let out = self.dest(dst, false)?;
                self.ops.push(Op::SetConst { dst: 0, val: *x as i64 });
                self.ops.push(Op::Fill { dst: out.id, val_reg: 0 });
                Ok(out)
            }
            E::CurrColRef(c) => Ok(Value::borrowed(self.end[*c as usize])),
            E::PrevColRef(c) => Ok(Value::borrowed(self.start[*c as usize].expect("declared input"))),
            E::LocalRef(i) => Ok(self.locals[*i].expect("live binding")),
            E::ColRef(_) => Err(Diagnostic::error("E0408", "legacy physical column in v1 beat", self.span)),
            E::ShiftImm { .. } => {
                Err(Diagnostic::error("E0402", "Ring-3 v1 does not support shifts", self.span))
            }
            E::Unary { op, .. } => {
                let v = arg(0);
                self.un(
                    match op {
                        UnaryOp::Neg => U::Neg,
                        UnaryOp::BitNot => U::BitNot,
                    },
                    v,
                    dst,
                )
            }
            E::Binary { op, .. } => {
                let (a, b) = (arg(0), arg(1));
                let kind = match op {
                    Add => B::Add,
                    Sub => B::Sub,
                    Mul => B::Mul,
                    And => B::And,
                    Or => B::Or,
                    Xor => B::Xor,
                    Eq | Ne => B::Eq,
                    Lt | Gt | Le | Ge => B::LtU,
                    Shl | Shr | Sar => {
                        return Err(Diagnostic::error("E0402", "unsupported shift", self.span))
                    }
                };
                let (a, b) = if matches!(op, Gt | Le) { (b, a) } else { (a, b) };
                if matches!(op, Ne | Le | Ge) {
                    let c = self.bin(kind, a, b, dst)?;
                    self.un(U::LogNot, c, dst)
                } else {
                    self.bin(kind, a, b, dst)
                }
            }
            E::Builtin { kind, .. } => {
                let a = arg(0);
                if *kind == K::Abs {
                    let neg = self.un(U::Neg, a.borrow(), None)?;
                    return self.extreme(B::LtS, true, a, neg, dst);
                }
                let b = arg(1);
                match kind {
                    K::Q16Mul => self.bin(B::Q16MulWide, a, b, dst),
                    K::Select => self.select(a, b, arg(2), dst),
                    K::Slt | K::Sgt | K::Sle | K::Sge => {
                        let (a, b) = if matches!(kind, K::Sgt | K::Sle) { (b, a) } else { (a, b) };
                        let c = self.bin(B::LtS, a, b, dst)?;
                        if matches!(kind, K::Sle | K::Sge) {
                            self.un(U::LogNot, c, dst)
                        } else {
                            Ok(c)
                        }
                    }
                    K::Min | K::Max | K::Smin | K::Smax => {
                        let lt = if matches!(kind, K::Smin | K::Smax) { B::LtS } else { B::LtU };
                        self.extreme(lt, matches!(kind, K::Max | K::Smax), a, b, dst)
                    }
                    K::Clamp | K::Sclamp => {
                        let lt = if *kind == K::Sclamp { B::LtS } else { B::LtU };
                        let lo = self.extreme(lt, true, a, b, None)?;
                        self.extreme(lt, false, lo, arg(2), dst)
                    }
                    K::Abs => unreachable!(),
                }
            }
        }
    }
}
