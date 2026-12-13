//! Untrusted search. Only the independently replayed and re-emitted winner can
//! replace the baseline. None of the caches store proof verdicts or code pages.
use crate::lower_v1::{partition, CompiledV1Chunk, Q16_MODE};
use crate::span::Span;
use block_ir_v1::{certify_prog_v1_checked, BinOpV1 as B, OpV1 as Op, RedOp, UnOpV1 as U};
use block_rewrite_v1::{check_rewrite_v1, RwContract, RwHint, RwHintKind as Kind, MAX_RW_OPS};
use std::collections::BTreeMap;

const CHECKER_VERSION: &[u8] = b"CreateOS/rewrite/v1/2\0";
type Id = usize;
type Key = [u32; 8];
type Candidate = (Vec<Op>, Vec<RwHint>);
type Cost = (usize, usize, usize, u64);
#[derive(Clone, Copy)]
enum Order {
    FirstUse,
    Pressure,
}
#[derive(Default)]
enum Replay {
    #[default]
    V1,
    Differential,
    Online,
}
#[derive(Default)]
pub struct RewriteCacheSet {
    replay: Replay,
    pub online_checks: usize,
    kernel_layout: bool,
    exact: BTreeMap<Key, Candidate>,
    patterns: BTreeMap<Key, Order>,
    pub ranking: Vec<(Cost, Cost)>,
    pub pattern_hits: usize,
    pub exact_hits: usize,
    pub rejected: usize,
    pub rematerialized: usize,
}

// Fixed-width encoding, independent of compiler padding or source text.
fn key(p: &[Op], c: &RwContract, pattern: bool) -> Option<Key> {
    let mut data = CHECKER_VERSION.to_vec();
    data.extend(Q16_MODE.as_bytes());
    if pattern {
        // Number each producer, with every read pointing at its most recent
        // write. Input names and literal parameters get first-occurrence IDs.
        // Discard physical assignments, including temporary reuse decisions.
        if p.len() > MAX_RW_OPS {
            return None;
        }
        let mut names = BTreeMap::new();
        let mut literals = BTreeMap::new();
        let mut current = BTreeMap::new();
        for (i, &op) in p.iter().enumerate() {
            if names.len() > 124 {
                return None;
            }
            let mut edge = |slot: u16| {
                if let Some(&id) = current.get(&slot) {
                    return id;
                }
                let next = names.len() as u8;
                let alpha = *names.entry(slot).or_insert(next);
                // The first 128 IDs name producers, the rest name inputs.
                128 + alpha
            };
            let reg = |r: u8| 256 + r as u16;
            let dst = match op {
                Op::SetConst { dst, val } => {
                    let next = literals.len() as u8;
                    data.extend([0, *literals.entry(val).or_insert(next)]);
                    reg(dst)
                }
                Op::Fill { dst, val_reg } => {
                    data.extend([1, edge(reg(val_reg))]);
                    dst as u16
                }
                Op::MapUn { dst, op, src } => {
                    data.extend([2, op as u8, edge(src as u16)]);
                    dst as u16
                }
                Op::MapBin { dst, op, a, b } => {
                    data.extend([3, op as u8, edge(a as u16), edge(b as u16)]);
                    dst as u16
                }
                Op::MapSelect { dst, cond, t, f } => {
                    data.extend([4, edge(cond as u16), edge(t as u16), edge(f as u16)]);
                    dst as u16
                }
                Op::Reduce { dst_reg, op, src } => {
                    data.extend([5, op as u8, edge(src as u16)]);
                    reg(dst_reg)
                }
                _ => return None,
            };
            current.insert(dst, i as u8);
        }
        data.push(255);
        let mut roots: Vec<_> = current
            .iter()
            .filter_map(|(&slot, &id)| {
                if slot < 16 && bit(c.obs_mask, slot as u8) {
                    Some(id)
                } else {
                    None
                }
            })
            .collect();
        roots.sort();
        data.extend(roots);
        if c.has_obs_reg {
            data.extend([254, *current.get(&(256 + c.obs_reg as u16))?]);
        }
    } else {
        for &op in p {
            match op {
                Op::SetConst { dst, val } => {
                    data.extend([0, dst]);
                    data.extend(val.to_le_bytes());
                }
                Op::Fill { dst, val_reg } => data.extend([1, dst, val_reg]),
                Op::MapUn { dst, op, src } => data.extend([2, dst, op as u8, src]),
                Op::MapBin { dst, op, a, b } => data.extend([3, dst, op as u8, a, b]),
                Op::MapSelect { dst, cond, t, f } => data.extend([4, dst, cond, t, f]),
                Op::Reduce { dst_reg, op, src } => data.extend([5, dst_reg, op as u8, src]),
                _ => return None,
            }
        }
        data.push(255);
        for r in c.regions {
            data.extend(r.offset.to_le_bytes());
            data.extend(r.len.to_le_bytes());
        }
        data.extend(c.mem_len.to_le_bytes());
        data.extend(c.nrows.to_le_bytes());
        data.extend(c.ro_input_mask.to_le_bytes());
        data.extend(c.obs_mask.to_le_bytes());
        data.extend([c.has_obs_reg as u8, c.obs_reg]);
    }
    Some(sha256::sha256_bytes(&data).words)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Node {
    Input(u8),
    Literal(i64),
    Unary(U, Id),
    Binary(B, Id, Id),
    Select(Id, Id, Id),
}
impl Node {
    fn children(self) -> Vec<Id> {
        match self {
            Self::Input(_) | Self::Literal(_) => vec![],
            Self::Unary(_, x) => vec![x],
            Self::Binary(_, x, y) => vec![x, y],
            Self::Select(x, y, z) => vec![x, y, z],
        }
    }
}
struct Graph {
    nodes: Vec<Node>,
    outputs: Vec<(u8, Id)>,
    reduction: Option<Id>,
    hints: Vec<RwHint>,
}
fn bit(mask: u16, r: u8) -> bool {
    mask & (1 << r) != 0
}
impl Graph {
    fn build(p: &[Op], c: &RwContract) -> Option<Self> {
        let mut nodes: Vec<_> = (0..16).map(Node::Input).collect();
        let mut values: [Id; 16] = std::array::from_fn(|i| i);
        let mut registers = [None; 32];
        let mut reduction = None;
        let mut hints = vec![];
        for (i, &op) in p.iter().enumerate() {
            let mut hint = |kind| {
                hints.push(RwHint {
                    kind,
                    orig_idx: i as u16,
                    opt_idx: 0,
                })
            };
            let val = |r: u8| values.get(r as usize).copied();
            let (dst, node) = match op {
                Op::SetConst { dst, val } => {
                    *registers.get_mut(dst as usize)? = Some(val);
                    continue;
                }
                Op::Fill { dst, val_reg } => (dst, Node::Literal((*registers.get(val_reg as usize)?)?)),
                Op::MapUn {
                    dst,
                    op: U::Copy,
                    src,
                } => {
                    let id = val(src)?;
                    *values.get_mut(dst as usize)? = id;
                    hint(Kind::CopyFoldBin);
                    continue;
                }
                Op::MapUn { dst, op, src } => (dst, Node::Unary(op, val(src)?)),
                Op::MapBin { dst, op, a, b } => {
                    let (mut x, mut y) = (val(a)?, val(b)?);
                    if matches!(op, B::Q16MulWide) {
                        let folded = match (nodes[x], nodes[y]) {
                            (Node::Literal(0), _) | (_, Node::Literal(65536)) => Some(x),
                            (_, Node::Literal(0)) | (Node::Literal(65536), _) => Some(y),
                            _ => None,
                        };
                        if let Some(id) = folded {
                            *values.get_mut(dst as usize)? = id;
                            hint(Kind::Q16IdentityFold);
                            continue;
                        }
                    }
                    if x > y
                        && matches!(
                            op,
                            B::Add | B::Mul | B::Q16MulWide | B::And | B::Or | B::Xor | B::Eq
                        )
                    {
                        std::mem::swap(&mut x, &mut y);
                    }
                    (dst, Node::Binary(op, x, y))
                }
                Op::MapSelect { dst, cond, t, f } => (dst, Node::Select(val(cond)?, val(t)?, val(f)?)),
                Op::Reduce {
                    dst_reg,
                    op: RedOp::Add,
                    src,
                } => {
                    *registers.get_mut(dst_reg as usize)? = None;
                    if c.has_obs_reg && dst_reg == c.obs_reg {
                        reduction = Some(val(src)?);
                    }
                    continue;
                }
                _ => return None,
            };
            let id = if let Some(j) = nodes.iter().position(|v| *v == node) {
                hint(Kind::VersionedCse);
                j
            } else {
                nodes.push(node);
                nodes.len() - 1
            };
            *values.get_mut(dst as usize)? = id;
        }
        let outputs = (0..16)
            .filter(|&r| bit(c.obs_mask, r))
            .map(|r| (r, values[r as usize]))
            .collect();
        Some(Self {
            nodes,
            outputs,
            reduction,
            hints,
        })
    }

    fn schedule(&self, order: Order) -> Vec<Id> {
        // A postorder walk from the roots is both the mark pass and a
        // topological schedule. Visit high-pressure siblings first on retry.
        fn visit(g: &Graph, id: Id, seen: &mut [bool], list: &mut Vec<Id>, weight: &[usize]) {
            if std::mem::replace(&mut seen[id], true) {
                return;
            }
            let mut kids = g.nodes[id].children();
            kids.sort_by_key(|&k| std::cmp::Reverse(weight[k]));
            for k in kids {
                visit(g, k, seen, list, weight);
            }
            list.push(id);
        }
        let mut weights = vec![0; self.nodes.len()];
        if matches!(order, Order::Pressure) {
            for (i, n) in self.nodes.iter().enumerate() {
                let mut kids = n.children();
                kids.sort_by_key(|&k| std::cmp::Reverse(weights[k]));
                weights[i] = kids
                    .iter()
                    .enumerate()
                    .map(|(j, &k)| j + weights[k])
                    .max()
                    .unwrap_or(1);
            }
        }
        let mut list = vec![];
        let mut seen = vec![false; self.nodes.len()];
        for id in self.outputs.iter().map(|&(_, id)| id).chain(self.reduction) {
            visit(self, id, &mut seen, &mut list, &weights);
        }
        list
    }

    fn emit(&self, c: &RwContract, order: Order) -> Option<(Candidate, usize)> {
        self.emit_layout(c, order, false)
    }

    fn emit_layout(&self, c: &RwContract, order: Order, kernel: bool) -> Option<(Candidate, usize)> {
        let list = self.schedule(order);
        let mut uses = vec![0usize; self.nodes.len()];
        for &i in &list {
            for k in self.nodes[i].children() {
                uses[k] += 1;
            }
        }
        for &(_, id) in &self.outputs {
            uses[id] += 1;
        }
        if let Some(id) = self.reduction {
            uses[id] += 1;
        }
        let mut homes = vec![None; self.nodes.len()];
        for &(r, id) in &self.outputs {
            if !bit(c.ro_input_mask, r) {
                homes[id].get_or_insert(r);
            }
        }
        let mut alloc = Allocator {
            graph: self,
            home: homes,
            loc: vec![None; self.nodes.len()],
            // The kernel grants R0..R13. Borrow an as-yet unwritten output
            // only when the six private scratch pages are all busy.
            free: if kernel { 0x3fff & !c.ro_input_mask } else { !(c.ro_input_mask | c.obs_mask) },
            prefer: !c.obs_mask,
            ops: vec![],
            remat: 0,
            uses,
        };
        for &id in &list {
            if let Node::Input(r) = self.nodes[id] {
                alloc.loc[id] = Some(r);
                alloc.free &= !(1 << r);
            }
        }
        for &id in &list {
            let node = self.nodes[id];
            if matches!(node, Node::Input(_)) {
                continue;
            }
            let kids = node.children();
            let mut args = [0; 3];
            for (j, &k) in kids.iter().enumerate() {
                args[j] = alloc.ensure(k, &kids)?;
            }
            for &k in &kids {
                alloc.uses[k] -= 1;
                if alloc.uses[k] == 0 {
                    let r = alloc.loc[k].take()?;
                    if !bit(c.ro_input_mask, r) && (kernel || !bit(c.obs_mask, r)) {
                        alloc.free |= 1 << r;
                    }
                }
            }
            let dst = alloc.place(id, &[])?;
            let [a, b, f] = args;
            let op = match node {
                Node::Literal(v) => {
                    alloc.fill(dst, v);
                    continue;
                }
                Node::Unary(op, _) => Op::MapUn { dst, op, src: a },
                Node::Binary(op, ..) => Op::MapBin { dst, op, a, b },
                Node::Select(..) => Op::MapSelect {
                    dst,
                    cond: a,
                    t: b,
                    f,
                },
                Node::Input(_) => return None,
            };
            alloc.ops.push(op);
        }
        alloc.publish(c)?;
        let mut hints = self.hints.clone();
        if list.len() < self.nodes.len() {
            hints.push(RwHint {
                kind: Kind::DeadScratchElim,
                orig_idx: 0,
                opt_idx: 0,
            });
        }
        Some(((alloc.ops, hints), alloc.remat))
    }
}

struct Allocator<'a> {
    graph: &'a Graph,
    home: Vec<Option<u8>>,
    loc: Vec<Option<u8>>,
    free: u16,
    prefer: u16,
    ops: Vec<Op>,
    remat: usize,
    uses: Vec<usize>,
}
impl Allocator<'_> {
    fn place(&mut self, id: Id, pinned: &[Id]) -> Option<u8> {
        // Home is a preference. A later reader may still need its input.
        let available = self.home[id].filter(|&dst| {
            !self.loc.iter().enumerate().any(|(k, &r)| r == Some(dst) && self.uses[k] > 0)
        });
        let r = if let Some(dst) = available {
            dst
        } else if self.free & self.prefer != 0 {
            (self.free & self.prefer).trailing_zeros() as u8
        } else if self.free != 0 {
            self.free.trailing_zeros() as u8
        } else {
            // Only a private literal can be cheaply evicted. Its next user
            // will reconstruct the entire register-local pair.
            let k = (0..self.loc.len())
                .filter(|&k| {
                    self.loc[k].is_some()
                        && self.home[k].is_none()
                        && !pinned.contains(&k)
                        && matches!(self.graph.nodes[k], Node::Literal(_))
                })
                .min_by_key(|&k| self.uses[k])?;
            self.loc[k].take()?
        };
        self.free &= !(1 << r);
        self.loc[id] = Some(r);
        Some(r)
    }
    fn copy(&mut self, dst: u8, src: u8) {
        self.ops.push(Op::MapUn { dst, op: U::Copy, src });
    }

    fn publish(&mut self, c: &RwContract) -> Option<()> {
        // No more allocations after materializing the live roots. Preserve
        // all sources until their last parallel move, including the export.
        let g = self.graph;
        let roots: Vec<_> = g.outputs.iter().map(|&(_, id)| id).chain(g.reduction).collect();
        let mut moves = Vec::new();
        for &(dst, id) in &g.outputs {
            let src = self.ensure(id, &roots)?;
            if dst != src {
                if bit(c.ro_input_mask, dst) {
                    return None;
                }
                moves.push((dst, src));
            }
        }
        let mut reduce = None;
        if let Some(id) = g.reduction {
            // If a column is publishing the same value, use its final home.
            reduce = Some(if let Some(&(dst, _)) = g.outputs.iter().find(|&&(_, k)| k == id) {
                dst
            } else {
                let src = self.ensure(id, &roots)?;
                if moves.iter().any(|&(dst, _)| dst == src) {
                    let tmp = scratch(c, &moves, None)?;
                    self.copy(tmp, src);
                    tmp
                } else {
                    src
                }
            });
        }
        while !moves.is_empty() {
            if let Some(i) = moves.iter().position(|&(dst, _)| !moves.iter().any(|&(_, src)| src == dst)) {
                let (dst, src) = moves.remove(i);
                self.copy(dst, src);
            } else {
                // Only cycles remain. Save one old column and redirect all
                // its readers. The scratch becomes reusable after they drain.
                let tmp = scratch(c, &moves, reduce)?;
                let old = moves[0].1;
                self.copy(tmp, old);
                for (_, src) in &mut moves {
                    if *src == old {
                        *src = tmp;
                    }
                }
            }
        }
        if let Some(src) = reduce {
            self.ops.push(Op::Reduce { dst_reg: c.obs_reg, op: RedOp::Add, src });
        }
        Some(())
    }

    fn fill(&mut self, dst: u8, val: i64) {
        self.ops.push(Op::SetConst { dst: 0, val });
        self.ops.push(Op::Fill { dst, val_reg: 0 });
    }
    fn ensure(&mut self, k: Id, pinned: &[Id]) -> Option<u8> {
        if let Some(r) = self.loc[k] {
            return Some(r);
        }
        let Node::Literal(v) = self.graph.nodes[k] else {
            return None;
        };
        let r = self.place(k, pinned)?;
        self.fill(r, v);
        self.remat += 1;
        Some(r)
    }
}
fn scratch(c: &RwContract, moves: &[(u8, u8)], reduce: Option<u8>) -> Option<u8> {
    let mut busy = c.obs_mask | c.ro_input_mask;
    for r in moves.iter().map(|&(_, src)| src).chain(reduce) {
        busy |= 1 << r;
    }
    (busy != u16::MAX).then(|| (!busy).trailing_zeros() as u8)
}

fn cost(chunks: &[CompiledV1Chunk], work: u64) -> Cost {
    (
        chunks.len(),
        chunks.iter().map(|c| c.emitted.insn_count()).sum(),
        chunks.iter().map(|c| c.emitted.len()).sum(),
        work,
    )
}
fn wins(old: Cost, new: Cost) -> bool {
    new < old && new.0 <= old.0 && new.1 <= old.1 && new.2 <= old.2 && new.3 <= old.3
}

pub fn negative_f2() -> Result<(), String> {
    use crate::lower_v1::{check_f2, contract_for, SourceBeatCol};
    let cols = [2, 3].map(|out_region| SourceBeatCol {
        name: format!("out{out_region}"), ty: crate::ast::ColType::I64,
        ro_region: None, out_region,
    });
    let p = [
        Op::MapBin { dst: 2, op: B::Add, a: 0, b: 1 },
        Op::MapBin { dst: 3, op: B::Sub, a: 0, b: 1 },
    ];
    let full = contract_for(&cols, 3, false, 8);
    let mut weak = RwContract { ..full };
    weak.obs_mask &= !(1 << 3);
    let ((ops, hints), _) = Graph::build(&p, &weak)
        .and_then(|g| g.emit(&weak, Order::FirstUse)).ok_or("N-F2: DCE failed")?;
    if ops != p[..1] || crate::rung3::compare("weak F2", &p, &ops, &hints, &weak).is_err()
        || crate::rung3::compare("full F2", &p, &ops, &hints, &full).is_ok()
        || check_f2(&cols, weak.obs_mask, Span::default()).is_ok()
        || check_f2(&cols, full.obs_mask | 16, Span::default()).is_err()
    {
        return Err("N-F2: missing observation was not distinguished".into());
    }
    println!("  [PASS] N-F2: DCE dropped R3, weak checker accepted, full checker and F2 rejected");
    Ok(())
}

pub fn hostile_transfer() -> Result<(), String> {
    let base = (3, 853, 4621, 467);
    if wins(base, base)
        || wins(base, (2, 854, 3000, 300))
        || wins(base, (2, 604, 4622, 300))
        || wins(base, (2, 604, 3260, 468))
        || !wins(base, (2, 604, 3260, 305))
    {
        return Err("ranking accepted a tie or a component regression, or rejected a win".into());
    }
    let mut c = crate::lower_v1::contract_for(&[], 0, false, 1);
    c.obs_mask = 4;
    let copy = Op::MapUn {
        dst: 2,
        src: 0,
        op: U::Copy,
    };
    let add = |a, b| Op::MapBin {
        dst: 2,
        a,
        b,
        op: B::Add,
    };
    let good = [copy, add(2, 1)];
    let bad = [copy, add(2, 2)];
    if key(&good, &c, true) == key(&bad, &c, true) || crate::rung3::compare("alias transfer", &bad, &[add(0, 2)], &[], &c).is_ok() {
        return Err("alias collision in transfer".into());
    }
    // Inject a well-formed but wrong first candidate into the same order
    // loop as optimize. The pressure schedule must still get a real replay.
    let mut cache = RewriteCacheSet::differential();
    let graph = Graph::build(&good, &c).ok_or("fallback graph")?;
    let chosen = cache.search(&good, &c, Order::FirstUse, |order| match order {
        Order::FirstUse => Some(((vec![add(0, 2)], vec![]), 0)),
        Order::Pressure => graph.emit(&c, order),
    });
    if !matches!(chosen, Some((Order::Pressure, _))) || cache.rejected != 1 {
        return Err("rejected schedule prevented valid fallback".into());
    }
    // In the absence of writable scratch a swap cannot be serialized.
    let copy = |dst, src| Op::MapUn { dst, src, op: U::Copy };
    let swap = [copy(2, 0), copy(0, 1), copy(1, 2)];
    c.obs_mask = 3;
    c.ro_input_mask = !c.obs_mask;
    if Graph::build(&swap, &c).ok_or("swap graph")?.emit(&c, Order::FirstUse).is_some() {
        return Err("swap reused a protected column".into());
    }
    // A final scalar can require the pre-move input long after its home
    // becomes a destination. It must be saved before overwriting that home.
    c.ro_input_mask = 0;
    c.has_obs_reg = true;
    let export = [copy(2, 0), copy(0, 1), Op::Reduce { dst_reg: c.obs_reg, src: 2, op: RedOp::Add }];
    let ((ops, hints), _) = Graph::build(&export, &c).ok_or("export graph")?
        .emit(&c, Order::FirstUse).ok_or("export preservation")?;
    crate::rung3::compare("export transfer", &export, &ops, &hints, &c).map_err(|_| "parallel moves clobbered scalar input")?;
    Ok(())
}

impl RewriteCacheSet {
    // Explicit host-only modes. Kernel blob generation retains V1 replay.
    pub fn differential() -> Self {
        Self { replay: Replay::Differential, ..Self::default() }
    }

    pub fn online() -> Self {
        Self { replay: Replay::Online, ..Self::default() }
    }

    // The v1 theorem is indexed by shape. Replay for every row count the
    // publisher can dispatch, including on an exact cache hit.
    fn validate(&mut self, p: &[Op], c: &RwContract, (ops, hints): &Candidate) -> bool {
        let ok = match self.replay {
            Replay::Differential => crate::rung3::compare("optimizer replay", p, ops, hints, c).is_ok(),
            Replay::Online => {
                self.online_checks += 1;
                crate::rung3::online(p, ops, c)
            }
            Replay::V1 => check_rewrite_v1(p, ops, hints, c).is_ok()
                && (0..c.nrows).all(|n| {
                    let shape = RwContract {
                        regions: crate::lower_v1::regions(n),
                        nrows: n,
                        mem_len: 16 * n,
                        ..*c
                    };
                    check_rewrite_v1(p, ops, hints, &shape).is_ok()
                }),
        };
        if !ok {
            self.rejected += 1;
        }
        ok
    }

    fn search(
        &mut self,
        p: &[Op],
        c: &RwContract,
        first: Order,
        mut emit: impl FnMut(Order) -> Option<(Candidate, usize)>,
    ) -> Option<(Order, Candidate)> {
        let other = match first {
            Order::FirstUse => Order::Pressure,
            Order::Pressure => Order::FirstUse,
        };
        for order in [first, other] {
            let Some((candidate, remat)) = emit(order) else { continue };
            if self.validate(p, c, &candidate) {
                self.rematerialized += remat;
                return Some((order, candidate));
            }
        }
        None
    }

    pub fn kernel_layout() -> Self {
        Self { kernel_layout: true, ..Self::default() }
    }

    pub fn optimize(
        &mut self,
        p: &[Op],
        c: &RwContract,
        base: &[CompiledV1Chunk],
        work: u64,
        span: Span,
    ) -> Option<(Vec<Op>, Vec<CompiledV1Chunk>, u64, u64)> {
        if p.len() > MAX_RW_OPS {
            return None;
        }
        let digest = key(p, c, false)?;
        let shape = key(p, c, true)?;
        let (candidate, order) = if let Some(hit) = self.exact.get(&digest) {
            self.exact_hits += 1;
            let hit = hit.clone();
            if !self.validate(p, c, &hit) {
                self.exact.remove(&digest);
                return None;
            }
            (hit, None)
        } else {
            let graph = Graph::build(p, c)?;
            let first = if let Some(&o) = self.patterns.get(&shape) {
                self.pattern_hits += 1;
                o
            } else {
                Order::FirstUse
            };
            let kernel = self.kernel_layout;
            let (order, candidate) = self.search(p, c, first, |o| graph.emit_layout(c, o, kernel))?;
            (candidate, Some(order))
        };
        let (ops, hints) = candidate;
        if ops.is_empty() {
            return None;
        }
        let cert = certify_prog_v1_checked(&ops, &c.regions, c.mem_len).ok()?;
        let chunks = partition(&ops, c.ro_input_mask, c.has_obs_reg, span).ok()?;
        let old = cost(base, work);
        let new = cost(&chunks, cert.work_bound);
        self.ranking.push((old, new));
        if !wins(old, new) {
            return None;
        }
        if let Some(o) = order {
            self.patterns.insert(shape, o);
            self.exact.insert(digest, (ops.clone(), hints));
        }
        Some((ops, chunks, cert.work_bound, cert.model_parallel_span))
    }

    pub fn exact_is_empty(&self) -> bool {
        self.exact.is_empty()
    }

    pub fn poison_constant_for_test(&mut self) -> Result<Vec<Op>, String> {
        let (ops, _) = self.exact.values_mut().next().ok_or("no exact entry to poison")?;
        for op in ops.iter_mut() {
            if let Op::SetConst { val, .. } = op {
                *val = val.wrapping_add(1);
                return Ok(ops.clone());
            }
        }
        Err("no literal in cached program".into())
    }

    pub fn poison_for_test(&mut self) -> Result<(), String> {
        let (ops, _) = self.exact.values_mut().next().ok_or("no exact entry to poison")?;
        ops.clear();
        Ok(())
    }
}
