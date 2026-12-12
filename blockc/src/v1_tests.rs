//! Reproducible IR v1 (`verified/block_ir_v1.rs`) runtime & differential verification suite.
//!
//! Integrated directly into `cargo xtask blockc verify` (`blockc verify` / `blockc test-v1`).
//! Covers:
//!   1. Step 2 stable `SortBy` verification (n=0/1/2 ties, i64::MIN/MAX, 1024-elem heavy-tie
//!      differential parity vs Rust std stable sort, `has_payload=false`, 6 negative rejections,
//!      merge-intervals tie preservation).
//!   2. Step 3 `RedOp` commutative monoids (all 7 ops x 12^3 edge triples, `Reduce` empty/full
//!      + arbitrary split-tree parity, `Scan` across all 7 ops x 4 modes x out-of-place/in-place/short-src).
//!   3. Step 4 independent whole-program mathematical reference oracle (`ref_run_prog`):
//!      - Covers ALL 21 `OpV1` opcodes, all 7 `UnOpV1`s, all 21 `BinOpV1`s, all 7 `RedOp`s
//!      - Verifies in-place semantics (`MapUn`, `MapBin`, `MapSelect`, `Scan`) read pre-operation memory
//!      - Verifies nested `If`, nested `Repeat`, exact & sticky `fuel_exhausted` semantics
//!      - Verifies sequential composition, whole-arena frame (including unmapped sentinel cells),
//!        and read-mask non-interference
//!      - Verifies all 5 explicit `RejectV1` variants with zero memory/register mutation
//!      - Verifies `simplify_scalar_op` peephole equivalence
//!   4. Step 6 `Q16MulWide` + `MapSelect` + 14-region Black-Hole Symplectic Orbit fit against `MAX_REGIONS = 16`.

use block_ir_v1::{
    certify_prog_v1, certify_prog_v1_checked, eval_red, exec_prog_v1, op_reg_reads_mask,
    op_reg_writes_mask, red_identity, simplify_scalar_op, total_q16_mul_wide, BinOpV1, OpV1,
    RedOp, RegionDesc, RejectV1, UnOpV1, MAX_FUEL, MAX_PROG_OPS, MAX_REGIONS, MAX_REGION_LEN,
    MAX_REGS,
};

fn fmt_reject(r: RejectV1) -> &'static str {
    match r {
        RejectV1::TooManyOps => "TooManyOps",
        RejectV1::BadRegions => "BadRegions",
        RejectV1::BadOp => "BadOp",
        RejectV1::BadRegionShape => "BadRegionShape",
        RejectV1::BoundOverflow => "BoundOverflow",
    }
}

struct Arena {
    regions: [RegionDesc; MAX_REGIONS],
    mem: Vec<i64>,
}

impl Arena {
    fn new() -> Self {
        Self {
            regions: [RegionDesc { offset: 0, len: 0 }; MAX_REGIONS],
            mem: Vec::new(),
        }
    }

    fn push_sentinel_gap(&mut self, len: usize, seed: i64) {
        let base = self.mem.len() as i64;
        for i in 0..len {
            self.mem.push(seed.wrapping_add(base).wrapping_add(i as i64));
        }
    }

    fn add_region(&mut self, id: usize, data: &[i64]) {
        let off = self.mem.len();
        self.mem.extend_from_slice(data);
        self.regions[id] = RegionDesc {
            offset: off,
            len: data.len(),
        };
    }

    fn add_filled(&mut self, id: usize, len: usize, val: i64) {
        let off = self.mem.len();
        self.mem.resize(off + len, val);
        self.regions[id] = RegionDesc { offset: off, len };
    }

    fn slice(&self, id: usize) -> &[i64] {
        let r = self.regions[id];
        &self.mem[r.offset..r.offset + r.len]
    }
}

// ============================================================================
// Independent Pure-Rust Mathematical Reference Oracle (NO exec_prog_v1 sharing)
// ============================================================================

#[derive(Clone, PartialEq, Eq)]
struct RefState {
    mem: Vec<i64>,
    regs: [i64; MAX_REGS],
    fuel_exhausted: bool,
}

fn ref_eval_un(op: UnOpV1, x: i64) -> i64 {
    match op {
        UnOpV1::Copy => x,
        UnOpV1::Neg => x.wrapping_neg(),
        UnOpV1::BitNot => !x,
        UnOpV1::LogNot => if x == 0 { 1 } else { 0 },
        UnOpV1::Abs => if x >= 0 { x } else { x.wrapping_neg() },
        UnOpV1::Popcnt => (x as u64).count_ones() as i64,
        UnOpV1::BitRev32 => ((x as u32).reverse_bits() as u64) as i64,
    }
}

fn ref_eval_bin(op: BinOpV1, a: i64, b: i64) -> i64 {
    match op {
        BinOpV1::Add => a.wrapping_add(b),
        BinOpV1::Sub => a.wrapping_sub(b),
        BinOpV1::Mul => a.wrapping_mul(b),
        BinOpV1::DivS => {
            if b == 0 {
                0
            } else if a == i64::MIN && b == -1 {
                i64::MIN
            } else {
                a / b
            }
        }
        BinOpV1::RemS => {
            if b == 0 || (a == i64::MIN && b == -1) {
                0
            } else {
                a % b
            }
        }
        BinOpV1::DivU => {
            let ub = b as u64;
            if ub == 0 {
                0
            } else {
                ((a as u64) / ub) as i64
            }
        }
        BinOpV1::RemU => {
            let ub = b as u64;
            if ub == 0 {
                0
            } else {
                ((a as u64) % ub) as i64
            }
        }
        BinOpV1::And => a & b,
        BinOpV1::Or => a | b,
        BinOpV1::Xor => a ^ b,
        BinOpV1::Shl => ((a as u64) << ((b as u64) & 63)) as i64,
        BinOpV1::ShrU => ((a as u64) >> ((b as u64) & 63)) as i64,
        BinOpV1::ShrS => a >> ((b as u64) & 63),
        BinOpV1::Eq => if a == b { 1 } else { 0 },
        BinOpV1::Ne => if a != b { 1 } else { 0 },
        BinOpV1::LtS => if a < b { 1 } else { 0 },
        BinOpV1::LeS => if a <= b { 1 } else { 0 },
        BinOpV1::LtU => if (a as u64) < (b as u64) { 1 } else { 0 },
        BinOpV1::MinS => if a <= b { a } else { b },
        BinOpV1::MaxS => if a >= b { a } else { b },
        BinOpV1::Q16MulWide => ((a as i128) * (b as i128)).div_euclid(65536i128) as i64,
    }
}

fn ref_red_id(op: RedOp) -> i64 {
    match op {
        RedOp::Add => 0,
        RedOp::Mul => 1,
        RedOp::Xor => 0,
        RedOp::And => -1,
        RedOp::Or => 0,
        RedOp::MinS => i64::MAX,
        RedOp::MaxS => i64::MIN,
    }
}

fn ref_eval_red(op: RedOp, a: i64, b: i64) -> i64 {
    match op {
        RedOp::Add => a.wrapping_add(b),
        RedOp::Mul => a.wrapping_mul(b),
        RedOp::Xor => a ^ b,
        RedOp::And => a & b,
        RedOp::Or => a | b,
        RedOp::MinS => a.min(b),
        RedOp::MaxS => a.max(b),
    }
}

fn ref_fold(op: RedOp, s: &[i64]) -> i64 {
    s.iter().copied().fold(ref_red_id(op), |acc, x| ref_eval_red(op, acc, x))
}

fn ref_step_op(op: OpV1, regions: &[RegionDesc; MAX_REGIONS], st: &RefState) -> RefState {
    let mut out = st.clone();
    match op {
        OpV1::SetConst { dst, val } => {
            out.regs[dst as usize] = val;
        }
        OpV1::SetUn { dst, op: uop, src } => {
            out.regs[dst as usize] = ref_eval_un(uop, st.regs[src as usize]);
        }
        OpV1::SetBin { dst, op: bop, a, b } => {
            out.regs[dst as usize] = ref_eval_bin(bop, st.regs[a as usize], st.regs[b as usize]);
        }
        OpV1::SetBinImm { dst, op: bop, a, imm } => {
            out.regs[dst as usize] = ref_eval_bin(bop, st.regs[a as usize], imm);
        }
        OpV1::SetSelect { dst, cond, t, f } => {
            out.regs[dst as usize] = if st.regs[cond as usize] != 0 {
                st.regs[t as usize]
            } else {
                st.regs[f as usize]
            };
        }
        OpV1::SetRegionLen { dst, region } => {
            out.regs[dst as usize] = regions[region as usize].len as i64;
        }
        OpV1::Load { dst, region, idx_reg } => {
            let rd = regions[region as usize];
            let idx = st.regs[idx_reg as usize];
            out.regs[dst as usize] = if idx >= 0 && idx < (rd.len as i64) {
                st.mem[rd.offset + (idx as usize)]
            } else {
                0
            };
        }
        OpV1::Store { region, idx_reg, val_reg } => {
            let rd = regions[region as usize];
            let idx = st.regs[idx_reg as usize];
            if idx >= 0 && idx < (rd.len as i64) {
                out.mem[rd.offset + (idx as usize)] = st.regs[val_reg as usize];
            }
        }
        OpV1::Swap { region, idx_a_reg, idx_b_reg } => {
            let rd = regions[region as usize];
            let ia = st.regs[idx_a_reg as usize];
            let ib = st.regs[idx_b_reg as usize];
            if ia >= 0 && ib >= 0 && ia < (rd.len as i64) && ib < (rd.len as i64) {
                out.mem[rd.offset + (ia as usize)] = st.mem[rd.offset + (ib as usize)];
                out.mem[rd.offset + (ib as usize)] = st.mem[rd.offset + (ia as usize)];
            }
        }
        OpV1::Fill { dst, val_reg } => {
            let dr = regions[dst as usize];
            let val = st.regs[val_reg as usize];
            for k in 0..dr.len {
                out.mem[dr.offset + k] = val;
            }
        }
        OpV1::MapUn { dst, src, op: uop } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            for k in 0..dr.len {
                let v = if k < sr.len { st.mem[sr.offset + k] } else { 0 };
                out.mem[dr.offset + k] = ref_eval_un(uop, v);
            }
        }
        OpV1::MapBin { dst, a, b, op: bop } => {
            let dr = regions[dst as usize];
            let ar = regions[a as usize];
            let br = regions[b as usize];
            for k in 0..dr.len {
                let va = if k < ar.len { st.mem[ar.offset + k] } else { 0 };
                let vb = if k < br.len { st.mem[br.offset + k] } else { 0 };
                out.mem[dr.offset + k] = ref_eval_bin(bop, va, vb);
            }
        }
        OpV1::MapSelect { dst, cond, t, f } => {
            let dr = regions[dst as usize];
            let cr = regions[cond as usize];
            let tr = regions[t as usize];
            let fr = regions[f as usize];
            for k in 0..dr.len {
                let vc = if k < cr.len { st.mem[cr.offset + k] } else { 0 };
                let vt = if k < tr.len { st.mem[tr.offset + k] } else { 0 };
                let vf = if k < fr.len { st.mem[fr.offset + k] } else { 0 };
                out.mem[dr.offset + k] = if vc != 0 { vt } else { vf };
            }
        }
        OpV1::Reduce { dst_reg, src, op: rop } => {
            let sr = regions[src as usize];
            out.regs[dst_reg as usize] = ref_fold(rop, &st.mem[sr.offset..sr.offset + sr.len]);
        }
        OpV1::Scan { dst, src, op: rop, inclusive, reverse } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            let padded: Vec<i64> = (0..dr.len)
                .map(|k| if k < sr.len { st.mem[sr.offset + k] } else { ref_red_id(rop) })
                .collect();
            for k in 0..dr.len {
                let val = if !reverse {
                    if inclusive { ref_fold(rop, &padded[..=k]) } else { ref_fold(rop, &padded[..k]) }
                } else if inclusive {
                    ref_fold(rop, &padded[k..])
                } else {
                    ref_fold(rop, &padded[k + 1..])
                };
                out.mem[dr.offset + k] = val;
            }
        }
        OpV1::Gather { dst, table, idx } => {
            let dr = regions[dst as usize];
            let tr = regions[table as usize];
            let ir = regions[idx as usize];
            for k in 0..dr.len {
                let v = if k < ir.len {
                    let ti = st.mem[ir.offset + k];
                    if ti >= 0 && ti < (tr.len as i64) {
                        st.mem[tr.offset + (ti as usize)]
                    } else {
                        0
                    }
                } else {
                    0
                };
                out.mem[dr.offset + k] = v;
            }
        }
        OpV1::Scatter { dst, idx, val } => {
            let dr = regions[dst as usize];
            let ir = regions[idx as usize];
            let vr = regions[val as usize];
            for i in 0..ir.len {
                let k = st.mem[ir.offset + i];
                let v = if i < vr.len { st.mem[vr.offset + i] } else { 0 };
                if k >= 0 && k < (dr.len as i64) {
                    out.mem[dr.offset + (k as usize)] = v;
                }
            }
        }
        OpV1::Compact { dst, dst_len_reg, src, mask } => {
            let dr = regions[dst as usize];
            let sr = regions[src as usize];
            let mr = regions[mask as usize];
            let filtered: Vec<i64> = (0..sr.len)
                .filter(|&i| i < mr.len && st.mem[mr.offset + i] != 0)
                .map(|i| st.mem[sr.offset + i])
                .collect();
            let out_n = filtered.len().min(dr.len);
            for k in 0..out_n {
                out.mem[dr.offset + k] = filtered[k];
            }
            out.regs[dst_len_reg as usize] = out_n as i64;
        }
        OpV1::SortBy { key, payload, has_payload, tag } => {
            let kr = regions[key as usize];
            let pr = regions[payload as usize];
            let tr = regions[tag as usize];
            let n = kr.len;
            let mut order: Vec<usize> = (0..n).collect();
            order.sort_by_key(|&i| st.mem[kr.offset + i]); // Rust std stable sort
            for (dst_i, &orig_i) in order.iter().enumerate() {
                out.mem[kr.offset + dst_i] = st.mem[kr.offset + orig_i];
                out.mem[tr.offset + dst_i] = orig_i as i64;
                if has_payload {
                    out.mem[pr.offset + dst_i] = st.mem[pr.offset + orig_i];
                }
            }
        }
        OpV1::If { .. } | OpV1::Repeat { .. } => unreachable!(),
    }
    out
}

fn ref_ceil_log2(n: u64) -> u64 {
    if n <= 1 {
        0
    } else {
        let mut lg = 0u64;
        let mut p = 1u64;
        while p < n {
            p <<= 1;
            lg += 1;
        }
        lg
    }
}

fn ref_op_single_work(op: OpV1, regions: &[RegionDesc; MAX_REGIONS]) -> u64 {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1,
        OpV1::Fill { dst, .. }
        | OpV1::MapUn { dst, .. }
        | OpV1::MapBin { dst, .. }
        | OpV1::MapSelect { dst, .. }
        | OpV1::Scan { dst, .. }
        | OpV1::Gather { dst, .. } => 1 + regions[dst as usize].len as u64,
        OpV1::Reduce { src, .. } | OpV1::Compact { src, .. } => 1 + regions[src as usize].len as u64,
        OpV1::Scatter { idx, .. } => 1 + regions[idx as usize].len as u64,
        OpV1::SortBy { key, .. } => {
            let n = regions[key as usize].len as u64;
            1 + 3 * n * (ref_ceil_log2(n) + 1)
        }
    }
}

fn ref_op_single_span(op: OpV1, regions: &[RegionDesc; MAX_REGIONS]) -> u64 {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetUn { .. }
        | OpV1::SetBin { .. }
        | OpV1::SetBinImm { .. }
        | OpV1::SetSelect { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::Load { .. }
        | OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Gather { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 1,
        OpV1::Reduce { src, .. } | OpV1::Compact { src, .. } => {
            let n = regions[src as usize].len as u64;
            (1 + ref_ceil_log2(n)).min(1 + n)
        }
        OpV1::Scan { dst, .. } => {
            let n = regions[dst as usize].len as u64;
            (1 + ref_ceil_log2(n)).min(1 + n)
        }
        OpV1::Scatter { .. } | OpV1::SortBy { .. } => ref_op_single_work(op, regions),
    }
}

fn ref_slice_work_and_span(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    start: usize,
    end: usize,
) -> (u64, u64) {
    if start >= end {
        return (0, 0);
    }
    match prog[start] {
        OpV1::If { then_len, else_len, .. } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as usize;
            let e_end = t_end + else_len as usize;
            let (wt, st) = ref_slice_work_and_span(prog, regions, t_start, t_end);
            let (we, se) = ref_slice_work_and_span(prog, regions, t_end, e_end);
            let (wr, sr) = ref_slice_work_and_span(prog, regions, e_end, end);
            (1 + wt.max(we) + wr, 1 + st.max(se) + sr)
        }
        OpV1::Repeat { fuel, body_len, .. } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as usize;
            let (wb, sb) = ref_slice_work_and_span(prog, regions, b_start, b_end);
            let (wr, sr) = ref_slice_work_and_span(prog, regions, b_end, end);
            (1 + (fuel as u64) * (1 + wb) + wr, 1 + (fuel as u64) * (1 + sb) + sr)
        }
        op => {
            let ow = ref_op_single_work(op, regions);
            let os = ref_op_single_span(op, regions);
            let (wr, sr) = ref_slice_work_and_span(prog, regions, start + 1, end);
            (ow + wr, os + sr)
        }
    }
}

fn ref_heapsort_actual_steps(orig_keys: &[i64]) -> u64 {
    let n = orig_keys.len();
    if n == 0 {
        return 1;
    }
    if n == 1 {
        return 2;
    }
    let mut keys = orig_keys.to_vec();
    let mut tags: Vec<i64> = (0..n as i64).collect();
    let mut total = 1u64 + n as u64;
    let sift = |ks: &mut [i64], ts: &mut [i64], heap_len: usize, mut cur: usize| -> u64 {
        let mut s = 0u64;
        loop {
            let left = 2 * cur + 1;
            if left >= heap_len {
                return s + 1;
            }
            let mut largest = cur;
            if ks[left] > ks[largest] || (ks[left] == ks[largest] && ts[left] > ts[largest]) {
                largest = left;
            }
            let right = left + 1;
            if right < heap_len
                && (ks[right] > ks[largest] || (ks[right] == ks[largest] && ts[right] > ts[largest]))
            {
                largest = right;
            }
            if largest == cur {
                return s + 1;
            }
            ks.swap(cur, largest);
            ts.swap(cur, largest);
            cur = largest;
            s += 1;
        }
    };
    for i in (0..n).rev() {
        total += sift(&mut keys, &mut tags, n, i);
    }
    for end in (2..=n).rev() {
        let ne = end - 1;
        keys.swap(0, ne);
        tags.swap(0, ne);
        total += sift(&mut keys, &mut tags, ne, 0) + 1;
    }
    total
}

fn ref_op_exec_steps(op: OpV1, regions: &[RegionDesc; MAX_REGIONS], st: &RefState) -> u64 {
    match op {
        OpV1::SortBy { key, .. } => {
            let kr = regions[key as usize];
            ref_heapsort_actual_steps(&st.mem[kr.offset..kr.offset + kr.len])
        }
        _ => ref_op_single_work(op, regions),
    }
}

fn ref_op_reg_reads_mask(op: OpV1) -> u32 {
    match op {
        OpV1::SetConst { .. }
        | OpV1::SetRegionLen { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Reduce { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::Compact { .. }
        | OpV1::SortBy { .. } => 0,
        OpV1::SetUn { src, .. } => 1u32 << src,
        OpV1::SetBin { a, b, .. } => (1u32 << a) | (1u32 << b),
        OpV1::SetBinImm { a, .. } => 1u32 << a,
        OpV1::SetSelect { cond, t, f, .. } => (1u32 << cond) | (1u32 << t) | (1u32 << f),
        OpV1::Load { idx_reg, .. } => 1u32 << idx_reg,
        OpV1::Store { idx_reg, val_reg, .. } => (1u32 << idx_reg) | (1u32 << val_reg),
        OpV1::Swap { idx_a_reg, idx_b_reg, .. } => (1u32 << idx_a_reg) | (1u32 << idx_b_reg),
        OpV1::Fill { val_reg, .. } => 1u32 << val_reg,
        OpV1::If { cond_reg, .. } | OpV1::Repeat { cond_reg, .. } => 1u32 << cond_reg,
    }
}

fn ref_op_reg_writes_mask(op: OpV1) -> u32 {
    match op {
        OpV1::SetConst { dst, .. }
        | OpV1::SetUn { dst, .. }
        | OpV1::SetBin { dst, .. }
        | OpV1::SetBinImm { dst, .. }
        | OpV1::SetSelect { dst, .. }
        | OpV1::SetRegionLen { dst, .. }
        | OpV1::Load { dst, .. } => 1u32 << dst,
        OpV1::Reduce { dst_reg, .. } => 1u32 << dst_reg,
        OpV1::Compact { dst_len_reg, .. } => 1u32 << dst_len_reg,
        OpV1::Store { .. }
        | OpV1::Swap { .. }
        | OpV1::Fill { .. }
        | OpV1::MapUn { .. }
        | OpV1::MapBin { .. }
        | OpV1::MapSelect { .. }
        | OpV1::Scan { .. }
        | OpV1::Gather { .. }
        | OpV1::Scatter { .. }
        | OpV1::SortBy { .. }
        | OpV1::If { .. }
        | OpV1::Repeat { .. } => 0,
    }
}

fn ref_slice_reg_masks(prog: &[OpV1]) -> (u32, u32) {
    let mut r = 0u32;
    let mut w = 0u32;
    for &op in prog {
        r |= ref_op_reg_reads_mask(op);
        w |= ref_op_reg_writes_mask(op);
    }
    (r, w)
}

fn ref_run_repeat_with_steps(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mut st: RefState,
    b_start: usize,
    b_end: usize,
    cond_reg: u8,
    fuel: u32,
) -> (RefState, u64) {
    let mut steps = 0u64;
    let mut left = fuel;
    while left > 0 && st.regs[cond_reg as usize] != 0 {
        let (next_st, body_steps) = ref_run_slice_with_steps(prog, regions, st, b_start, b_end);
        st = next_st;
        steps += 1 + body_steps;
        left -= 1;
    }
    if st.regs[cond_reg as usize] != 0 {
        st.fuel_exhausted = true;
    }
    (st, steps)
}

fn ref_run_slice_with_steps(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    st: RefState,
    start: usize,
    end: usize,
) -> (RefState, u64) {
    if start >= end {
        return (st, 0);
    }
    match prog[start] {
        OpV1::If { cond_reg, then_len, else_len } => {
            let t_start = start + 1;
            let t_end = t_start + then_len as usize;
            let e_end = t_end + else_len as usize;
            let (mid, s_br) = if st.regs[cond_reg as usize] != 0 {
                ref_run_slice_with_steps(prog, regions, st, t_start, t_end)
            } else {
                ref_run_slice_with_steps(prog, regions, st, t_end, e_end)
            };
            let (fin, s_rest) = ref_run_slice_with_steps(prog, regions, mid, e_end, end);
            (fin, 1 + s_br + s_rest)
        }
        OpV1::Repeat { fuel, cond_reg, body_len } => {
            let b_start = start + 1;
            let b_end = b_start + body_len as usize;
            let (mid, s_loop) = ref_run_repeat_with_steps(prog, regions, st, b_start, b_end, cond_reg, fuel);
            let (fin, s_rest) = ref_run_slice_with_steps(prog, regions, mid, b_end, end);
            (fin, 1 + s_loop + s_rest)
        }
        op => {
            let s1 = ref_op_exec_steps(op, regions, &st);
            let mid = ref_step_op(op, regions, &st);
            let (fin, s_rest) = ref_run_slice_with_steps(prog, regions, mid, start + 1, end);
            (fin, s1 + s_rest)
        }
    }
}

fn ref_run_prog(
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &[i64],
    regs: &[i64; MAX_REGS],
) -> (RefState, u64) {
    ref_run_slice_with_steps(
        prog,
        regions,
        RefState {
            mem: mem.to_vec(),
            regs: *regs,
            fuel_exhausted: false,
        },
        0,
        prog.len(),
    )
}

fn assert_matches_ref(
    label: &str,
    prog: &[OpV1],
    arena: &mut Arena,
    regs: &mut [i64; MAX_REGS],
) -> Result<(u64, u64, bool, u16, u16), String> {
    // Certify BEFORE running the reference oracle so malformed programs are never fed to ref_run_prog
    let cert_checked = certify_prog_v1_checked(prog, &arena.regions, arena.mem.len())
        .map_err(|r| format!("[{label}] certify_prog_v1_checked unexpectedly failed: {}", fmt_reject(r)))?;
    let cert_opt = certify_prog_v1(prog, &arena.regions, arena.mem.len())
        .ok_or_else(|| format!("[{label}] certify_prog_v1 unexpectedly returned None"))?;
    if cert_checked.reads_mask != cert_opt.reads_mask
        || cert_checked.writes_mask != cert_opt.writes_mask
        || cert_checked.reg_reads_mask != cert_opt.reg_reads_mask
        || cert_checked.reg_writes_mask != cert_opt.reg_writes_mask
        || cert_checked.work_bound != cert_opt.work_bound
        || cert_checked.model_parallel_span != cert_opt.model_parallel_span
    {
        return Err(format!("[{label}] certify_prog_v1_checked != certify_prog_v1"));
    }
    let (exp_rr, exp_rw) = ref_slice_reg_masks(prog);
    if cert_checked.reg_reads_mask != exp_rr || cert_checked.reg_writes_mask != exp_rw {
        return Err(format!(
            "[{label}] register masks mismatch: got ({:#010x},{:#010x}) exp ({exp_rr:#010x},{exp_rw:#010x})",
            cert_checked.reg_reads_mask, cert_checked.reg_writes_mask
        ));
    }
    let (exp_work, exp_span) = ref_slice_work_and_span(prog, &arena.regions, 0, prog.len());
    if cert_checked.work_bound != exp_work || cert_checked.model_parallel_span != exp_span {
        return Err(format!(
            "[{label}] work/span mismatch vs independent oracle: got ({},{}) exp ({exp_work},{exp_span})",
            cert_checked.work_bound, cert_checked.model_parallel_span
        ));
    }

    let orig_regs = *regs;
    let (expected, expected_steps) = ref_run_prog(prog, &arena.regions, &arena.mem, regs);
    let res = exec_prog_v1(prog, &arena.regions, &mut arena.mem, regs);
    if !res.ok || res.reject.is_some() {
        return Err(format!("[{label}] exec_prog_v1 failed unexpectedly"));
    }
    if res.cert.reads_mask != cert_checked.reads_mask
        || res.cert.writes_mask != cert_checked.writes_mask
        || res.cert.reg_reads_mask != cert_checked.reg_reads_mask
        || res.cert.reg_writes_mask != cert_checked.reg_writes_mask
        || res.cert.work_bound != cert_checked.work_bound
        || res.cert.model_parallel_span != cert_checked.model_parallel_span
    {
        return Err(format!("[{label}] exec_prog_v1 cert != certify_prog_v1_checked"));
    }
    if res.steps != expected_steps {
        return Err(format!(
            "[{label}] exact steps mismatch: exec={} ref={expected_steps}",
            res.steps
        ));
    }
    if res.steps > res.cert.work_bound {
        return Err(format!(
            "[{label}] steps {} > work_bound {}",
            res.steps, res.cert.work_bound
        ));
    }
    if res.cert.model_parallel_span > res.cert.work_bound {
        return Err(format!(
            "[{label}] model_parallel_span {} > work_bound {}",
            res.cert.model_parallel_span, res.cert.work_bound
        ));
    }
    for r in 0..MAX_REGS {
        if (res.cert.reg_writes_mask & (1u32 << r)) == 0 && regs[r] != orig_regs[r] {
            return Err(format!(
                "[{label}] register frame violated on unwritten r{r}: {} -> {}",
                orig_regs[r], regs[r]
            ));
        }
    }
    if arena.mem != expected.mem {
        return Err(format!(
            "[{label}] memory mismatch vs independent reference oracle"
        ));
    }
    if *regs != expected.regs {
        return Err(format!(
            "[{label}] regs mismatch vs independent reference oracle"
        ));
    }
    if res.fuel_exhausted != expected.fuel_exhausted {
        return Err(format!(
            "[{label}] fuel_exhausted mismatch: exec={} ref={}",
            res.fuel_exhausted, expected.fuel_exhausted
        ));
    }
    Ok((
        res.steps,
        res.cert.work_bound,
        res.fuel_exhausted,
        res.cert.reads_mask,
        res.cert.writes_mask,
    ))
}

fn assert_rejected(
    label: &str,
    prog: &[OpV1],
    regions: &[RegionDesc; MAX_REGIONS],
    mem: &mut [i64],
    regs: &mut [i64; MAX_REGS],
    expected: RejectV1,
) -> Result<(), String> {
    let mem_snap = mem.to_vec();
    let regs_snap = *regs;
    match certify_prog_v1_checked(prog, regions, mem.len()) {
        Err(got) if got == expected => {}
        Err(got) => {
            return Err(format!(
                "[{label}] certify_prog_v1_checked rejected with {}, expected {}",
                fmt_reject(got),
                fmt_reject(expected)
            ));
        }
        Ok(_) => {
            return Err(format!(
                "[{label}] certify_prog_v1_checked accepted, expected {}",
                fmt_reject(expected)
            ));
        }
    }
    if certify_prog_v1(prog, regions, mem.len()).is_some() {
        return Err(format!("[{label}] certify_prog_v1 returned Some on invalid program"));
    }
    let res = exec_prog_v1(prog, regions, mem, regs);
    if res.ok
        || res.reject != Some(expected)
        || res.fuel_exhausted
        || res.steps != 0
        || res.cert.reads_mask != 0
        || res.cert.writes_mask != 0
        || res.cert.reg_reads_mask != 0
        || res.cert.reg_writes_mask != 0
        || res.cert.work_bound != 0
        || res.cert.model_parallel_span != 0
    {
        return Err(format!(
            "[{label}] exec_prog_v1 bad rejection result (ok={} fuel_ex={} steps={} cert_r={} cert_w={} cert_rr={} cert_rw={} cert_work={} cert_span={})",
            res.ok, res.fuel_exhausted, res.steps,
            res.cert.reads_mask, res.cert.writes_mask,
            res.cert.reg_reads_mask, res.cert.reg_writes_mask,
            res.cert.work_bound, res.cert.model_parallel_span
        ));
    }
    if mem != mem_snap.as_slice() {
        return Err(format!("[{label}] rejected exec_prog_v1 mutated memory!"));
    }
    if *regs != regs_snap {
        return Err(format!("[{label}] rejected exec_prog_v1 mutated registers!"));
    }
    Ok(())
}

// ============================================================================
// Suite 1: Step 2 Stable SortBy
// ============================================================================

fn test_step2_sortby() -> Result<(), String> {
    let prog = [OpV1::SortBy {
        key: 0,
        payload: 1,
        has_payload: true,
        tag: 2,
    }];
    let mut regs = [0i64; MAX_REGS];

    // n=0, n=1, n=2 equal keys
    for (label, keys, payload) in [
        ("sortby-n0", &[][..], &[][..]),
        ("sortby-n1", &[42][..], &[777][..]),
        ("sortby-n2-tie", &[1, 1][..], &[100, 200][..]),
    ] {
        let mut a = Arena::new();
        a.push_sentinel_gap(3, 0x1111_0000);
        a.add_region(0, keys);
        a.push_sentinel_gap(2, 0x2222_0000);
        a.add_region(1, payload);
        a.add_filled(2, keys.len(), -999);
        a.add_region(3, &[555, 666]);
        assert_matches_ref(label, &prog, &mut a, &mut regs)?;
    }

    // Multi-tie + i64::MIN/MAX + 1024-elem heavy-tie
    {
        let mut a = Arena::new();
        a.add_region(0, &[i64::MAX, i64::MIN, 0, i64::MIN, i64::MAX, -1, 0]);
        a.add_region(1, &[1, 2, 3, 4, 5, 6, 7]);
        a.add_filled(2, 7, -1);
        assert_matches_ref("sortby-minmax", &prog, &mut a, &mut regs)?;

        let n = 1024usize;
        let mut state: u64 = 0xCAFE_BABE_1234_5678;
        let mut k1024 = Vec::with_capacity(n);
        let mut p1024 = Vec::with_capacity(n);
        for i in 0..n {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            k1024.push(((state >> 32) % 17) as i64 - 8);
            p1024.push((i as i64) * 13 + 7);
        }
        let mut a1024 = Arena::new();
        a1024.add_region(0, &k1024);
        a1024.add_region(1, &p1024);
        a1024.add_filled(2, n, -1);
        assert_matches_ref("sortby-1024-ties", &prog, &mut a1024, &mut regs)?;
    }

    // has_payload == false preserves unrelated payload region + allows payload == key
    {
        let prog_np = [OpV1::SortBy {
            key: 0,
            payload: 1,
            has_payload: false,
            tag: 2,
        }];
        let mut a = Arena::new();
        a.add_region(0, &[5, 2, 5, 1]);
        a.add_region(1, &[99, 88]);
        a.add_filled(2, 4, -5);
        let (_, _, _, rmask, wmask) = assert_matches_ref("sortby-no-payload", &prog_np, &mut a, &mut regs)?;
        let expected_mask = (1u16 << 0) | (1u16 << 2);
        if rmask != expected_mask || wmask != expected_mask || a.slice(1) != [99, 88] {
            return Err("sortby-no-payload mask or frame violation".into());
        }

        // Also allow inactive payload == key AND inactive payload == tag
        for (lbl, pl) in [("sortby-no-payload-alias-key", 0u8), ("sortby-no-payload-alias-tag", 2u8)] {
            let prog_alias_unused = [OpV1::SortBy {
                key: 0,
                payload: pl,
                has_payload: false,
                tag: 2,
            }];
            let mut au = Arena::new();
            au.add_region(0, &[3, 1, 3]);
            au.add_filled(2, 3, -1);
            let (_, _, _, rm, wm) = assert_matches_ref(lbl, &prog_alias_unused, &mut au, &mut regs)?;
            if rm != expected_mask || wm != expected_mask {
                return Err(format!("{lbl} unexpected masks"));
            }
        }
    }

    // Merge-intervals tie preservation
    {
        let prog_iv = [OpV1::SortBy {
            key: 0,
            payload: 1,
            has_payload: true,
            tag: 4,
        }];
        let mut a = Arena::new();
        a.add_region(0, &[8, 1, 1, 15, 1, 2]);
        a.add_region(1, &[10, 5, 2, 18, 8, 6]);
        a.add_filled(4, 6, 0);
        assert_matches_ref("sortby-intervals", &prog_iv, &mut a, &mut regs)?;
        if a.slice(1) != [5, 2, 8, 6, 10, 18] {
            return Err("sortby-intervals broke equal-start order".into());
        }
    }

    // All 6 negative SortBy rejections (exact RejectV1 + zero mutation)
    {
        let mut a = Arena::new();
        a.add_region(0, &[3, 1, 2]);
        a.add_region(1, &[10, 20]);
        a.add_filled(2, 3, 0);
        let mut r = [77i64; MAX_REGS];
        assert_rejected("sortby-short-payload", &prog, &a.regions, &mut a.mem, &mut r, RejectV1::BadRegionShape)?;

        let mut a2 = Arena::new();
        a2.add_region(0, &[3, 1, 2]);
        a2.add_region(1, &[10, 20, 30, 40]);
        a2.add_filled(2, 3, 0);
        assert_rejected("sortby-long-payload", &prog, &a2.regions, &mut a2.mem, &mut r, RejectV1::BadRegionShape)?;

        let mut a3 = Arena::new();
        a3.add_region(0, &[3, 1, 2]);
        a3.add_region(1, &[10, 20, 30]);
        a3.add_filled(2, 2, 0);
        assert_rejected("sortby-short-tag", &prog, &a3.regions, &mut a3.mem, &mut r, RejectV1::BadRegionShape)?;

        let mut a4 = Arena::new();
        a4.add_region(0, &[3, 1, 2]);
        a4.add_region(1, &[10, 20, 30]);
        a4.add_filled(2, 3, 0);
        assert_rejected(
            "sortby-alias-tag-key",
            &[OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 0 }],
            &a4.regions, &mut a4.mem, &mut r, RejectV1::BadOp,
        )?;
        assert_rejected(
            "sortby-alias-tag-payload",
            &[OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 1 }],
            &a4.regions, &mut a4.mem, &mut r, RejectV1::BadOp,
        )?;
        assert_rejected(
            "sortby-alias-key-payload",
            &[OpV1::SortBy { key: 0, payload: 0, has_payload: true, tag: 2 }],
            &a4.regions, &mut a4.mem, &mut r, RejectV1::BadOp,
        )?;
    }

    println!("  [PASS] v1-1. Step 2 stable SortBy (ties, i64::MIN/MAX, 1024-elem, has_payload=false, 6 rejections).");
    Ok(())
}

// ============================================================================
// Suite 2: Step 3 RedOp Monoids & Reduce / Scan
// ============================================================================

fn test_step3_monoids() -> Result<(), String> {
    let ops = [
        RedOp::Add,
        RedOp::Mul,
        RedOp::Xor,
        RedOp::And,
        RedOp::Or,
        RedOp::MinS,
        RedOp::MaxS,
    ];
    let edge_vals = [
        0i64,
        1,
        -1,
        2,
        -2,
        7,
        -13,
        0x5555_5555_5555_5555i64,
        -0x5555_5555_5555_5555i64,
        i64::MIN,
        i64::MAX,
        0x1234_5678_9ABC_DEF1i64,
    ];

    for &op in &ops {
        let id = red_identity(op);
        if id != ref_red_id(op) {
            return Err("red_identity mismatch vs ref".into());
        }
        for &a in &edge_vals {
            if eval_red(op, id, a) != a || eval_red(op, a, id) != a {
                return Err("RedOp identity law failed".into());
            }
            for &b in &edge_vals {
                if eval_red(op, a, b) != eval_red(op, b, a) {
                    return Err("RedOp commutativity failed".into());
                }
                for &c in &edge_vals {
                    if eval_red(op, eval_red(op, a, b), c) != eval_red(op, a, eval_red(op, b, c)) {
                        return Err("RedOp associativity failed".into());
                    }
                }
            }
        }
    }

    let sample = [3i64, -7, 0x1_0000_0003, 5, -1, 17, 0x7FFF_FFFF_FFFF_FF00, 9];
    let mut regs = [123i64; MAX_REGS];
    for &op in &ops {
        // Reduce empty & full + split-tree parity
        let prog_r = [OpV1::Reduce { dst_reg: 0, src: 0, op }];
        let mut a0 = Arena::new();
        a0.add_region(0, &[]);
        assert_matches_ref("reduce-empty", &prog_r, &mut a0, &mut regs)?;

        let mut af = Arena::new();
        af.add_region(0, &sample);
        assert_matches_ref("reduce-full", &prog_r, &mut af, &mut regs)?;
        let full = regs[0];
        for k in 0..=sample.len() {
            if eval_red(op, ref_fold(op, &sample[..k]), ref_fold(op, &sample[k..])) != full {
                return Err("Reduce split-tree parity failed".into());
            }
        }

        // Scan x 4 modes x (out-of-place, in-place, short-source)
        for &inclusive in &[false, true] {
            for &reverse in &[false, true] {
                let prog_oop = [OpV1::Scan { dst: 1, src: 0, op, inclusive, reverse }];
                let mut ao = Arena::new();
                ao.add_region(0, &sample);
                ao.add_filled(1, sample.len(), -55);
                assert_matches_ref("scan-oop", &prog_oop, &mut ao, &mut regs)?;

                let prog_ip = [OpV1::Scan { dst: 0, src: 0, op, inclusive, reverse }];
                let mut aip = Arena::new();
                aip.add_region(0, &sample);
                assert_matches_ref("scan-inplace", &prog_ip, &mut aip, &mut regs)?;

                let mut ash = Arena::new();
                ash.add_region(0, &sample[..3]);
                ash.add_filled(1, 6, 99);
                assert_matches_ref("scan-short-src", &prog_oop, &mut ash, &mut regs)?;
            }
        }
    }

    println!("  [PASS] v1-2. Step 3 RedOp monoids (7 ops x 12^3 triples, Reduce split-tree, Scan 4 modes x oop/in-place/short).");
    Ok(())
}

// ============================================================================
// Suite 3: Step 4 Independent Whole-Program Comparison Across All 20 OpV1s
// ============================================================================

fn test_step4_all_opcodes_and_inplace() -> Result<(), String> {
    // 3a. Exhaustive scalar UnOpV1 (7) + BinOpV1 (20) + SetSelect + SetRegionLen + Load/Store/Swap
    {
        let mut a = Arena::new();
        a.push_sentinel_gap(4, 0x5A5A_0000);
        a.add_region(0, &[10, 20, 30, 40]);
        a.push_sentinel_gap(3, 0x5B5B_0000);
        a.add_region(1, &[i64::MIN, -1, 0, 1, 42, i64::MAX]);
        a.push_sentinel_gap(4, 0x5C5C_0000);

        // Exhaustively observe EVERY UnOpV1 (7) and EVERY BinOpV1 (20) for BOTH SetBin and SetBinImm
        // across signed/unsigned edge inputs (no overwrite before observation!).
        let un_ops = [
            UnOpV1::Copy,
            UnOpV1::Neg,
            UnOpV1::BitNot,
            UnOpV1::LogNot,
            UnOpV1::Abs,
            UnOpV1::Popcnt,
            UnOpV1::BitRev32,
        ];
        let bin_ops = [
            BinOpV1::Add,
            BinOpV1::Sub,
            BinOpV1::Mul,
            BinOpV1::DivS,
            BinOpV1::RemS,
            BinOpV1::DivU,
            BinOpV1::RemU,
            BinOpV1::And,
            BinOpV1::Or,
            BinOpV1::Xor,
            BinOpV1::Shl,
            BinOpV1::ShrU,
            BinOpV1::ShrS,
            BinOpV1::Eq,
            BinOpV1::Ne,
            BinOpV1::LtS,
            BinOpV1::LeS,
            BinOpV1::LtU,
            BinOpV1::MinS,
            BinOpV1::MaxS,
            BinOpV1::Q16MulWide,
        ];
        let scalar_pairs = [
            (i64::MIN, -1i64),
            (i64::MIN, 0i64),
            (i64::MAX, 1i64),
            (-17i64, 65i64),
            (0x0123_4567_89AB_CDEFu64 as i64, 5i64),
            (0i64, 0i64),
        ];
        for &(lhs, rhs) in &scalar_pairs {
            // Observe all 7 UnOpV1s directly into regs[2..9]
            let mut p_un = vec![
                OpV1::SetConst { dst: 0, val: lhs },
                OpV1::SetConst { dst: 1, val: rhs },
            ];
            for (i, &uop) in un_ops.iter().enumerate() {
                p_un.push(OpV1::SetUn { dst: (2 + i) as u8, op: uop, src: 0 });
            }
            let mut au = Arena::new();
            let mut ru = [0i64; MAX_REGS];
            let (_, _, _, rm, wm) = assert_matches_ref("obs-all-unops", &p_un, &mut au, &mut ru)?;
            if rm != 0 || wm != 0 {
                return Err("pure scalar UnOp program must have 0/0 masks".into());
            }

            // Observe all 21 BinOpV1s via SetBin directly into regs[2..23]
            let mut p_bin = vec![
                OpV1::SetConst { dst: 0, val: lhs },
                OpV1::SetConst { dst: 1, val: rhs },
            ];
            for (i, &bop) in bin_ops.iter().enumerate() {
                p_bin.push(OpV1::SetBin { dst: (2 + i) as u8, op: bop, a: 0, b: 1 });
            }
            let mut ab = Arena::new();
            let mut rb = [0i64; MAX_REGS];
            assert_matches_ref("obs-all-setbin", &p_bin, &mut ab, &mut rb)?;

            // Observe all 21 BinOpV1s via SetBinImm directly into regs[2..23]
            let mut p_imm = vec![OpV1::SetConst { dst: 0, val: lhs }];
            for (i, &bop) in bin_ops.iter().enumerate() {
                p_imm.push(OpV1::SetBinImm { dst: (2 + i) as u8, op: bop, a: 0, imm: rhs });
            }
            let mut ai = Arena::new();
            let mut ri = [0i64; MAX_REGS];
            assert_matches_ref("obs-all-setbinimm", &p_imm, &mut ai, &mut ri)?;
        }

        // Single-element mem ops (SetRegionLen, SetSelect, Load, Store, Swap) + hand-checked masks
        let prog = [
            OpV1::SetConst { dst: 0, val: i64::MIN },
            OpV1::SetConst { dst: 1, val: -1 },
            OpV1::SetConst { dst: 2, val: 0 },
            OpV1::SetConst { dst: 3, val: 7 },
            OpV1::SetConst { dst: 4, val: 0x0123_4567_89AB_CDEFu64 as i64 },
            OpV1::SetRegionLen { dst: 5, region: 1 },
            OpV1::SetSelect { dst: 6, cond: 2, t: 3, f: 4 },
            OpV1::SetSelect { dst: 7, cond: 3, t: 3, f: 4 },
            OpV1::SetConst { dst: 20, val: 2 },
            OpV1::Load { dst: 21, region: 0, idx_reg: 20 },
            OpV1::Load { dst: 22, region: 0, idx_reg: 1 },  // idx = -1 -> 0
            OpV1::Load { dst: 23, region: 0, idx_reg: 3 },  // idx = 7 (OOB) -> 0
            OpV1::SetConst { dst: 24, val: 999 },
            OpV1::Store { region: 0, idx_reg: 20, val_reg: 24 },
            OpV1::Store { region: 0, idx_reg: 3, val_reg: 24 }, // OOB no-op
            OpV1::SetConst { dst: 25, val: 0 },
            OpV1::SetConst { dst: 26, val: 3 },
            OpV1::Swap { region: 0, idx_a_reg: 25, idx_b_reg: 26 },
            OpV1::Swap { region: 0, idx_a_reg: 25, idx_b_reg: 25 }, // self swap
            OpV1::Swap { region: 0, idx_a_reg: 25, idx_b_reg: 3 },  // OOB no-op
        ];

        let mut regs = [0x1111i64; MAX_REGS];
        let (_, _, _, rm, wm) = assert_matches_ref("all-scalar-and-single-mem", &prog, &mut a, &mut regs)?;
        if rm != (1u16 << 0) || wm != (1u16 << 0) {
            return Err("Load/Store/Swap/SetRegionLen masks mismatch".into());
        }
    }

    // 3b. Observed standalone Fill (pure overwrite: reads_mask==0, independent of old dst)
    //     + MapUn (disjoint + in-place + short-src) + MapBin (disjoint + dst==a + dst==b + dst==a==b + short-src)
    {
        let fill_prog = [
            OpV1::SetConst { dst: 0, val: 42 },
            OpV1::Fill { dst: 2, val_reg: 0 },
        ];
        let mut af1 = Arena::new();
        af1.add_filled(2, 5, -1);
        let mut af2 = Arena::new();
        af2.add_region(2, &[999, -888, 777, -666, 555]);
        let mut rf1 = [0i64; MAX_REGS];
        let mut rf2 = [0i64; MAX_REGS];
        let (_, _, _, rm1, wm1) = assert_matches_ref("standalone-fill-1", &fill_prog, &mut af1, &mut rf1)?;
        let (_, _, _, rm2, wm2) = assert_matches_ref("standalone-fill-2", &fill_prog, &mut af2, &mut rf2)?;
        if rm1 != 0 || wm1 != (1u16 << 2) || rm2 != 0 || wm2 != (1u16 << 2) || af1.slice(2) != [42; 5] || af2.slice(2) != [42; 5] {
            return Err("standalone Fill mask or pure-overwrite observation failed".into());
        }

        let mut a = Arena::new();
        a.push_sentinel_gap(2, 0x3333_0000);
        a.add_region(0, &[10, -20, 30, -40, 50]);
        a.add_region(1, &[3, 7, 11]); // intentionally shorter!
        a.add_filled(2, 5, -1);
        a.add_filled(3, 5, -2);
        a.push_sentinel_gap(2, 0x4444_0000);

        let prog = [
            OpV1::MapUn { dst: 3, src: 1, op: UnOpV1::Neg },         // short-src disjoint
            OpV1::MapUn { dst: 0, src: 0, op: UnOpV1::Abs },         // in-place dst==src
            OpV1::MapBin { dst: 2, a: 0, b: 1, op: BinOpV1::Sub },   // disjoint + short b
            OpV1::MapBin { dst: 0, a: 0, b: 2, op: BinOpV1::Sub },   // in-place dst==a
            OpV1::MapBin { dst: 2, a: 3, b: 2, op: BinOpV1::Sub },   // in-place dst==b
            OpV1::MapBin { dst: 3, a: 3, b: 3, op: BinOpV1::Mul },   // in-place dst==a==b
        ];
        let mut regs = [0i64; MAX_REGS];
        assert_matches_ref("mapun-mapbin-inplace", &prog, &mut a, &mut regs)?;
    }

    // 3c. Gather, Scatter (duplicate-index last-write-wins + OOB + short-val), Compact (truncated + suffix untouched), SortBy
    {
        let mut a = Arena::new();
        a.push_sentinel_gap(3, 0x7777_0000);
        a.add_region(0, &[100, 200, 300, 400]);                  // table
        a.add_region(1, &[2, -1, 0, 99, 2, 1]);                  // idx (contains OOB & dup 2)
        a.add_region(2, &[11, 22, 33, 44]);                      // short val for scatter
        a.add_filled(3, 7, -77);                                 // gather dst (longer than idx)
        a.add_region(4, &[1, 2, 3, 4, 5]);                       // scatter dst
        a.add_region(5, &[10, 20, 30, 40, 50, 60]);              // compact src
        a.add_region(6, &[1, 0, 5, 0, 1]);                       // compact mask (shorter than src -> 3 kept: 10, 30, 50)
        a.add_region(7, &[901, 902, 903, 904]);                  // compact dst (cap 4 -> 3 kept, suffix 904 untouched!)
        a.add_region(8, &[9, 9]);                                // small compact dst (cap 2 -> truncates 3 -> 2!)
        a.add_region(9, &[5, 2, 5, 1, 2]);                       // sort keys
        a.add_region(10, &[50, 20, 51, 10, 21]);                 // sort payload
        a.add_filled(11, 5, -1);                                 // sort tag
        a.push_sentinel_gap(3, 0x8888_0000);

        let prog = [
            OpV1::Gather { dst: 3, table: 0, idx: 1 },
            OpV1::Scatter { dst: 4, idx: 1, val: 2 },
            OpV1::Compact { dst: 7, dst_len_reg: 0, src: 5, mask: 6 },
            OpV1::Compact { dst: 8, dst_len_reg: 1, src: 5, mask: 6 },
            OpV1::SortBy { key: 9, payload: 10, has_payload: true, tag: 11 },
        ];
        let mut regs = [0i64; MAX_REGS];
        let (_, _, _, rm, wm) = assert_matches_ref("gather-scatter-compact-sortby", &prog, &mut a, &mut regs)?;
        let exp_r = (1u16 << 0) | (1u16 << 1) | (1u16 << 2) | (1u16 << 4)
            | (1u16 << 5) | (1u16 << 6) | (1u16 << 7) | (1u16 << 8)
            | (1u16 << 9) | (1u16 << 10) | (1u16 << 11);
        let exp_w = (1u16 << 3) | (1u16 << 4) | (1u16 << 7) | (1u16 << 8)
            | (1u16 << 9) | (1u16 << 10) | (1u16 << 11);
        if rm != exp_r || wm != exp_w {
            return Err(format!("gather-scatter-compact-sortby masks mismatch: got ({rm:#x},{wm:#x}) exp ({exp_r:#x},{exp_w:#x})"));
        }
        if regs[0] != 3 || regs[1] != 2 || a.slice(7) != [10, 30, 50, 904] || a.slice(8) != [10, 30] {
            return Err("Compact count or untouched suffix assertion failed".into());
        }
        // Scatter duplicate index 2: i=0 writes 11, i=4 writes 0 (short val zero-pad!) -> last write wins = 0
        if a.slice(4)[2] != 0 || a.slice(4)[0] != 33 {
            return Err("Scatter duplicate-index last-write-wins assertion failed".into());
        }

        // Accepted source/source aliases (Gather table==idx, Scatter idx==val, Compact src==mask)
        let mut asrc = Arena::new();
        asrc.add_region(0, &[1, 0, 2, 0]);       // shared src/table/idx/mask
        asrc.add_filled(1, 4, -1);               // gather dst
        asrc.add_region(2, &[90, 91, 92]);       // scatter dst
        asrc.add_filled(3, 4, -9);               // compact dst
        let prog_src_alias = [
            OpV1::Gather { dst: 1, table: 0, idx: 0 },
            OpV1::Scatter { dst: 2, idx: 0, val: 0 },
            OpV1::Compact { dst: 3, dst_len_reg: 2, src: 0, mask: 0 },
        ];
        let mut rsrc = [0i64; MAX_REGS];
        assert_matches_ref("accepted-source-source-aliases", &prog_src_alias, &mut asrc, &mut rsrc)?;
        if rsrc[2] != 2 || asrc.slice(3) != [1, 2, -9, -9] {
            return Err("Compact src==mask alias output mismatch".into());
        }

        // Accepted exact upper boundaries: MAX_PROG_OPS (512 ops) & MAX_FUEL (1_000_000 with cond=0)
        let max_ops_prog = vec![OpV1::SetConst { dst: 0, val: 7 }; MAX_PROG_OPS];
        let mut amax = Arena::new();
        let mut rmax = [0i64; MAX_REGS];
        assert_matches_ref("accepted-max-prog-ops", &max_ops_prog, &mut amax, &mut rmax)?;

        let max_fuel_prog = [
            OpV1::SetConst { dst: 0, val: 0 },
            OpV1::Repeat { fuel: MAX_FUEL, cond_reg: 0, body_len: 1 },
            OpV1::SetConst { dst: 1, val: 99 },
        ];
        let mut afuel = Arena::new();
        let mut rfuel = [0i64; MAX_REGS];
        let (_, _, f_mf, _, _) = assert_matches_ref("accepted-max-fuel-cond0", &max_fuel_prog, &mut afuel, &mut rfuel)?;
        if f_mf || rfuel[1] != 0 {
            return Err("MAX_FUEL with cond=0 must succeed without running body or exhausting fuel".into());
        }
    }

    println!("  [PASS] v1-3. Step 4 whole-program oracle bit-exact across Step 4 opcodes & all 21 BinOpV1s (MapSelect covered in v1-7).");
    Ok(())
}

fn test_step4_control_flow_fuel_composition_and_noninterference() -> Result<(), String> {
    // 4a. Nested If + Repeat + all 4 fuel_exhausted regimes (fuel=0 cond=0, fuel=0 cond!=0, exact completion, exhaustion + sticky)
    {
        // Program: count down r0 from initial value, summing r0 into r1, adding 100 on even via If
        // body_len = 9:
        //   0: r2 = r0 & 1
        //   1: If r2 (then=1, else=1)
        //   2:   r1 = r1 + r0
        //   3:   r1 = r1 + 100
        //   4: r0 = r0 - 1
        // Wait — check exact counts:
        let body = [
            OpV1::SetBinImm { dst: 2, op: BinOpV1::And, a: 0, imm: 1 },
            OpV1::If { cond_reg: 2, then_len: 1, else_len: 1 },
            OpV1::SetBin { dst: 1, op: BinOpV1::Add, a: 1, b: 0 },
            OpV1::SetBinImm { dst: 1, op: BinOpV1::Add, a: 1, imm: 100 },
            OpV1::SetBinImm { dst: 0, op: BinOpV1::Sub, a: 0, imm: 1 },
        ];
        let make_loop = |fuel: u32, init_r0: i64| -> Vec<OpV1> {
            let mut p = vec![
                OpV1::SetConst { dst: 0, val: init_r0 },
                OpV1::SetConst { dst: 1, val: 0 },
                OpV1::Repeat { fuel, cond_reg: 0, body_len: body.len() as u16 },
            ];
            p.extend_from_slice(&body);
            p
        };

        let mut regs = [0i64; MAX_REGS];
        // Case 1: fuel=0, cond=0 -> fuel_exhausted == false
        let mut a1 = Arena::new();
        let (_, _, f1, _, _) = assert_matches_ref("repeat-fuel0-cond0", &make_loop(0, 0), &mut a1, &mut regs)?;
        if f1 {
            return Err("fuel=0 with cond=0 must NOT exhaust fuel".into());
        }

        // Case 2: fuel=0, cond=3 -> fuel_exhausted == true
        let mut a2 = Arena::new();
        let (_, _, f2, _, _) = assert_matches_ref("repeat-fuel0-cond3", &make_loop(0, 3), &mut a2, &mut regs)?;
        if !f2 {
            return Err("fuel=0 with cond!=0 MUST exhaust fuel".into());
        }

        // Case 3: fuel=5, init_r0=5 -> finishes on exact 5th iteration -> fuel_exhausted == false
        let mut a3 = Arena::new();
        let (_, _, f3, _, _) = assert_matches_ref("repeat-exact-5", &make_loop(5, 5), &mut a3, &mut regs)?;
        if f3 || regs[0] != 0 {
            return Err("exact-fuel completion must have fuel_exhausted == false".into());
        }

        // Case 4: fuel=4, init_r0=5 -> exhausts fuel, followed by a clean Repeat(fuel=2, init=1) -> stays sticky true!
        let mut p4 = make_loop(4, 5);
        p4.extend_from_slice(&[
            OpV1::SetConst { dst: 3, val: 1 },
            OpV1::Repeat { fuel: 2, cond_reg: 3, body_len: 1 },
            OpV1::SetBinImm { dst: 3, op: BinOpV1::Sub, a: 3, imm: 1 },
        ]);
        let mut a4 = Arena::new();
        let (_, _, f4, _, _) = assert_matches_ref("repeat-exhaust-sticky", &p4, &mut a4, &mut regs)?;
        if !f4 || regs[0] != 1 || regs[3] != 0 {
            return Err("fuel_exhausted must be sticky true after exhaustion".into());
        }

        // Case 5: Empty program + empty If/Repeat bodies + live If-inside-If (all 4 branch combos)
        {
            let mut ae = Arena::new();
            let mut re = [55i64; MAX_REGS];
            let (s0, w0, fe, rm, wm) = assert_matches_ref("empty-prog", &[], &mut ae, &mut re)?;
            if s0 != 0 || w0 != 0 || fe || rm != 0 || wm != 0 {
                return Err("empty program certificate/steps mismatch".into());
            }

            let empty_cf = [
                OpV1::If { cond_reg: 0, then_len: 0, else_len: 0 },
                OpV1::Repeat { fuel: 3, cond_reg: 1, body_len: 0 },
            ];
            let mut aec = Arena::new();
            let mut rec = [0i64; MAX_REGS];
            rec[1] = 1; // cond!=0 with empty body -> runs 3 empty iterations and exhausts fuel!
            let (_, _, fec, _, _) = assert_matches_ref("empty-cf-exhaust", &empty_cf, &mut aec, &mut rec)?;
            if !fec {
                return Err("empty Repeat body with cond!=0 must exhaust fuel".into());
            }

            // Live If-inside-If covering all 4 (r0, r1) truth combinations
            let nested_if = [
                OpV1::If { cond_reg: 0, then_len: 3, else_len: 3 },
                // then: If r1 { r2 = 11 } else { r2 = 10 }
                OpV1::If { cond_reg: 1, then_len: 1, else_len: 1 },
                OpV1::SetConst { dst: 2, val: 11 },
                OpV1::SetConst { dst: 2, val: 10 },
                // else: If r1 { r2 = 1 } else { r2 = 0 }
                OpV1::If { cond_reg: 1, then_len: 1, else_len: 1 },
                OpV1::SetConst { dst: 2, val: 1 },
                OpV1::SetConst { dst: 2, val: 0 },
            ];
            for &(c0, c1, exp_r2) in &[(1, 1, 11), (1, 0, 10), (0, 1, 1), (0, 0, 0)] {
                let mut an = Arena::new();
                let mut rn = [0i64; MAX_REGS];
                rn[0] = c0;
                rn[1] = c1;
                assert_matches_ref("nested-if-if", &nested_if, &mut an, &mut rn)?;
                if rn[2] != exp_r2 {
                    return Err("nested If-inside-If wrong branch result".into());
                }
            }
        }

        // Case 6: Accepted nested Repeat-inside-Repeat (inner exhausts fuel, outer completes cleanly on exact fuel!)
        {
            // Outer runs 2 times (r0: 2 -> 1 -> 0, fuel=2 -> outer finishes cleanly);
            // Inner runs with r1=3 and fuel=2 (exhausts on every outer iter, adding 2 to r2 each time -> r2=4, fuel_exhausted=true!)
            let nested_rep = [
                OpV1::SetConst { dst: 0, val: 2 },
                OpV1::SetConst { dst: 2, val: 0 },
                OpV1::Repeat { fuel: 2, cond_reg: 0, body_len: 5 },
                OpV1::SetConst { dst: 1, val: 3 },
                OpV1::Repeat { fuel: 2, cond_reg: 1, body_len: 2 },
                OpV1::SetBinImm { dst: 2, op: BinOpV1::Add, a: 2, imm: 1 },
                OpV1::SetBinImm { dst: 1, op: BinOpV1::Sub, a: 1, imm: 1 },
                OpV1::SetBinImm { dst: 0, op: BinOpV1::Sub, a: 0, imm: 1 },
            ];
            let mut anr = Arena::new();
            let mut rnr = [0i64; MAX_REGS];
            let (_, _, fnr, _, _) = assert_matches_ref("nested-repeat-inner-exhaust", &nested_rep, &mut anr, &mut rnr)?;
            if !fnr || rnr[0] != 0 || rnr[1] != 1 || rnr[2] != 4 {
                return Err("nested Repeat inner exhaustion failed to propagate cleanly".into());
            }
        }
    }

    // 4b. Sequential composition + whole-arena frame + read-mask non-interference
    {
        let prog_a = [
            OpV1::MapUn { dst: 1, src: 0, op: UnOpV1::Neg },
            OpV1::Reduce { dst_reg: 0, src: 1, op: RedOp::Add },
        ];
        let prog_b = [
            OpV1::Fill { dst: 2, val_reg: 0 },
            OpV1::MapBin { dst: 2, a: 2, b: 0, op: BinOpV1::Xor },
        ];
        let mut prog_ab = Vec::new();
        prog_ab.extend_from_slice(&prog_a);
        prog_ab.extend_from_slice(&prog_b);

        let build_arena = |unread_val: i64, gap_seed: i64| -> Arena {
            let mut a = Arena::new();
            a.push_sentinel_gap(3, gap_seed);
            a.add_region(0, &[10, -25, 40, -5]);
            a.push_sentinel_gap(2, gap_seed + 100);
            a.add_filled(1, 4, 0);
            a.push_sentinel_gap(2, gap_seed + 200);
            a.add_filled(2, 4, 0);
            a.push_sentinel_gap(2, gap_seed + 300);
            a.add_region(3, &[unread_val, unread_val + 1, unread_val + 2]); // neither read nor written!
            a.push_sentinel_gap(3, gap_seed + 400);
            a
        };

        // Sequential composition check: exec(A); exec(B) == exec(A ++ B)
        let mut a_seq = build_arena(111, 0xAA00);
        let mut r_seq = [0i64; MAX_REGS];
        assert_matches_ref("seq-A", &prog_a, &mut a_seq, &mut r_seq)?;
        assert_matches_ref("seq-B", &prog_b, &mut a_seq, &mut r_seq)?;

        let mut a_cat = build_arena(111, 0xAA00);
        let mut r_cat = [0i64; MAX_REGS];
        let (_, _, _, rmask, wmask) = assert_matches_ref("seq-AB", &prog_ab, &mut a_cat, &mut r_cat)?;
        if a_seq.mem != a_cat.mem || r_seq != r_cat {
            return Err("Sequential composition exec(A);exec(B) != exec(A++B)".into());
        }

        // Check exact expected syntactic masks for prog_ab:
        // reads = {0} (MapUn) | {1} (Reduce) | {2, 0} (MapBin a=2,b=0) = {0,1,2}; writes = {1,2}
        let exp_ab_r = (1u16 << 0) | (1u16 << 1) | (1u16 << 2);
        let exp_ab_w = (1u16 << 1) | (1u16 << 2);
        if rmask != exp_ab_r || wmask != exp_ab_w {
            return Err(format!("seq-AB masks mismatch: got ({rmask:#x},{wmask:#x}) exp ({exp_ab_r:#x},{exp_ab_w:#x})"));
        }

        // Read-mask non-interference: mutate unread region 3 + all unmapped gaps -> identical regs & observed regions
        let mut a_mut = build_arena(-999_999, 0xBB00);
        let mut r_mut = [0i64; MAX_REGS];
        let (_, _, _, rmask2, wmask2) = assert_matches_ref("noninterf-mut", &prog_ab, &mut a_mut, &mut r_mut)?;
        if rmask != rmask2 || wmask != wmask2 || r_cat != r_mut {
            return Err("Read-mask non-interference violated on regs/masks".into());
        }
        for r in [0usize, 1, 2] {
            if a_cat.slice(r) != a_mut.slice(r) {
                return Err(format!("Read-mask non-interference violated on region {r}"));
            }
        }
        // Unmapped gaps & unread region 3 preserved in a_mut
        if a_mut.slice(3) != [-999_999, -999_998, -999_997] {
            return Err("Unread/unwritten region 3 was modified".into());
        }
        if a_mut.mem[0] != 0xBB00 || a_mut.mem[a_mut.mem.len() - 1] != 0xBB00 + 400 + (a_mut.mem.len() as i64 - 1) {
            return Err("Whole-arena unmapped sentinel cells were modified".into());
        }

        // Structured sequential composition across If/Repeat boundary
        let s_a = [
            OpV1::If { cond_reg: 0, then_len: 1, else_len: 1 },
            OpV1::SetConst { dst: 1, val: 3 },
            OpV1::SetConst { dst: 1, val: 2 },
        ];
        let s_b = [
            OpV1::Repeat { fuel: 5, cond_reg: 1, body_len: 2 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Add, a: 2, imm: 10 },
            OpV1::SetBinImm { dst: 1, op: BinOpV1::Sub, a: 1, imm: 1 },
        ];
        let mut s_ab = Vec::new();
        s_ab.extend_from_slice(&s_a);
        s_ab.extend_from_slice(&s_b);
        let mut as1 = Arena::new();
        let mut rs1 = [0i64; MAX_REGS];
        rs1[0] = 1;
        let (_, _, f_a, _, _) = assert_matches_ref("struct-seq-A", &s_a, &mut as1, &mut rs1)?;
        let (_, _, f_b, _, _) = assert_matches_ref("struct-seq-B", &s_b, &mut as1, &mut rs1)?;
        let mut as2 = Arena::new();
        let mut rs2 = [0i64; MAX_REGS];
        rs2[0] = 1;
        let (_, _, f_ab, _, _) = assert_matches_ref("struct-seq-AB", &s_ab, &mut as2, &mut rs2)?;
        if rs1 != rs2 || (f_a || f_b) != f_ab || rs2[2] != 30 {
            return Err("Structured sequential composition across If/Repeat boundary failed".into());
        }
    }

    println!("  [PASS] v1-4. Control flow, fuel_exhausted (exact + sticky), seq composition, arena frame & non-interference.");
    Ok(())
}

fn test_step4_rejections_and_peephole() -> Result<(), String> {
    let mut regs = [0x1234i64; MAX_REGS];

    // 5a. TooManyOps (> MAX_PROG_OPS = 512)
    {
        let prog = vec![OpV1::SetConst { dst: 0, val: 1 }; MAX_PROG_OPS + 1];
        let mut a = Arena::new();
        assert_rejected("reject-too-many-ops", &prog, &a.regions, &mut a.mem, &mut regs, RejectV1::TooManyOps)?;
    }

    // 5b. BadRegions (overlapping, OOB, len > MAX_REGION_LEN)
    {
        let prog = [OpV1::SetConst { dst: 0, val: 1 }];
        let mut regions = [RegionDesc { offset: 0, len: 0 }; MAX_REGIONS];
        let mut mem = vec![10i64; 16];
        regions[0] = RegionDesc { offset: 0, len: 6 };
        regions[1] = RegionDesc { offset: 5, len: 4 }; // overlaps [5..6)
        assert_rejected("reject-bad-regions-overlap", &prog, &regions, &mut mem, &mut regs, RejectV1::BadRegions)?;

        regions[1] = RegionDesc { offset: 12, len: 6 }; // 12 + 6 = 18 > 16
        assert_rejected("reject-bad-regions-oob", &prog, &regions, &mut mem, &mut regs, RejectV1::BadRegions)?;

        regions[0] = RegionDesc { offset: 0, len: MAX_REGION_LEN + 1 };
        regions[1] = RegionDesc { offset: 0, len: 0 };
        assert_rejected("reject-bad-regions-oversize", &prog, &regions, &mut mem, &mut regs, RejectV1::BadRegions)?;
    }

    // 5c. BadOp (bad reg, bad region, bad If span, fuel > MAX_FUEL, Gather/Scatter/Compact aliasing)
    {
        let mut a = Arena::new();
        a.add_region(0, &[1, 2, 3]);
        a.add_region(1, &[4, 5, 6]);
        assert_rejected(
            "reject-bad-op-reg",
            &[OpV1::SetConst { dst: MAX_REGS as u8, val: 0 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-region",
            &[OpV1::Fill { dst: MAX_REGIONS as u8, val_reg: 0 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-if-trunc",
            &[OpV1::If { cond_reg: 0, then_len: 2, else_len: 0 }, OpV1::SetConst { dst: 0, val: 1 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-fuel",
            &[OpV1::Repeat { fuel: MAX_FUEL + 1, cond_reg: 0, body_len: 0 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-repeat-trunc",
            &[OpV1::Repeat { fuel: 1, cond_reg: 0, body_len: 2 }, OpV1::SetConst { dst: 0, val: 1 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        // Both forbidden aliases for Gather, Scatter, Compact
        assert_rejected(
            "reject-bad-op-gather-alias-table",
            &[OpV1::Gather { dst: 0, table: 0, idx: 1 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-gather-alias-idx",
            &[OpV1::Gather { dst: 0, table: 1, idx: 0 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-scatter-alias-idx",
            &[OpV1::Scatter { dst: 0, idx: 0, val: 1 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-scatter-alias-val",
            &[OpV1::Scatter { dst: 0, idx: 1, val: 0 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-compact-alias-src",
            &[OpV1::Compact { dst: 0, dst_len_reg: 0, src: 0, mask: 1 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        assert_rejected(
            "reject-bad-op-compact-alias-mask",
            &[OpV1::Compact { dst: 0, dst_len_reg: 0, src: 1, mask: 0 }],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        // Bad op AFTER a valid mutating prefix must leave memory & regs completely untouched!
        assert_rejected(
            "reject-bad-op-after-mutating-prefix",
            &[
                OpV1::SetConst { dst: 0, val: 999 },
                OpV1::Fill { dst: 0, val_reg: 0 },
                OpV1::SetConst { dst: MAX_REGS as u8, val: 1 },
            ],
            &a.regions, &mut a.mem, &mut regs, RejectV1::BadOp,
        )?;
        // Long tag rejection (`BadRegionShape`)
        let mut a_lt = Arena::new();
        a_lt.add_region(0, &[3, 1, 2]);
        a_lt.add_region(1, &[10, 20, 30]);
        a_lt.add_filled(2, 4, 0);
        assert_rejected(
            "reject-sortby-long-tag",
            &[OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 2 }],
            &a_lt.regions, &mut a_lt.mem, &mut regs, RejectV1::BadRegionShape,
        )?;
    }

    // 5d. BoundOverflow (4 nested Repeat + zero-fuel recursive fit policy) + rejection priority order
    {
        let overflow_prog = [
            OpV1::Repeat { fuel: MAX_FUEL, cond_reg: 0, body_len: 4 },
            OpV1::Repeat { fuel: MAX_FUEL, cond_reg: 0, body_len: 3 },
            OpV1::Repeat { fuel: MAX_FUEL, cond_reg: 0, body_len: 2 },
            OpV1::Repeat { fuel: MAX_FUEL, cond_reg: 0, body_len: 1 },
            OpV1::SetConst { dst: 1, val: 7 },
        ];
        let mut a = Arena::new();
        assert_rejected("reject-bound-overflow", &overflow_prog, &a.regions, &mut a.mem, &mut regs, RejectV1::BoundOverflow)?;

        // Recursive fit policy: even fuel=0 wrapping an overflowing body must reject with BoundOverflow
        let mut zero_fuel_ovf = vec![OpV1::Repeat { fuel: 0, cond_reg: 0, body_len: overflow_prog.len() as u16 }];
        zero_fuel_ovf.extend_from_slice(&overflow_prog);
        assert_rejected("reject-zero-fuel-recursive-overflow", &zero_fuel_ovf, &a.regions, &mut a.mem, &mut regs, RejectV1::BoundOverflow)?;

        // Rejection priority order: TooManyOps > BadRegions > BadOp > BadRegionShape > BoundOverflow
        let mut bad_regions = [RegionDesc { offset: 0, len: 0 }; MAX_REGIONS];
        bad_regions[0] = RegionDesc { offset: 0, len: 5 };
        bad_regions[1] = RegionDesc { offset: 4, len: 5 }; // overlap
        let mut m10 = vec![0i64; 10];
        let too_many_bad = vec![OpV1::SetConst { dst: MAX_REGS as u8, val: 0 }; MAX_PROG_OPS + 1];
        assert_rejected("priority-toomany-over-badregions", &too_many_bad, &bad_regions, &mut m10, &mut regs, RejectV1::TooManyOps)?;
        assert_rejected(
            "priority-badregions-over-badop",
            &[OpV1::SetConst { dst: MAX_REGS as u8, val: 0 }],
            &bad_regions, &mut m10, &mut regs, RejectV1::BadRegions,
        )?;
        let mut a_pri = Arena::new();
        a_pri.add_region(0, &[1, 2, 3]);
        a_pri.add_region(1, &[10, 20]); // shape mismatch for SortBy
        a_pri.add_filled(2, 3, 0);
        assert_rejected(
            "priority-badop-over-badshape",
            &[
                OpV1::SetConst { dst: MAX_REGS as u8, val: 0 },
                OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 2 },
            ],
            &a_pri.regions, &mut a_pri.mem, &mut regs, RejectV1::BadOp,
        )?;
        let mut shape_and_ovf = vec![OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 2 }];
        shape_and_ovf.extend_from_slice(&overflow_prog);
        assert_rejected("priority-badshape-over-overflow", &shape_and_ovf, &a_pri.regions, &mut a_pri.mem, &mut regs, RejectV1::BadRegionShape)?;
    }

    // 5e. Peephole `simplify_scalar_op` equivalence check via `exec_prog_v1` + identity on non-scalar ops
    {
        for non_scalar in [
            OpV1::SetRegionLen { dst: 0, region: 0 },
            OpV1::Fill { dst: 0, val_reg: 1 },
            OpV1::MapSelect { dst: 0, cond: 1, t: 2, f: 3 },
            OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 2 },
            OpV1::If { cond_reg: 0, then_len: 0, else_len: 0 },
            OpV1::Repeat { fuel: 1, cond_reg: 0, body_len: 0 },
        ] {
            if simplify_scalar_op(non_scalar) != non_scalar {
                return Err("simplify_scalar_op must be identity on non-scalar ops".into());
            }
        }
        let candidates = [
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Add, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Sub, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Mul, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Mul, a: 0, imm: 1 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::And, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::And, a: 0, imm: -1 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Or, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Xor, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Q16MulWide, a: 0, imm: 65536 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Q16MulWide, a: 0, imm: 0 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Q16MulWide, a: 0, imm: 32768 },
            OpV1::SetBin { dst: 2, op: BinOpV1::Sub, a: 0, b: 0 },
            OpV1::SetBin { dst: 2, op: BinOpV1::Xor, a: 0, b: 0 },
            OpV1::SetBin { dst: 2, op: BinOpV1::And, a: 0, b: 0 },
            OpV1::SetBin { dst: 2, op: BinOpV1::Or, a: 0, b: 0 },
            OpV1::SetBin { dst: 2, op: BinOpV1::MinS, a: 0, b: 0 },
            OpV1::SetBin { dst: 2, op: BinOpV1::MaxS, a: 0, b: 0 },
            OpV1::SetSelect { dst: 2, cond: 1, t: 0, f: 0 },
        ];
        let a = Arena::new();
        for &op in &candidates {
            let simp = simplify_scalar_op(op);
            if op_reg_writes_mask(simp) != op_reg_writes_mask(op)
                || (op_reg_reads_mask(simp) & !op_reg_reads_mask(op)) != 0
            {
                return Err("simplify_scalar_op violated register footprint preservation".into());
            }
            for &x in &[0i64, 1, -1, 42, -99, i64::MIN, i64::MAX] {
                let mut r1 = [0i64; MAX_REGS];
                let mut r2 = [0i64; MAX_REGS];
                r1[0] = x;
                r2[0] = x;
                r1[1] = x ^ 1;
                r2[1] = x ^ 1;
                let mut m1 = Vec::new();
                let mut m2 = Vec::new();
                let res1 = exec_prog_v1(&[op], &a.regions, &mut m1, &mut r1);
                let res2 = exec_prog_v1(&[simp], &a.regions, &mut m2, &mut r2);
                if !res1.ok || !res2.ok || r1 != r2 || res1.steps != res2.steps {
                    return Err("simplify_scalar_op broke execution or step equivalence".into());
                }
            }
        }
    }

    println!("  [PASS] v1-5. All 5 explicit RejectV1 variants (zero mutation) + simplify_scalar_op equivalence verified.");
    Ok(())
}

// ============================================================================
// Suite 6: Step 5 Frozen Contracts (Exact Steps, Register Effects, Fuel OR, SourceBeat)
// ============================================================================

fn test_step5_contracts_registers_steps_and_sourcebeat() -> Result<(), String> {
    // 6a. Canonical `SourceBeat` reference example (`docs/SOURCE-BEAT-SPEC.md` §2):
    //     Single row x=3, prior count=0 -> write x=7, old_x=prev(x), new_x=curr(x), count=count_rows(old_x < new_x)
    //     Beat 1: (x, old_x, new_x, count) = (7, 3, 7, 1)
    //     Beat 2: (x, old_x, new_x, count) = (7, 7, 7, 0)
    //     Zero-row control: count == 0 even when count_reg started at dirty 999!
    {
        // Region map: r0=committed_x (RO input), r1=next_x, r2=old_x, r3=new_x, r4=lt_mask
        let source_beat_prog = [
            OpV1::SetConst { dst: 0, val: 7 },
            OpV1::Fill { dst: 1, val_reg: 0 },
            OpV1::MapUn { dst: 2, src: 0, op: UnOpV1::Copy },
            OpV1::MapUn { dst: 3, src: 1, op: UnOpV1::Copy },
            OpV1::MapBin { dst: 4, a: 2, b: 3, op: BinOpV1::LtS },
            OpV1::Reduce { dst_reg: 1, src: 4, op: RedOp::Add },
        ];

        // Beat 1: committed_x = [3]
        let mut a1 = Arena::new();
        a1.add_region(0, &[3]);
        a1.add_filled(1, 1, 0);
        a1.add_filled(2, 1, 0);
        a1.add_filled(3, 1, 0);
        a1.add_filled(4, 1, 0);
        let mut r1 = [0i64; MAX_REGS];
        r1[1] = 0;   // prior count = 0
        r1[17] = 555; // untouched register must survive (register frame)
        let (s1, w1, f1, rm1, wm1) = assert_matches_ref("sourcebeat-b1", &source_beat_prog, &mut a1, &mut r1)?;
        // committed_x (r0) is strictly RO (not in wm1!) -> candidate next_x=7, old_x=3, new_x=7, count=1
        if f1 || (wm1 & 1) != 0 || a1.slice(0) != [3] || a1.slice(1) != [7] || a1.slice(2) != [3] || a1.slice(3) != [7] || r1[1] != 1 {
            return Err("SourceBeat beat 1 output or RO-input invariant mismatch".into());
        }
        // Expected exact steps for nrows=1: 1 (SetConst) + 5*(1+1) (Fill, MapUn, MapUn, MapBin, Reduce) = 11 == work_bound
        if s1 != 11 || w1 != 11 || rm1 != ((1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4)) {
            return Err(format!("SourceBeat beat 1 steps/masks mismatch: s={s1} w={w1} rm={rm1:#x}"));
        }
        if r1[17] != 555 {
            return Err("SourceBeat beat 1 clobbered unwritten register r17".into());
        }

        // Beat 2: publish candidate next_x ([7]) as committed_x -> expect (7, 7, 7, 0)
        let mut a2 = Arena::new();
        a2.add_region(0, a1.slice(1));
        a2.add_filled(1, 1, 0);
        a2.add_filled(2, 1, 0);
        a2.add_filled(3, 1, 0);
        a2.add_filled(4, 1, 0);
        let mut r2 = [0i64; MAX_REGS];
        r2[1] = r1[1]; // prior count = 1; must be overwritten with 0!
        let (_, _, f2, _, _) = assert_matches_ref("sourcebeat-b2", &source_beat_prog, &mut a2, &mut r2)?;
        if f2 || a2.slice(1) != [7] || a2.slice(2) != [7] || a2.slice(3) != [7] || r2[1] != 0 {
            return Err("SourceBeat beat 2 output mismatch (expected 7,7,7,0)".into());
        }

        // Zero-row control: nrows=0 -> count MUST be 0 even with dirty incoming r1=999
        let mut a0 = Arena::new();
        for rid in 0..5 {
            a0.add_filled(rid, 0, 0);
        }
        let mut r0 = [999i64; MAX_REGS];
        let (s0, _, f0, _, _) = assert_matches_ref("sourcebeat-zero-rows", &source_beat_prog, &mut a0, &mut r0)?;
        if f0 || r0[1] != 0 || s0 != 6 {
            return Err(format!("SourceBeat zero-row control mismatch: r1={} steps={s0}", r0[1]));
        }
    }

    // 6b. Register + memory non-interference with DIFFERING starting registers (drops s2.regs == s1.regs!),
    //     testing BOTH the expensive `r0=1` arm (19 steps) AND the cheap `r0=0` arm (2 steps) against
    //     `work_bound == 39`, PLUS the top register bit `r31` (`1u32 << 31 = 0x8000_0000`)!
    {
        // Reads regs {0 (If cond), 1 (Repeat cond + Sub), 2 (Load idx), 3 (Add + Fill), 4 (Add)};
        // writes regs {1, 3, 4}; reads mem {0}; writes mem {1}.
        let prog = [
            OpV1::If { cond_reg: 0, then_len: 5, else_len: 1 },
            // then: repeat while r1 != 0 (fuel 8): load r4 = mem[0][r2]; r3 += r4; r1 -= 1
            OpV1::Repeat { fuel: 8, cond_reg: 1, body_len: 3 },
            OpV1::Load { dst: 4, region: 0, idx_reg: 2 },
            OpV1::SetBin { dst: 3, op: BinOpV1::Add, a: 3, b: 4 },
            OpV1::SetBinImm { dst: 1, op: BinOpV1::Sub, a: 1, imm: 1 },
            OpV1::Fill { dst: 1, val_reg: 3 },
            // else: r3 = 77
            OpV1::SetConst { dst: 3, val: 77 },
        ];

        let build = |unread_mem: i64| -> Arena {
            let mut a = Arena::new();
            a.add_region(0, &[10, 20, 30, 40]);
            a.add_filled(1, 4, 0);
            a.add_region(2, &[unread_mem, unread_mem ^ 1]); // unread/unwritten region
            a
        };

        // Arm 1: `r0=1`, `r1=3` -> exact 19 steps (1 If + 1 Repeat + 3*(1+3) + (1+4) Fill), work_bound == 39
        let mut a1 = build(111);
        let mut a2 = build(-777_777);
        let mut r1 = [0i64; MAX_REGS];
        let mut r2 = [0i64; MAX_REGS];
        for r in 5..MAX_REGS {
            r1[r] = (r as i64) * 1000 + 7;
            r2[r] = -((r as i64) * 999_999 + 13);
        }
        for regs in [&mut r1, &mut r2] {
            regs[0] = 1;
            regs[1] = 3;
            regs[2] = 2;
            regs[3] = 5;
            regs[4] = 0;
        }
        r1[31] = 12345;
        r2[31] = -98765;

        let (s1, w1, f1, _, _) = assert_matches_ref("reg-noninterf-then-1", &prog, &mut a1, &mut r1)?;
        let (s2, w2, f2, _, _) = assert_matches_ref("reg-noninterf-then-2", &prog, &mut a2, &mut r2)?;
        if s1 != 19 || s2 != 19 || w1 != 39 || w2 != 39 || f1 || f2 {
            return Err(format!("reg-noninterf-then steps/fuel mismatch: s=({s1},{s2}) w=({w1},{w2}) f=({f1},{f2})"));
        }
        if a1.slice(1) != [95, 95, 95, 95] || a1.slice(1) != a2.slice(1) || r1[3] != 95 || r2[3] != 95 {
            return Err("reg-noninterf-then observed outputs diverged".into());
        }
        for r in 5..MAX_REGS {
            let exp1 = if r == 31 { 12345 } else { (r as i64) * 1000 + 7 };
            let exp2 = if r == 31 { -98765 } else { -((r as i64) * 999_999 + 13) };
            if r1[r] != exp1 || r2[r] != exp2 {
                return Err(format!("register frame violated on r{r}"));
            }
        }

        // Arm 2: `r0=0` (else branch) -> exact 2 steps (1 If + 1 SetConst), work_bound == 39, mem[1] untouched!
        let mut ae1 = build(222);
        let mut ae2 = build(-888);
        let mut re1 = [0i64; MAX_REGS];
        let mut re2 = [0i64; MAX_REGS];
        for r in 5..MAX_REGS {
            re1[r] = r as i64;
            re2[r] = -(r as i64) - 1;
        }
        let (se1, we1, fe1, _, _) = assert_matches_ref("reg-noninterf-else-1", &prog, &mut ae1, &mut re1)?;
        let (se2, we2, fe2, _, _) = assert_matches_ref("reg-noninterf-else-2", &prog, &mut ae2, &mut re2)?;
        if se1 != 2 || se2 != 2 || we1 != 39 || we2 != 39 || fe1 || fe2 || re1[3] != 77 || re2[3] != 77 || ae1.slice(1) != [0, 0, 0, 0] {
            return Err(format!("reg-noninterf-else mismatch: s=({se1},{se2}) w=({we1},{we2}) r3=({},{})", re1[3], re2[3]));
        }

        // Top register bit (`r31`, bit 31 = 0x8000_0000) read/write/frame check!
        let top_reg_prog = [
            OpV1::SetBinImm { dst: 31, op: BinOpV1::Add, a: 31, imm: 5 },
            OpV1::If { cond_reg: 31, then_len: 1, else_len: 0 },
            OpV1::SetConst { dst: 30, val: 1 },
        ];
        let mut atop = Arena::new();
        let mut rtop = [0i64; MAX_REGS];
        rtop[31] = 10;
        rtop[0] = 777;
        let cert_top = certify_prog_v1_checked(&top_reg_prog, &atop.regions, 0)
            .map_err(|e| format!("top-reg cert failed: {}", fmt_reject(e)))?;
        if cert_top.reg_reads_mask != (1u32 << 31) || cert_top.reg_writes_mask != ((1u32 << 31) | (1u32 << 30)) {
            return Err(format!(
                "top-reg r31 masks mismatch: rr={:#010x} rw={:#010x}",
                cert_top.reg_reads_mask, cert_top.reg_writes_mask
            ));
        }
        assert_matches_ref("top-reg-r31", &top_reg_prog, &mut atop, &mut rtop)?;
        if rtop[31] != 15 || rtop[30] != 1 || rtop[0] != 777 {
            return Err("top-reg r31 execution/frame mismatch".into());
        }
    }

    // 6c. Sequential `fuel_exhausted` OR-composition + exact step additivity across (exhaust ++ clean)
    {
        let prog_exhaust = [
            OpV1::SetConst { dst: 0, val: 5 },
            OpV1::Repeat { fuel: 3, cond_reg: 0, body_len: 1 },
            OpV1::SetBinImm { dst: 0, op: BinOpV1::Sub, a: 0, imm: 1 },
        ];
        let prog_clean = [
            OpV1::SetConst { dst: 1, val: 2 },
            OpV1::Repeat { fuel: 10, cond_reg: 1, body_len: 2 },
            OpV1::SetBinImm { dst: 2, op: BinOpV1::Add, a: 2, imm: 10 },
            OpV1::SetBinImm { dst: 1, op: BinOpV1::Sub, a: 1, imm: 1 },
        ];
        let mut prog_cat = Vec::new();
        prog_cat.extend_from_slice(&prog_exhaust);
        prog_cat.extend_from_slice(&prog_clean);

        let mut a_a = Arena::new();
        let mut r_a = [0i64; MAX_REGS];
        let (sa, _, fa, _, _) = assert_matches_ref("fuel-or-A", &prog_exhaust, &mut a_a, &mut r_a)?;
        let (sb, wb, fb, _, _) = assert_matches_ref("fuel-or-B", &prog_clean, &mut a_a, &mut r_a)?;

        let mut a_cat = Arena::new();
        let mut r_cat = [0i64; MAX_REGS];
        let (sab, wab, fab, _, _) = assert_matches_ref("fuel-or-AB", &prog_cat, &mut a_cat, &mut r_cat)?;
        if !fa || fb || !fab || r_a != r_cat || sab != sa + sb || sab >= wab || sb >= wb {
            return Err(format!(
                "fuel OR / step additivity failed: fa={fa} fb={fb} fab={fab} sa={sa} sb={sb} sab={sab} wab={wab}"
            ));
        }
    }

    // 6d. `SortBy` actual executed heapsort event count (n=1 -> 2 < 4 allowance; n=8 varies by input
    //     order, matching our independent heapsort event oracle bit-for-bit and always <= work_bound!)
    {
        let sort_prog = [OpV1::SortBy { key: 0, payload: 1, has_payload: true, tag: 2 }];

        // n=1 case: actual executed steps == 2 < 4 == work_bound (Astra's exact counterexample!)
        let mut a1 = Arena::new();
        a1.add_region(0, &[42]);
        a1.add_region(1, &[9]);
        a1.add_filled(2, 1, 0);
        let mut r1 = [0i64; MAX_REGS];
        let (s1, w1, _, _, _) = assert_matches_ref("sortby-actual-n1", &sort_prog, &mut a1, &mut r1)?;
        if s1 != 2 || w1 != 4 {
            return Err(format!("SortBy n=1 expected actual steps=2 < work_bound=4, got s={s1} w={w1}"));
        }

        // n=8 sorted vs reversed vs all-equal: actual steps match independent heapsort event trace & <= work_bound
        let mut observed_steps = Vec::new();
        for keys in [
            [1i64, 2, 3, 4, 5, 6, 7, 8],
            [8i64, 7, 6, 5, 4, 3, 2, 1],
            [42i64, 42, 42, 42, 42, 42, 42, 42],
        ] {
            let mut a = Arena::new();
            a.add_region(0, &keys);
            a.add_region(1, &[10, 20, 30, 40, 50, 60, 70, 80]);
            a.add_filled(2, 8, 0);
            let mut regs = [0i64; MAX_REGS];
            let (s, w, _, _, _) = assert_matches_ref("sortby-actual-n8", &sort_prog, &mut a, &mut regs)?;
            if s >= w {
                return Err(format!("SortBy n=8 actual steps unexpectedly equaled worst-case allowance: s={s} w={w}"));
            }
            observed_steps.push(s);
        }
        // Sorted vs reversed heapsort take strictly different numbers of sift swaps!
        if observed_steps[0] == observed_steps[1] {
            return Err(format!("SortBy sorted vs reversed unexpectedly reported identical steps: {observed_steps:?}"));
        }
    }

    println!("  [PASS] v1-6. Step 5 contracts (exact steps, reg masks/frame/non-interference, fuel OR, SourceBeat example) verified.");
    Ok(())
}

// ============================================================================
// Suite 7: Step 6 (`Q16MulWide`, `MapSelect`, & 14-Region Black-Hole Orbit Fit)
// ============================================================================

fn ref_blackhole_orbit_beat(
    prev_x: &[i64],
    prev_y: &[i64],
    prev_vx: &[i64],
    prev_vy: &[i64],
) -> (Vec<i64>, Vec<i64>, Vec<i64>, Vec<i64>, i64) {
    const HORIZON_R2: i64 = 32_768; // 0.5
    const NEAR_R2: i64 = 98_304;    // 1.5
    const MID_R2: i64 = 294_912;    // 4.5
    const K_NEAR: i64 = 8_192;      // 0.125
    const K_MID: i64 = 4_096;       // 0.0625
    const K_FAR: i64 = 1_024;       // 0.015625
    const DT: i64 = 16_384;         // 0.25

    let q16 = |a: i64, b: i64| -> i64 { ((a as i128) * (b as i128)).div_euclid(65536i128) as i64 };
    let n = prev_x.len();
    let mut out_x = Vec::with_capacity(n);
    let mut out_y = Vec::with_capacity(n);
    let mut out_vx = Vec::with_capacity(n);
    let mut out_vy = Vec::with_capacity(n);
    let mut post_inside: i64 = 0;

    for i in 0..n {
        let px = prev_x[i];
        let py = prev_y[i];
        let pvx = prev_vx[i];
        let pvy = prev_vy[i];
        let r2 = q16(px, px).wrapping_add(q16(py, py));
        let k = if r2 < NEAR_R2 {
            K_NEAR
        } else if r2 < MID_R2 {
            K_MID
        } else {
            K_FAR
        };
        let ax = q16(px.wrapping_neg(), k);
        let ay = q16(py.wrapping_neg(), k);
        let nvx = if r2 < HORIZON_R2 { 0 } else { pvx.wrapping_add(ax) };
        let nvy = if r2 < HORIZON_R2 { 0 } else { pvy.wrapping_add(ay) };
        let nx = px.wrapping_add(q16(nvx, DT));
        let ny = py.wrapping_add(q16(nvy, DT));
        let post_r2 = q16(nx, nx).wrapping_add(q16(ny, ny));
        if post_r2 < HORIZON_R2 {
            post_inside = post_inside.wrapping_add(1);
        }
        out_x.push(nx);
        out_y.push(ny);
        out_vx.push(nvx);
        out_vy.push(nvy);
    }
    (out_x, out_y, out_vx, out_vy, post_inside)
}

fn test_step6_q16_mul_wide_map_select_and_blackhole_orbit() -> Result<(), String> {
    // 7a. `Q16MulWide` exhaustive 15x15 edge grid + identities + floor rounding + non-assoc & negation witnesses
    {
        let edges: [i64; 15] = [
            0, 1, -1, 128, 256, 32_768, -32_768, 65_536, -65_536, 65_537, -65_537,
            131_072, 1i64 << 31, i64::MAX, i64::MIN,
        ];
        for &a in &edges {
            if total_q16_mul_wide(a, 65_536) != a || total_q16_mul_wide(65_536, a) != a {
                return Err(format!("Q16MulWide identity 65536 failed on {a}"));
            }
            if total_q16_mul_wide(a, 0) != 0 || total_q16_mul_wide(0, a) != 0 {
                return Err(format!("Q16MulWide zero absorption failed on {a}"));
            }
            for &b in &edges {
                let got = total_q16_mul_wide(a, b);
                let exp = ref_eval_bin(BinOpV1::Q16MulWide, a, b);
                if got != exp {
                    return Err(format!("Q16MulWide({a}, {b}) mismatch: got={got} exp={exp}"));
                }
                if total_q16_mul_wide(b, a) != got {
                    return Err(format!("Q16MulWide commutativity failed on ({a}, {b})"));
                }
            }
        }
        // Specific floor-toward--inf & 128-bit wrap spots
        let exact_checks = [
            (-1i64, 1i64, -1i64),
            (-1, 32_768, -1),
            (-1, 65_536, -1),
            (-1, 65_537, -2),
            (1, 32_768, 0),
            (i64::MIN, i64::MIN, 0),
            (i64::MIN, i64::MAX, 1i64 << 47),
            (i64::MAX, i64::MAX, -(1i64 << 48)),
        ];
        for &(a, b, exp) in &exact_checks {
            let got = total_q16_mul_wide(a, b);
            if got != exp {
                return Err(format!("Q16MulWide exact check ({a}, {b}) failed: got={got} exp={exp}"));
            }
        }
        // Non-associativity witness & negation non-distribution witness
        let lhs_assoc = total_q16_mul_wide(total_q16_mul_wide(256, 128), 131_072);
        let rhs_assoc = total_q16_mul_wide(256, total_q16_mul_wide(128, 131_072));
        if lhs_assoc != 0 || rhs_assoc != 1 {
            return Err(format!("Q16MulWide non-assoc witness mismatch: lhs={lhs_assoc} rhs={rhs_assoc}"));
        }
        let neg_inside = total_q16_mul_wide(-1, 32_768);
        let neg_outside = total_q16_mul_wide(1, 32_768).wrapping_neg();
        if neg_inside != -1 || neg_outside != 0 {
            return Err(format!("Q16MulWide negation witness mismatch: inside={neg_inside} outside={neg_outside}"));
        }
        // Peephole rules for Q16MulWide (65536 -> Copy, 0 -> SetConst(0), 32768 -> unchanged)
        if simplify_scalar_op(OpV1::SetBinImm { dst: 4, op: BinOpV1::Q16MulWide, a: 2, imm: 65_536 })
            != (OpV1::SetUn { dst: 4, op: UnOpV1::Copy, src: 2 })
        {
            return Err("simplify_scalar_op did not fold Q16MulWide(_, 65536) to Copy".into());
        }
        if simplify_scalar_op(OpV1::SetBinImm { dst: 4, op: BinOpV1::Q16MulWide, a: 2, imm: 0 })
            != (OpV1::SetConst { dst: 4, val: 0 })
        {
            return Err("simplify_scalar_op did not fold Q16MulWide(_, 0) to SetConst(0)".into());
        }
        let half_op = OpV1::SetBinImm { dst: 4, op: BinOpV1::Q16MulWide, a: 2, imm: 32_768 };
        if simplify_scalar_op(half_op) != half_op {
            return Err("simplify_scalar_op unexpectedly rewrote Q16MulWide(_, 32768)".into());
        }
    }

    // 7b. `MapSelect`: all 8 in-place aliasing patterns, zero-padded short inputs, masks, non-interference & OOB rejection
    {
        // Disjoint with short cond, short t, short f + exact masks & span==1
        let mut a = Arena::new();
        a.push_sentinel_gap(2, 0x5511_0000);
        a.add_region(0, &[1, 0, -5, 0]);                 // short cond (len 4 -> k=4,5 pad 0 -> choose f!)
        a.add_region(1, &[100, 200, 300]);               // short t (len 3)
        a.add_region(2, &[10, 20, 30, 40, 50]);          // short f (len 5 -> k=5 pads 0!)
        a.add_filled(3, 6, -999);                        // dst (len 6)
        a.add_region(4, &[777, 888, 999]);               // untouched bystander
        a.push_sentinel_gap(2, 0x5522_0000);

        let p_disj = [OpV1::MapSelect { dst: 3, cond: 0, t: 1, f: 2 }];
        let mut regs = [0x1234i64; MAX_REGS];
        let (steps, work, fuel, rm, wm) = assert_matches_ref("mapselect-disjoint-short", &p_disj, &mut a, &mut regs)?;
        let exp_rm = (1u16 << 0) | (1u16 << 1) | (1u16 << 2);
        let exp_wm = 1u16 << 3;
        if steps != 7 || work != 7 || fuel || rm != exp_rm || wm != exp_wm {
            return Err(format!("MapSelect disjoint cert mismatch: steps={steps} work={work} rm={rm:#x} wm={wm:#x}"));
        }
        // k=0: c=1->t[0]=100, k=1: c=0->f[1]=20, k=2: c=-5->t[2]=300, k=3: c=0->f[3]=40, k=4: pad c=0->f[4]=50, k=5: pad c=0->pad f=0
        if a.slice(3) != [100, 20, 300, 40, 50, 0] || a.slice(4) != [777, 888, 999] {
            return Err(format!("MapSelect disjoint output mismatch: {:?}", a.slice(3)));
        }

        // Selected missing true-branch element + in-place `dst == cond` with unequal lengths:
        // D=C=[1, -1, 0], T=[7], F=[3, 4, 5] -> k=1 has cond=-1 != 0 and missing T[1] -> pads 0 -> [7, 0, 5]!
        {
            let mut a_miss_t = Arena::new();
            a_miss_t.add_region(0, &[1, -1, 0]);
            a_miss_t.add_region(1, &[7]);
            a_miss_t.add_region(2, &[3, 4, 5]);
            let mut r_mt = [0i64; MAX_REGS];
            assert_matches_ref(
                "mapselect-inplace-missing-t",
                &[OpV1::MapSelect { dst: 0, cond: 0, t: 1, f: 2 }],
                &mut a_miss_t,
                &mut r_mt,
            )?;
            if a_miss_t.slice(0) != [7, 0, 5] {
                return Err(format!("MapSelect selected missing-t mismatch: {:?}", a_miss_t.slice(0)));
            }
        }

        // All 7 non-disjoint in-place aliasing patterns (dst==cond, dst==t, dst==f, pairs, all-4) + empty dst
        let alias_cases: [(&str, OpV1); 8] = [
            ("mapselect-dst-eq-cond", OpV1::MapSelect { dst: 0, cond: 0, t: 1, f: 2 }),
            ("mapselect-dst-eq-t", OpV1::MapSelect { dst: 1, cond: 0, t: 1, f: 2 }),
            ("mapselect-dst-eq-f", OpV1::MapSelect { dst: 2, cond: 0, t: 1, f: 2 }),
            ("mapselect-dst-eq-cond-t", OpV1::MapSelect { dst: 0, cond: 0, t: 0, f: 2 }),
            ("mapselect-dst-eq-cond-f", OpV1::MapSelect { dst: 0, cond: 0, t: 1, f: 0 }),
            ("mapselect-dst-eq-t-f", OpV1::MapSelect { dst: 1, cond: 0, t: 1, f: 1 }),
            ("mapselect-all-same", OpV1::MapSelect { dst: 0, cond: 0, t: 0, f: 0 }),
            ("mapselect-cond-eq-t", OpV1::MapSelect { dst: 3, cond: 0, t: 0, f: 2 }),
        ];
        for &(label, op) in &alias_cases {
            let mut aa = Arena::new();
            aa.push_sentinel_gap(1, 0x6001);
            aa.add_region(0, &[0, 7, -3, 0, 9]);
            aa.add_region(1, &[11, 22, 33, 44, 55]);
            aa.add_region(2, &[-11, -22, -33, -44, -55]);
            aa.add_filled(3, 5, 999);
            aa.push_sentinel_gap(1, 0x6002);
            let mut r = [0i64; MAX_REGS];
            let (st, wk, _, _, _) = assert_matches_ref(label, &[op], &mut aa, &mut r)?;
            if st != 6 || wk != 6 {
                return Err(format!("{label}: expected steps=work=6, got st={st} wk={wk}"));
            }
        }
        // Empty dst (len=0 -> steps=1, span=1)
        let mut a_empty = Arena::new();
        a_empty.add_region(0, &[1, 0]);
        a_empty.add_region(1, &[10, 20]);
        a_empty.add_region(2, &[30, 40]);
        a_empty.add_filled(3, 0, 0);
        let mut r_empty = [0i64; MAX_REGS];
        let (se, we, _, _, _) = assert_matches_ref(
            "mapselect-empty-dst",
            &[OpV1::MapSelect { dst: 3, cond: 0, t: 1, f: 2 }],
            &mut a_empty,
            &mut r_empty,
        )?;
        if se != 1 || we != 1 {
            return Err(format!("MapSelect empty dst expected 1/1, got {se}/{we}"));
        }

        // Non-interference: mutating bystander region 4 does not change MapSelect output on dst 3
        let mut ni1 = Arena::new();
        ni1.add_region(0, &[1, 0, 1]);
        ni1.add_region(1, &[10, 20, 30]);
        ni1.add_region(2, &[40, 50, 60]);
        ni1.add_filled(3, 3, -1);
        ni1.add_region(4, &[111, 222, 333]);
        let mut ni2 = Arena::new();
        ni2.add_region(0, &[1, 0, 1]);
        ni2.add_region(1, &[10, 20, 30]);
        ni2.add_region(2, &[40, 50, 60]);
        ni2.add_filled(3, 3, 9999); // different old dst (MapSelect overwrites dst without reading it!)
        ni2.add_region(4, &[-999, -888, -777]);
        let mut rn1 = [0i64; MAX_REGS];
        let mut rn2 = [55i64; MAX_REGS];
        assert_matches_ref("mapselect-ni-1", &p_disj, &mut ni1, &mut rn1)?;
        assert_matches_ref("mapselect-ni-2", &p_disj, &mut ni2, &mut rn2)?;
        if ni1.slice(3) != ni2.slice(3) || ni1.slice(3) != [10, 50, 30] {
            return Err("MapSelect non-interference failed".into());
        }

        // Negative rejections: OOB region indices on dst, cond, t, f -> RejectV1::BadOp with zero mutation
        let mut ab = Arena::new();
        ab.add_region(0, &[1, 2]);
        let mut rb = [7i64; MAX_REGS];
        for (lbl, bad_op) in [
            ("mapselect-bad-dst", OpV1::MapSelect { dst: 16, cond: 0, t: 0, f: 0 }),
            ("mapselect-bad-cond", OpV1::MapSelect { dst: 0, cond: 16, t: 0, f: 0 }),
            ("mapselect-bad-t", OpV1::MapSelect { dst: 0, cond: 0, t: 16, f: 0 }),
            ("mapselect-bad-f", OpV1::MapSelect { dst: 0, cond: 0, t: 0, f: 16 }),
        ] {
            assert_rejected(lbl, &[bad_op], &ab.regions, &mut ab.mem, &mut rb, RejectV1::BadOp)?;
        }
    }

    // 7c. Full 14-Region Black-Hole Symplectic Orbit (`blockc/examples/blackhole_q16.block`)
    //     + Post-Step Inside-Horizon `Reduce(Add)` Fit Against `MAX_REGIONS = 16`!
    //
    // Region allocation (14 active regions <= 16; R14 & R15 remain completely unused spare regions):
    //   R0..R3  = committed RO inputs: prev_x, prev_y, prev_vx, prev_vy (NEVER written!)
    //   R4..R7  = private outputs:     out_x,  out_y,  out_vx,  out_vy
    //   R8..R13 = private scratch:     r2/hmask, k, tmp_a, tmp_b/zero, post_r2/mask, tmp_c
    //   R14..R15 = unused spare regions (filled with sentinel values, verified untouched)
    //   Scalar regs: r0 (const broadcast temp), r31 (post-step inside-horizon count via Reduce(Add))
    {
        const HORIZON_R2: i64 = 32_768; // 0.5
        const NEAR_R2: i64 = 98_304;    // 1.5
        const MID_R2: i64 = 294_912;    // 4.5
        const K_NEAR: i64 = 8_192;      // 0.125
        const K_MID: i64 = 4_096;       // 0.0625
        const K_FAR: i64 = 1_024;       // 0.015625
        const DT: i64 = 16_384;         // 0.25

        let orbit_prog = [
            // 1. r2 (R8) = prev_x^2 + prev_y^2
            OpV1::MapBin { dst: 8, a: 0, b: 0, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 9, a: 1, b: 1, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 8, a: 8, b: 9, op: BinOpV1::Add },
            // 2. k_mid_or_far (R10) = if r2 < MID_R2 { K_MID } else { K_FAR }
            OpV1::SetConst { dst: 0, val: MID_R2 },
            OpV1::Fill { dst: 9, val_reg: 0 },
            OpV1::MapBin { dst: 9, a: 8, b: 9, op: BinOpV1::LtS },
            OpV1::SetConst { dst: 0, val: K_MID },
            OpV1::Fill { dst: 10, val_reg: 0 },
            OpV1::SetConst { dst: 0, val: K_FAR },
            OpV1::Fill { dst: 11, val_reg: 0 },
            OpV1::MapSelect { dst: 10, cond: 9, t: 10, f: 11 },
            // 3. k (R9) = if r2 < NEAR_R2 { K_NEAR } else { k_mid_or_far }
            OpV1::SetConst { dst: 0, val: NEAR_R2 },
            OpV1::Fill { dst: 9, val_reg: 0 },
            OpV1::MapBin { dst: 9, a: 8, b: 9, op: BinOpV1::LtS },
            OpV1::SetConst { dst: 0, val: K_NEAR },
            OpV1::Fill { dst: 11, val_reg: 0 },
            OpV1::MapSelect { dst: 9, cond: 9, t: 11, f: 10 },
            // 4. horizon_mask (R8) = (r2 < HORIZON_R2); zero vector in R11
            OpV1::SetConst { dst: 0, val: HORIZON_R2 },
            OpV1::Fill { dst: 10, val_reg: 0 },
            OpV1::MapBin { dst: 8, a: 8, b: 10, op: BinOpV1::LtS },
            OpV1::SetConst { dst: 0, val: 0 },
            OpV1::Fill { dst: 11, val_reg: 0 },
            // 5. step_vx: out_vx (R6) = if horizon_mask { 0 } else { prev_vx + q16(-prev_x, k) }
            OpV1::MapUn { dst: 10, src: 0, op: UnOpV1::Neg },
            OpV1::MapBin { dst: 10, a: 10, b: 9, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 10, a: 2, b: 10, op: BinOpV1::Add },
            OpV1::MapSelect { dst: 6, cond: 8, t: 11, f: 10 },
            // 6. step_vy: out_vy (R7) = if horizon_mask { 0 } else { prev_vy + q16(-prev_y, k) }
            OpV1::MapUn { dst: 10, src: 1, op: UnOpV1::Neg },
            OpV1::MapBin { dst: 10, a: 10, b: 9, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 10, a: 3, b: 10, op: BinOpV1::Add },
            OpV1::MapSelect { dst: 7, cond: 8, t: 11, f: 10 },
            // 7. step_x / step_y: out_x (R4) = prev_x + q16(out_vx, DT), out_y (R5) = prev_y + q16(out_vy, DT)
            OpV1::SetConst { dst: 0, val: DT },
            OpV1::Fill { dst: 10, val_reg: 0 },
            OpV1::MapBin { dst: 12, a: 6, b: 10, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 4, a: 0, b: 12, op: BinOpV1::Add },
            OpV1::MapBin { dst: 12, a: 7, b: 10, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 5, a: 1, b: 12, op: BinOpV1::Add },
            // 8. Post-step inside-horizon count: r31 = Reduce(Add, (out_x^2 + out_y^2) < HORIZON_R2)
            OpV1::MapBin { dst: 12, a: 4, b: 4, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 13, a: 5, b: 5, op: BinOpV1::Q16MulWide },
            OpV1::MapBin { dst: 12, a: 12, b: 13, op: BinOpV1::Add },
            OpV1::SetConst { dst: 0, val: HORIZON_R2 },
            OpV1::Fill { dst: 13, val_reg: 0 },
            OpV1::MapBin { dst: 12, a: 12, b: 13, op: BinOpV1::LtS },
            OpV1::Reduce { dst_reg: 31, src: 12, op: RedOp::Add },
        ];

        if orbit_prog.len() > MAX_PROG_OPS {
            return Err("blackhole orbit program exceeded MAX_PROG_OPS".into());
        }

        // 8 diverse bodies across all 4 regimes (horizon, near, mid, far, negative odd-half rounding,
        // plus body #7 starting just outside horizon at r2=0.5625 and plunging inside on beat 1!)
        let mut cur_x: Vec<i64> = vec![
            16_384,   // 0.25 (inside horizon, r2=0.0625)
            65_536,   // 1.00 (near, r2=1.0)
            -65_536,  // -1.00 (near, negative)
            131_072,  // 2.00 (mid, r2=4.0)
            -131_072, // -2.00 (mid)
            196_608,  // 3.00 (far, r2=9.0)
            -1,       // tiny negative coord exercising floor rounding (-(-1)*k vs -1*k)
            49_152,   // 0.75 (outside horizon r2=0.5625, diving inward with vx=-2.0 -> inside on beat 1!)
        ];
        let mut cur_y: Vec<i64> = vec![
            0,
            0,
            32_768,   // 0.50 (r2=1.25 < NEAR_R2)
            0,
            65_536,   // 1.00 (r2=5.0 >= MID_R2 -> far!)
            65_536,   // 1.00 (r2=10.0 -> far)
            32_768,   // 0.50 (r2=0.25 -> inside horizon)
            0,
        ];
        let mut cur_vx: Vec<i64> = vec![
            16_384,
            0,
            16_384,
            -8_192,
            12_288,
            -4_096,
            9_999,
            -131_072, // -2.0 inward plunge!
        ];
        let mut cur_vy: Vec<i64> = vec![
            -16_384,
            49_152,
            -32_768,
            32_768,
            -24_576,
            16_384,
            -9_999,
            0,
        ];

        let mut saw_falling_in = false;
        for beat in 1..=5 {
            let nrows = cur_x.len();
            let mut arena = Arena::new();
            arena.push_sentinel_gap(2, 0x0B01_0000 + beat);
            arena.add_region(0, &cur_x);
            arena.add_region(1, &cur_y);
            arena.add_region(2, &cur_vx);
            arena.add_region(3, &cur_vy);
            for r in 4..14 {
                arena.add_filled(r, nrows, -7777);
            }
            // Spare regions R14 & R15 stay unused (proving 14 <= MAX_REGIONS = 16 with 2 spare!)
            arena.add_region(14, &[0x1414, 0x1415]);
            arena.add_region(15, &[0x1515, 0x1516]);
            arena.push_sentinel_gap(2, 0x0B02_0000 + beat);

            let cert = certify_prog_v1_checked(&orbit_prog, &arena.regions, arena.mem.len())
                .map_err(|e| format!("blackhole beat {beat} cert failed: {}", fmt_reject(e)))?;
            // All 4 committed inputs R0..R3 MUST be read-only (never written), and R14..R15 untouched!
            if (cert.writes_mask & 0x000F) != 0 {
                return Err(format!("blackhole beat {beat} wrote to RO committed input regions: wm={:#06x}", cert.writes_mask));
            }
            if (cert.reads_mask & 0x000F) != 0x000F {
                return Err(format!("blackhole beat {beat} missing RO input reads: rm={:#06x}", cert.reads_mask));
            }
            if ((cert.reads_mask | cert.writes_mask) & 0xC000) != 0 {
                return Err(format!("blackhole beat {beat} touched spare R14/R15: rm={:#06x} wm={:#06x}", cert.reads_mask, cert.writes_mask));
            }
            let active_regions = (cert.reads_mask | cert.writes_mask).count_ones();
            if active_regions != 14 || active_regions as usize > MAX_REGIONS {
                return Err(format!("blackhole expected exactly 14 active regions <= 16, got {active_regions}"));
            }
            if cert.reg_writes_mask != ((1u32 << 0) | (1u32 << 31)) {
                return Err(format!("blackhole reg_writes_mask mismatch: {:#010x}", cert.reg_writes_mask));
            }

            let mut regs = [0i64; MAX_REGS];
            regs[31] = 9999; // dirty sentinel to verify Reduce(Add) overwrites r31 cleanly
            let (steps, work, fuel, _, _) =
                assert_matches_ref(&format!("blackhole-orbit-beat-{beat}"), &orbit_prog, &mut arena, &mut regs)?;
            if fuel || steps != work {
                return Err(format!("blackhole beat {beat} unexpected fuel={fuel} steps={steps} work={work}"));
            }

            // Compare against independent Rust Q16.16 physics reference
            let (ex, ey, evx, evy, ecount) = ref_blackhole_orbit_beat(&cur_x, &cur_y, &cur_vx, &cur_vy);
            if arena.slice(4) != ex.as_slice()
                || arena.slice(5) != ey.as_slice()
                || arena.slice(6) != evx.as_slice()
                || arena.slice(7) != evy.as_slice()
                || regs[31] != ecount
            {
                return Err(format!(
                    "blackhole beat {beat} physics oracle mismatch: got count={} exp count={ecount}",
                    regs[31]
                ));
            }
            // Committed inputs R0..R3 and spare R14..R15 MUST be 100% preserved
            if arena.slice(0) != cur_x.as_slice()
                || arena.slice(1) != cur_y.as_slice()
                || arena.slice(2) != cur_vx.as_slice()
                || arena.slice(3) != cur_vy.as_slice()
                || arena.slice(14) != [0x1414, 0x1415]
                || arena.slice(15) != [0x1515, 0x1516]
            {
                return Err(format!("blackhole beat {beat} mutated RO inputs or spare R14/R15"));
            }
            if beat == 1 {
                // Verify row 7 explicitly crossed the horizon cutoff (36864 -> 3364 < 32768)
                // and total post-step inside count rose from 2 -> 3!
                let pre_r2_7 = total_q16_mul_wide(cur_x[7], cur_x[7])
                    .wrapping_add(total_q16_mul_wide(cur_y[7], cur_y[7]));
                let post_r2_7 = total_q16_mul_wide(arena.slice(4)[7], arena.slice(4)[7])
                    .wrapping_add(total_q16_mul_wide(arena.slice(5)[7], arena.slice(5)[7]));
                if pre_r2_7 != 36_864
                    || post_r2_7 != 3_364
                    || arena.slice(6)[7] != -137_216
                    || arena.slice(4)[7] != 14_848
                    || ecount != 3
                {
                    return Err(format!(
                        "blackhole beat 1 crossing check failed: pre_r2={pre_r2_7} post_r2={post_r2_7} vx7={} x7={} count={ecount}",
                        arena.slice(6)[7],
                        arena.slice(4)[7],
                    ));
                }
                saw_falling_in = true;
            }
            // Atomic commit switch to next beat snapshot
            cur_x = ex;
            cur_y = ey;
            cur_vx = evx;
            cur_vy = evy;
        }
        if !saw_falling_in {
            return Err("blackhole test did not observe post-step horizon crossing".into());
        }

        // Targeted exact-threshold, negation-before-multiply & 128-bit wide-product rows on `orbit_prog`:
        //   Row 0: (32768, 32768), v=(0, 0)       -> r2 == HORIZON_R2 (32768) -> NOT inside, vx'=vy'=-4096
        //   Row 1: (80265, 0), v=(0, 0)           -> floor(80265^2/65536) == NEAR_R2 (98304) -> chooses K_MID (4096)
        //   Row 2: (98304, 98304), v=(0, 0)       -> r2 == MID_R2 (294912) -> chooses K_FAR (1024)
        //   Row 3: (1, 65536), v=(0, 0)           -> outside horizon, vx' = q16(-1, 8192) = -1 (NOT 0!)
        //   Row 4: (2^32, 0), v=(0, 0)            -> wide 128-bit square 2^48 -> far force, x'=2^32-2^24 (legacy wraps to 0!)
        //   Row 5: (65536, 0), v=(-122880,131072) -> lands exactly on (32768, 32768), post_r2 == HORIZON_R2 -> count += 0!
        {
            let bx: [i64; 6] = [32_768, 80_265, 98_304, 1, 1i64 << 32, 65_536];
            let by: [i64; 6] = [32_768, 0, 98_304, 65_536, 0, 0];
            let bvx: [i64; 6] = [0, 0, 0, 0, 0, -122_880];
            let bvy: [i64; 6] = [0, 0, 0, 0, 0, 131_072];
            let mut ab = Arena::new();
            ab.add_region(0, &bx);
            ab.add_region(1, &by);
            ab.add_region(2, &bvx);
            ab.add_region(3, &bvy);
            for r in 4..14 {
                ab.add_filled(r, 6, -5555);
            }
            let mut rb = [0i64; MAX_REGS];
            rb[31] = 777;
            assert_matches_ref("blackhole-orbit-thresholds-and-wide", &orbit_prog, &mut ab, &mut rb)?;
            let (ex, ey, evx, evy, ecount) = ref_blackhole_orbit_beat(&bx, &by, &bvx, &bvy);
            if ab.slice(4) != ex.as_slice()
                || ab.slice(5) != ey.as_slice()
                || ab.slice(6) != evx.as_slice()
                || ab.slice(7) != evy.as_slice()
                || rb[31] != ecount
            {
                return Err("blackhole threshold/wide-product physics oracle mismatch".into());
            }
            // Explicit expected distinctions for every single boundary row!
            if ab.slice(6)[0] != -4_096 || ab.slice(7)[0] != -4_096 {
                return Err(format!("horizon equality row 0 failed: vx={} vy={}", ab.slice(6)[0], ab.slice(7)[0]));
            }
            if ab.slice(6)[1] != total_q16_mul_wide(-80_265, 4_096) {
                return Err(format!("NEAR_R2 equality row 1 did not pick K_MID: vx={}", ab.slice(6)[1]));
            }
            if ab.slice(6)[2] != total_q16_mul_wide(-98_304, 1_024) {
                return Err(format!("MID_R2 equality row 2 did not pick K_FAR: vx={}", ab.slice(6)[2]));
            }
            if ab.slice(6)[3] != -1 {
                return Err(format!("negation-before-mul row 3 expected vx=-1, got {}", ab.slice(6)[3]));
            }
            if ab.slice(4)[4] != ((1i64 << 32) - (1i64 << 24)) {
                return Err(format!("wide-product 2^32 row 4 expected x=2^32-2^24, got {}", ab.slice(4)[4]));
            }
            if ab.slice(4)[5] != 32_768
                || ab.slice(5)[5] != 32_768
                || ab.slice(12) != [1, 0, 0, 0, 0, 0]
                || rb[31] != 1
            {
                return Err(format!(
                    "post-step horizon-equality row 5 failed: pos=({},{}) post_mask={:?} count={}",
                    ab.slice(4)[5],
                    ab.slice(5)[5],
                    ab.slice(12),
                    rb[31],
                ));
            }
            // Also verify row 5 solo gives r31 == 0 (exact boundary post_r2 == HORIZON_R2 is outside strict `<`)
            let mut a5 = Arena::new();
            a5.add_region(0, &[65_536]);
            a5.add_region(1, &[0]);
            a5.add_region(2, &[-122_880]);
            a5.add_region(3, &[131_072]);
            for r in 4..14 {
                a5.add_filled(r, 1, -5555);
            }
            let mut r5 = [0i64; MAX_REGS];
            r5[31] = 777;
            assert_matches_ref("blackhole-orbit-row5-horizon-eq-solo", &orbit_prog, &mut a5, &mut r5)?;
            if a5.slice(4) != [32_768] || a5.slice(5) != [32_768] || r5[31] != 0 {
                return Err(format!(
                    "solo horizon-equality row 5 failed: pos=({:?},{:?}) count={}",
                    a5.slice(4),
                    a5.slice(5),
                    r5[31],
                ));
            }
        }

        // Zero-body control: nrows = 0 -> r31 MUST be 0 (not dirty 9999), 14 empty regions certified!
        let mut a0 = Arena::new();
        for r in 0..14 {
            a0.add_filled(r, 0, 0);
        }
        let mut r0 = [0i64; MAX_REGS];
        r0[31] = 9999;
        assert_matches_ref("blackhole-orbit-nrows-0", &orbit_prog, &mut a0, &mut r0)?;
        if r0[31] != 0 {
            return Err(format!("blackhole nrows=0 expected r31=0, got {}", r0[31]));
        }
    }

    println!("  [PASS] v1-7. Step 6 (`Q16MulWide`, `MapSelect` x8 aliasing, 14-region Black-Hole Orbit x5 beats <= 16 regions) verified.");
    Ok(())
}

pub fn run_all_v1_tests() -> Result<(), String> {
    println!("=== [blockc test-v1] Verified IR v1 Runtime & Whole-Program Differential Oracle ===");
    test_step2_sortby()?;
    test_step3_monoids()?;
    test_step4_all_opcodes_and_inplace()?;
    test_step4_control_flow_fuel_composition_and_noninterference()?;
    test_step4_rejections_and_peephole()?;
    test_step5_contracts_registers_steps_and_sourcebeat()?;
    test_step6_q16_mul_wide_map_select_and_blackhole_orbit()?;
    println!("=== [blockc test-v1] ALL 7 IR V1 TEST SUITES PASSED ===");
    Ok(())
}
