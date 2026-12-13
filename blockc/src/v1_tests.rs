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

use crate::{AttemptCtxV1, ExecV1Block, RoCtxPage, RoPageBuf};
use beat_pub::{
    AttemptCap, AttemptDescriptor, AttemptPageGrant, AttemptReceipt, BeatPublisher,
    BeginOutcome, PubErr, PublishOutcome, PublisherAuthority, SnapView, KERNEL_RESERVED_TOP_PFN,
    MAX_ATTEMPT_RO_PAGES, MAX_ATTEMPT_RW_PAGES, MAX_PUB_COLS, MAX_PUB_ROWS, MAX_SNAPSHOT_SLOTS,
};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};
use block_emit_v1::{emit_v1_ring3, EmitV1Err, MAX_V1_EMIT_OPS};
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
    crate::rung3::identity(label, prog, 0, None);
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

// ============================================================================
// Suite 8: Step 7 (`BeatPublisher`, `AttemptCap`, Narrow Ring-3 IR v1 Silicon)
// ============================================================================

fn digest_words_to_bytes(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &w) in words.iter().enumerate() {
        let be = w.to_be_bytes();
        out[i * 4..i * 4 + 4].copy_from_slice(&be);
    }
    out
}

/// Helper: execute an emitted Ring-3 IR v1 program on LIVE Windows x64 silicon with REAL
/// Windows hardware MMU read-only pages (`RoPageBuf` / `VirtualProtect(PAGE_READONLY)`) for
/// every region bit set in `ro_input_mask`, AND differentially verify every region AND
/// `scalar_out` bit-for-bit against `block_ir_v1::exec_prog_v1`.
fn run_v1_silicon_and_verify_parity(
    label: &str,
    prog: &[OpV1],
    ro_input_mask: u16,
    has_scalar_export: bool,
    export_scalar_reg: u8,
    region_init: &[[i64; MAX_PUB_ROWS]; MAX_REGIONS],
    nrows: usize,
    init_scalar_sentinel: i64,
) -> Result<([[i64; MAX_PUB_ROWS]; MAX_REGIONS], i64, usize, usize, [u8; 32]), String> {
    if nrows > MAX_PUB_ROWS {
        return Err(format!("[{label}] nrows {nrows} > MAX_PUB_ROWS"));
    }
    crate::rung3::identity(label, prog, ro_input_mask, has_scalar_export.then_some(export_scalar_reg));
    let eb = emit_v1_ring3(prog, ro_input_mask, has_scalar_export, export_scalar_reg)
        .map_err(|e| format!("[{label}] emit_v1_ring3 failed: {}", fmt_emit_v1_err(e)))?;
    if (eb.writes_mask() & ro_input_mask) != 0 {
        return Err(format!("[{label}] emitted block writes RO region"));
    }
    let prog_digest = digest_words_to_bytes(&eb.sha256().words);
    let exec = ExecV1Block::from_emitted(&eb)?;

    // Run on LIVE x86-64 silicon using page-aligned AttemptCtxV1 + REAL hardware PAGE_READONLY
    // pages (`RoPageBuf`) for every RO input region + private RW buffers for writable regions.
    let mut host_regions = *region_init;
    let mut ro_pages: Vec<(usize, RoPageBuf)> = Vec::new();
    let mut scalar_out = init_scalar_sentinel;
    let mut region_ptrs = [0u64; MAX_REGIONS];
    for r in 0..MAX_REGIONS {
        if (ro_input_mask & (1u16 << r)) != 0 {
            let ro_buf = RoPageBuf::from_i64_slice(&region_init[r])?;
            region_ptrs[r] = ro_buf.as_ptr() as u64;
            ro_pages.push((r, ro_buf));
        } else {
            region_ptrs[r] = host_regions[r].as_mut_ptr() as u64;
        }
    }
    let ctx = AttemptCtxV1 {
        region_ptrs,
        scalar_out_ptr: (&mut scalar_out as *mut i64) as u64,
    };
    let ro_ctx = RoCtxPage::from_ctx(&ctx)?;
    unsafe {
        exec.call_raw(ro_ctx.as_ref(), nrows);
    }

    // Verify hardware-protected RO input pages remain bit-identical after silicon execution!
    for (r, ro_buf) in &ro_pages {
        if ro_buf.as_slice() != &region_init[*r][..] {
            return Err(format!("[{label}] live x86-64 mutated RO input region {r}!"));
        }
    }
    // Verify tail elements `nrows..MAX_PUB_ROWS` were untouched in every region!
    for r in 0..MAX_REGIONS {
        if host_regions[r][nrows..] != region_init[r][nrows..] {
            return Err(format!("[{label}] live x86-64 wrote past nrows={nrows} in region {r}!"));
        }
    }

    // Differentially verify bit-for-bit against verified `block_ir_v1::exec_prog_v1`!
    let mut a = Arena::new();
    for r in 0..MAX_REGIONS {
        a.add_region(r, &region_init[r][..nrows]);
    }
    let mut regs = [0x1122_3344_5566_7788i64; MAX_REGS];
    let res = exec_prog_v1(prog, &a.regions, &mut a.mem, &mut regs);
    if !res.ok || res.fuel_exhausted {
        return Err(format!(
            "[{label}] exec_prog_v1 failed on accepted v1 Ring-3 prog (ok={} fuel={})",
            res.ok, res.fuel_exhausted
        ));
    }
    for r in 0..MAX_REGIONS {
        if &host_regions[r][..nrows] != a.slice(r) {
            return Err(format!(
                "[{label}] SILICON vs IR v1 mismatch in region {r}: x64={:?} ir={:?}",
                &host_regions[r][..nrows],
                a.slice(r)
            ));
        }
    }
    if has_scalar_export {
        let ir_scalar = regs[export_scalar_reg as usize];
        if scalar_out != ir_scalar {
            return Err(format!(
                "[{label}] SILICON vs IR v1 scalar_out mismatch: x64={scalar_out} ir={ir_scalar}"
            ));
        }
    } else if scalar_out != init_scalar_sentinel {
        return Err(format!(
            "[{label}] SILICON mutated scalar_out when has_scalar_export==false: got {scalar_out}"
        ));
    }

    Ok((host_regions, scalar_out, exec.ring3_bytes, exec.insn_count, prog_digest))
}

fn fmt_emit_v1_err(e: EmitV1Err) -> &'static str {
    match e {
        EmitV1Err::EmptyProgram => "EmptyProgram",
        EmitV1Err::TooManyOps => "TooManyOps",
        EmitV1Err::ProgramTooLarge => "ProgramTooLarge",
        EmitV1Err::UnsupportedOp => "UnsupportedOp",
        EmitV1Err::InvalidIndex => "InvalidIndex",
        EmitV1Err::WritesReadOnlyRegion => "WritesReadOnlyRegion",
        EmitV1Err::UninitializedScalarReg => "UninitializedScalarReg",
        EmitV1Err::InvalidScalarExport => "InvalidScalarExport",
        EmitV1Err::BufferOverflow => "BufferOverflow",
        EmitV1Err::ValidatorRejected => "ValidatorRejected",
    }
}

use crate::run_v1::make_disjoint_grant;

struct HostSyncedPub {
    pub_state: BeatPublisher,
    /// Immutable snapshot storage per slot: installed on commit under the single lock,
    /// read lock-free across concurrent reader threads via cloned `Arc<SnapView>`, and
    /// dropped ONLY on verified `recycle_retired_slot(s)`.
    immutable_slots: [Option<Arc<SnapView>>; MAX_SNAPSHOT_SLOTS],
}

impl HostSyncedPub {
    fn new(mut p: BeatPublisher) -> Result<Self, String> {
        p.acquire_lock().map_err(|_| "HostSyncedPub init lock failed".to_string())?;
        let v0 = p.read_active().map_err(|_| "HostSyncedPub init read_active failed".to_string())?;
        p.release_lock().map_err(|_| "HostSyncedPub init release failed".to_string())?;
        let mut slots: [Option<Arc<SnapView>>; MAX_SNAPSHOT_SLOTS] = [None, None, None, None];
        slots[v0.slot] = Some(Arc::new(v0));
        Ok(Self { pub_state: p, immutable_slots: slots })
    }
}

fn with_locked_host_pub<R>(
    mu: &Mutex<HostSyncedPub>,
    label: &str,
    f: impl FnOnce(&mut HostSyncedPub) -> Result<R, String>,
) -> Result<R, String> {
    let mut g = mu.lock().map_err(|_| format!("{label}: mutex poisoned"))?;
    g.pub_state.acquire_lock().map_err(|_| format!("{label}: acquire_lock failed"))?;
    let res = f(&mut g);
    let rel = g.pub_state.release_lock().map_err(|_| format!("{label}: release_lock failed"));
    res.and_then(|v| rel.map(|_| v))
}

fn assert_cap_unmapped(cap: &AttemptCap, pfn_base: u64, label: &str) -> Result<(), String> {
    for pfn in [pfn_base, pfn_base + 1, pfn_base + 2, pfn_base + 3, pfn_base + 10, pfn_base + 30, 0x10] {
        let r = cap.ring3_rights_for_pfn(pfn);
        if r.present || r.user || r.writable || r.executable {
            return Err(format!("{label}: pfn {pfn:#x} was NOT unmapped!"));
        }
    }
    Ok(())
}

fn assert_receipt_unmapped(rcpt: &AttemptReceipt, pfn_base: u64, label: &str) -> Result<(), String> {
    for pfn in [pfn_base, pfn_base + 1, pfn_base + 2, pfn_base + 3, pfn_base + 10, pfn_base + 30, 0x10] {
        let r = rcpt.ring3_rights_for_pfn(pfn);
        if r.present || r.user || r.writable || r.executable {
            return Err(format!("{label}: receipt pfn {pfn:#x} was NOT unmapped!"));
        }
    }
    Ok(())
}

#[derive(Default)]
struct ConcurrentTestState {
    aborted: bool,
    abort_reason: Option<String>,
    readers_ready: usize,
    commit_done: bool,
    reader_a_unpinned: bool,
    writer_checked_b: bool,
}

/// Fault-safe, bounded-timeout multi-thread test coordinator (`Mutex` + `Condvar`).
/// Unlike `std::sync::Barrier`, any early `Err` or panic in any thread immediately marks
/// `aborted = true` via `AbortGuard::drop` and broadcasts `notify_all()`, guaranteeing peers
/// wake cleanly instead of hanging.
struct FaultSafeSync {
    state: Mutex<ConcurrentTestState>,
    cvar: Condvar,
    timeout: Duration,
}

struct AbortGuard<'a> {
    sync: &'a FaultSafeSync,
    label: &'static str,
    disarmed: bool,
}

impl<'a> AbortGuard<'a> {
    fn new(sync: &'a FaultSafeSync, label: &'static str) -> Self {
        Self { sync, label, disarmed: false }
    }
    fn disarm(&mut self) {
        self.disarmed = true;
    }
}

impl<'a> Drop for AbortGuard<'a> {
    fn drop(&mut self) {
        if !self.disarmed {
            self.sync.abort(format!("{} exited early or panicked", self.label));
        }
    }
}

impl FaultSafeSync {
    fn new(timeout: Duration) -> Self {
        Self {
            state: Mutex::new(ConcurrentTestState::default()),
            cvar: Condvar::new(),
            timeout,
        }
    }

    fn abort(&self, reason: String) {
        if let Ok(mut g) = self.state.lock() {
            if !g.aborted {
                g.aborted = true;
                g.abort_reason = Some(reason);
            }
            self.cvar.notify_all();
        }
    }

    fn update(&self, f: impl FnOnce(&mut ConcurrentTestState)) -> Result<(), String> {
        let mut g = self.state.lock().map_err(|_| "FaultSafeSync mutex poisoned".to_string())?;
        if g.aborted {
            return Err(format!(
                "FaultSafeSync aborted: {}",
                g.abort_reason.as_deref().unwrap_or("peer error")
            ));
        }
        f(&mut g);
        self.cvar.notify_all();
        Ok(())
    }

    fn wait_until(
        &self,
        label: &str,
        mut pred: impl FnMut(&ConcurrentTestState) -> bool,
    ) -> Result<(), String> {
        let deadline = Instant::now() + self.timeout;
        let mut g = self.state.lock().map_err(|_| format!("{label}: sync mutex poisoned"))?;
        loop {
            if g.aborted {
                return Err(format!(
                    "{label}: peer aborted ({})",
                    g.abort_reason.as_deref().unwrap_or("unknown")
                ));
            }
            if pred(&g) {
                return Ok(());
            }
            let now = Instant::now();
            if now >= deadline {
                g.aborted = true;
                g.abort_reason = Some(format!("{label}: timed out after {:?}", self.timeout));
                self.cvar.notify_all();
                return Err(format!("{label}: timed out after {:?}", self.timeout));
            }
            let (next_g, _) = self
                .cvar
                .wait_timeout(g, deadline - now)
                .map_err(|_| format!("{label}: condvar poisoned"))?;
            g = next_g;
        }
    }
}

fn make_desc(
    beat_id: u64,
    program_ver: u64,
    program_digest: [u8; 32],
    base_version: u64,
    base_cursor: u64,
    target_cursor: u64,
    expected_nrows: usize,
    grant: AttemptPageGrant,
) -> AttemptDescriptor {
    AttemptDescriptor {
        beat_id,
        program_ver,
        program_digest,
        base_version,
        base_cursor,
        target_cursor,
        expected_nrows,
        grant,
    }
}

fn test_step7_beat_publisher_attempt_cap_and_ring3_silicon() -> Result<(), String> {
    // ------------------------------------------------------------------------
    // 8a. Canonical `SourceBeat` integer example (`docs/SOURCE-BEAT-SPEC.md` §2)
    //     compiled via `emit_v1_ring3`, executed on LIVE Windows x64 silicon with
    //     hardware `PAGE_READONLY` input pages, and published atomically through
    //     `PublisherAuthority` -> `Arc<Mutex<HostSyncedPub>>` with REAL concurrent
    //     multi-threaded readers (`std::thread::scope`) + `AttemptDescriptor` /
    //     linear `AttemptCap` -> `AttemptReceipt` execution-to-publication binding.
    //     Regions: r0 = RO prev(x), r1 = next_x, r2 = old_x, r3 = new_x, r4 = scratch lt_flag
    //     Regs:    reg0 = 7, reg1 = count = Reduce(Add, r4) -> scalar_out port
    // ------------------------------------------------------------------------
    let sb_prog = [
        OpV1::SetConst { dst: 0, val: 7 },
        OpV1::Fill { dst: 1, val_reg: 0 },                        // write x = 7
        OpV1::MapUn { dst: 2, src: 0, op: UnOpV1::Copy },         // old_x = prev(x)
        OpV1::MapUn { dst: 3, src: 1, op: UnOpV1::Copy },         // new_x = curr(x)
        OpV1::MapBin { dst: 4, a: 2, b: 3, op: BinOpV1::LtS },    // old_x < new_x
        OpV1::Reduce { dst_reg: 1, src: 4, op: RedOp::Add },      // count = count_rows(...)
    ];
    let sb_ro_mask: u16 = 1u16 << 0;
    let sb_eb = emit_v1_ring3(&sb_prog, sb_ro_mask, true, 1)
        .map_err(|e| format!("SourceBeat emit_v1_ring3 failed: {}", fmt_emit_v1_err(e)))?;
    let sb_digest = digest_words_to_bytes(&sb_eb.sha256().words);

    // Pre-fill padding cells outside (nrows=1, ncols=3) with dirty sentinel to verify zero-masking!
    let mut init_cols = [[0x0BAD_F00Di64; MAX_PUB_ROWS]; MAX_PUB_COLS];
    init_cols[0][0] = 3; // initial committed x = 3
    init_cols[1][0] = 0; // old_x = 0
    init_cols[2][0] = 0; // new_x = 0
    let mut authority = PublisherAuthority::new()
        .map_err(|_| "PublisherAuthority::new failed".to_string())?;
    if authority.auth_gen() < 1 {
        return Err("PublisherAuthority::auth_gen must be >= 1".into());
    }
    let pub1 = authority
        .create_publisher(100, init_cols, 1, 3, 0)
        .map_err(|_| "PublisherAuthority::create_publisher(1) failed".to_string())?;
    if pub1.pub_id() != 1 || pub1.auth_gen() != authority.auth_gen() {
        return Err(format!(
            "Expected first (auth_gen={}, pub_id=1), got ({}, {})",
            authority.auth_gen(),
            pub1.auth_gen(),
            pub1.pub_id()
        ));
    }
    let host_pub = Arc::new(Mutex::new(HostSyncedPub::new(pub1)?));

    // Verify padding cells outside (nrows=1, ncols=3) were zeroed at initialization AND
    // pin TWO concurrent linear non-copyable readers (`pin_v0_a`, `pin_v0_b`) on v0!
    let (pin_v0_a, arc_v0_a, pin_v0_b, arc_v0_b) = with_locked_host_pub(&host_pub, "init-pins", |h| {
        let v0 = h.pub_state.read_active().map_err(|_| "read_active v0 failed".to_string())?;
        for c in 0..MAX_PUB_COLS {
            for r in 0..MAX_PUB_ROWS {
                if (c >= 3 || r >= 1) && v0.cols[c][r] != 0 {
                    return Err(format!("create_publisher leaked padding cell ({c},{r})={}", v0.cols[c][r]));
                }
            }
        }
        let pa = h.pub_state.pin_active_reader().map_err(|_| "pin_v0_a failed".to_string())?;
        let pb = h.pub_state.pin_active_reader().map_err(|_| "pin_v0_b failed".to_string())?;
        if pa.lease_id() == pb.lease_id() || pa.slot() != pb.slot() {
            return Err("Two concurrent pins on v0 must share slot and have distinct lease_ids".into());
        }
        let sa = h.immutable_slots[pa.slot()].clone().ok_or("missing immutable slot v0")?;
        let sb = h.immutable_slots[pb.slot()].clone().ok_or("missing immutable slot v0")?;
        Ok((pa, sa, pb, sb))
    })?;

    // Beat 1 (clean) executed CONCURRENTLY with TWO real OS reader threads pinned to v0,
    // coordinated with fault-safe bounded-timeout `FaultSafeSync` (zero Barrier hang risk)!
    let (sb_ring3_bytes, sb_insns) = std::thread::scope(|scope| -> Result<(usize, usize), String> {
        let sync = Arc::new(FaultSafeSync::new(Duration::from_secs(5)));

        let hp_a = Arc::clone(&host_pub);
        let sync_a = Arc::clone(&sync);
        let h_a = scope.spawn(move || -> Result<(), String> {
            let mut guard = AbortGuard::new(&sync_a, "reader-a");
            // Concurrently read immutable v0 BEFORE Beat 1 starts and AFTER Beat 1 commits!
            if arc_v0_a.version != 0 || arc_v0_a.cursor != 100 || arc_v0_a.cols[0][0] != 3 {
                return Err("Reader thread A saw wrong v0 pre-commit!".into());
            }
            sync_a.update(|s| s.readers_ready += 1)?;
            sync_a.wait_until("reader-a-wait-commit", |s| s.commit_done)?;
            if arc_v0_a.version != 0 || arc_v0_a.cursor != 100 || arc_v0_a.cols[0][0] != 3 || arc_v0_a.scalar_export != 0 {
                return Err("Reader thread A saw torn/mutated v0 post-commit!".into());
            }
            with_locked_host_pub(&hp_a, "reader-a-unpin", |h| {
                let pv = h.pub_state.read_pinned(&pin_v0_a).ok_or("pin_v0_a invalid post-commit")?;
                if pv != *arc_v0_a {
                    return Err("Reader thread A read_pinned diverged from immutable Arc<SnapView>!".into());
                }
                h.pub_state.unpin_reader(pin_v0_a).map_err(|_| "unpin_reader pin_v0_a failed".to_string())
            })?;
            drop(arc_v0_a);
            sync_a.update(|s| s.reader_a_unpinned = true)?;
            guard.disarm();
            Ok(())
        });

        let hp_b = Arc::clone(&host_pub);
        let sync_b = Arc::clone(&sync);
        let h_b = scope.spawn(move || -> Result<(), String> {
            let mut guard = AbortGuard::new(&sync_b, "reader-b");
            if arc_v0_b.version != 0 || arc_v0_b.cursor != 100 || arc_v0_b.cols[0][0] != 3 {
                return Err("Reader thread B saw wrong v0 pre-commit!".into());
            }
            sync_b.update(|s| s.readers_ready += 1)?;
            sync_b.wait_until("reader-b-wait-commit", |s| s.commit_done)?;
            // Wait until writer verifies slot 0 STILL refuses recycling after A unpinned!
            sync_b.wait_until("reader-b-wait-writer-check", |s| s.writer_checked_b)?;
            if arc_v0_b.version != 0 || arc_v0_b.cursor != 100 || arc_v0_b.cols[0][0] != 3 || arc_v0_b.scalar_export != 0 {
                return Err("Reader thread B saw torn/mutated v0 after A unpinned!".into());
            }
            with_locked_host_pub(&hp_b, "reader-b-unpin", |h| {
                let pv = h.pub_state.read_pinned(&pin_v0_b).ok_or("pin_v0_b lost when pin_v0_a unpinned!")?;
                if pv != *arc_v0_b {
                    return Err("Reader thread B read_pinned diverged from immutable Arc<SnapView>!".into());
                }
                h.pub_state.unpin_reader(pin_v0_b).map_err(|_| "unpin_reader pin_v0_b failed".to_string())
            })?;
            drop(arc_v0_b);
            guard.disarm();
            Ok(())
        });

        let mut writer_guard = AbortGuard::new(&sync, "writer");
        // Ensure BOTH concurrent reader threads have observed pre-commit v0 before Beat 1 starts!
        sync.wait_until("writer-wait-readers-ready", |s| s.readers_ready == 2)?;

        // Writer thread: run Beat 1 on live Windows x64 silicon (`x = 3 -> 7`) & commit atomically!
        let pfn1 = KERNEL_RESERVED_TOP_PFN + 0x100;
        let desc1 = make_desc(1, 1, sb_digest, 0, 100, 101, 1, make_disjoint_grant(1, 4, 3, pfn1));
        let (mut cap, active_v0) = with_locked_host_pub(&host_pub, "b1-begin", |h| {
            let cap = match h.pub_state.begin_attempt(&desc1) {
                Ok(BeginOutcome::Started { cap, base_version, base_cursor }) => {
                    if base_version != 0 || base_cursor != 100 {
                        return Err(format!("Beat 1 unexpected base ({base_version}, {base_cursor})"));
                    }
                    cap
                }
                _ => return Err("Beat 1 begin_attempt did not start".into()),
            };
            let active_v0 = h.pub_state.read_active().map_err(|_| "b1 read_active failed".to_string())?;
            Ok((cap, active_v0))
        })?;

        // Pending phase MUST be completely unmapped; planned rights MUST satisfy W^X/RO/RW;
        // calling complete_and_revoke while Pending MUST return Err((cap, CapNotActive)) without losing cap!
        assert_cap_unmapped(&cap, pfn1, "b1-pending")?;
        let pr_code = cap.planned_ring3_rights_for_pfn(pfn1 + 1);
        let pr_ro = cap.planned_ring3_rights_for_pfn(pfn1 + 10);
        let pr_rw = cap.planned_ring3_rights_for_pfn(pfn1 + 30);
        let pr_kern = cap.planned_ring3_rights_for_pfn(0x10);
        if !(pr_code.present && pr_code.user && !pr_code.writable && pr_code.executable)
            || !(pr_ro.present && pr_ro.user && !pr_ro.writable && !pr_ro.executable)
            || !(pr_rw.present && pr_rw.user && pr_rw.writable && !pr_rw.executable)
            || pr_kern.present
        {
            return Err("Beat 1 AttemptCap planned_ring3_rights_for_pfn mismatch".into());
        }
        cap = match cap.complete_and_revoke(false, false, init_cols, 1, 3, 0) {
            Err((ret_cap, PubErr::CapNotActive)) => ret_cap,
            _ => return Err("Pending AttemptCap did not reject complete_and_revoke with (cap, CapNotActive)!".into()),
        };

        // Active phase: hardware rights are mapped strictly per grant; second start_dispatch rejected!
        cap.start_dispatch().map_err(|_| "Beat 1 start_dispatch failed".to_string())?;
        if !matches!(cap.start_dispatch(), Err(PubErr::CapNotPending)) {
            return Err("Active AttemptCap allowed second start_dispatch!".into());
        }
        let r_code = cap.ring3_rights_for_pfn(pfn1 + 1);
        let r_ro = cap.ring3_rights_for_pfn(pfn1 + 10);
        let r_rw = cap.ring3_rights_for_pfn(pfn1 + 30);
        let r_kern = cap.ring3_rights_for_pfn(0x10);
        if !(r_code.present && r_code.user && !r_code.writable && r_code.executable)
            || !(r_ro.present && r_ro.user && !r_ro.writable && !r_ro.executable)
            || !(r_rw.present && r_rw.user && r_rw.writable && !r_rw.executable)
            || r_kern.present
        {
            return Err("Beat 1 Active AttemptCap ring3_rights_for_pfn mismatch".into());
        }

        let mut regs_in = [[-777i64; MAX_PUB_ROWS]; MAX_REGIONS];
        regs_in[0][0] = active_v0.cols[0][0]; // RO prev(x) = 3
        let (out_regs, scalar_out, rb, insns, d1) = run_v1_silicon_and_verify_parity(
            "sourcebeat-beat1-silicon",
            &sb_prog,
            sb_ro_mask,
            true,
            1,
            &regs_in,
            1,
            9999,
        )?;
        if d1 != sb_digest {
            return Err("Beat 1 compiled digest mismatch!".into());
        }

        // Fill padding cells with garbage 0x0DEA_DBEE to verify AttemptReceipt zero-masks padding!
        let mut cand_cols = [[0x0DEA_DBEEi64; MAX_PUB_ROWS]; MAX_PUB_COLS];
        cand_cols[0] = out_regs[1]; // next x (row 0 = 7, rows 1.. = dirty -777)
        cand_cols[1] = out_regs[2]; // old_x
        cand_cols[2] = out_regs[3]; // new_x
        // Mismatched clean output shape MUST return Err((cap, InvalidShape)) without losing cap!
        cap = match cap.complete_and_revoke(false, false, cand_cols, 1, 2, scalar_out) {
            Err((ret_cap, PubErr::InvalidShape)) => ret_cap,
            _ => return Err("Clean complete_and_revoke with wrong ncols did not return (cap, InvalidShape)!".into()),
        };
        // Consume cap permanently into linear, unmapped AttemptReceipt!
        let mut rcpt1 = cap
            .complete_and_revoke(false, false, cand_cols, 1, 3, scalar_out)
            .map_err(|_| "Beat 1 complete_and_revoke failed".to_string())?;
        assert_receipt_unmapped(&rcpt1, pfn1, "b1-receipt")?;

        let v0_slot = active_v0.slot;
        with_locked_host_pub(&host_pub, "b1-pub", |h| {
            match h.pub_state.publish_or_withhold_attempt(&mut rcpt1) {
                Ok(PublishOutcome::Published { slot, version: 1, cursor: 101 }) => {
                    let v1_view = h.pub_state.read_active().map_err(|_| "b1 read_active v1 failed".to_string())?;
                    if v1_view.cols[0][0] != 7
                        || v1_view.cols[1][0] != 3
                        || v1_view.cols[2][0] != 7
                        || v1_view.scalar_export != 1
                        || v1_view.cursor != 101
                    {
                        return Err("Beat 1 active snapshot mismatch".into());
                    }
                    for c in 0..MAX_PUB_COLS {
                        for r in 0..MAX_PUB_ROWS {
                            if (c >= 3 || r >= 1) && v1_view.cols[c][r] != 0 {
                                return Err(format!("Beat 1 leaked padding cell ({c},{r})={}", v1_view.cols[c][r]));
                            }
                        }
                    }
                    h.immutable_slots[slot] = Some(Arc::new(v1_view));
                }
                _ => return Err("Beat 1 publish did not commit (version=1, cursor=101)".into()),
            }
            if !rcpt1.is_retired() {
                return Err("Beat 1 AttemptReceipt not retired after publish!".into());
            }
            if !matches!(h.pub_state.recycle_retired_slot(v0_slot), Err(PubErr::SlotInUseOrPinned)) {
                return Err("recycle_retired_slot succeeded while 2 concurrent reader threads held slot 0!".into());
            }
            Ok(())
        })?;

        // Release both reader threads to verify v0 post-commit; wait for A to unpin, then verify slot 0 STILL blocked!
        sync.update(|s| s.commit_done = true)?;
        sync.wait_until("writer-wait-a-unpinned", |s| s.reader_a_unpinned)?;
        with_locked_host_pub(&host_pub, "b1-recycle-still-blocked", |h| {
            if !matches!(h.pub_state.recycle_retired_slot(v0_slot), Err(PubErr::SlotInUseOrPinned)) {
                return Err("recycle_retired_slot succeeded while reader thread B still held slot 0!".into());
            }
            Ok(())
        })?;
        sync.update(|s| s.writer_checked_b = true)?;
        writer_guard.disarm();

        let res_a = h_a.join().map_err(|_| "reader thread A panicked".to_string())?;
        let res_b = h_b.join().map_err(|_| "reader thread B panicked".to_string())?;
        res_a?;
        res_b?;

        // Now BOTH concurrent reader threads have unpinned -> slot 0 recycles cleanly!
        with_locked_host_pub(&host_pub, "b1-recycle-ok", |h| {
            h.pub_state.recycle_retired_slot(v0_slot).map_err(|_| "recycle_retired_slot after both threads unpinned failed".to_string())?;
            h.immutable_slots[v0_slot] = None;
            Ok(())
        })?;
        Ok((rb, insns))
    })?;

    // Beat 2 (clean): x = 7 -> 7 => (x=7, old_x=7, new_x=7, count=0), dirty sentinel 9999 overwritten -> 0!
    {
        let desc2 = make_desc(2, 1, sb_digest, 1, 101, 102, 1, make_disjoint_grant(1, 4, 3, KERNEL_RESERVED_TOP_PFN + 0x200));
        let (mut cap, active_v1) = with_locked_host_pub(&host_pub, "b2-begin", |h| {
            let cap = match h.pub_state.begin_attempt(&desc2) {
                Ok(BeginOutcome::Started { cap, .. }) => cap,
                _ => return Err("Beat 2 begin_attempt failed".into()),
            };
            let active_v1 = h.pub_state.read_active().map_err(|_| "b2 read_active failed".to_string())?;
            Ok((cap, active_v1))
        })?;

        cap.start_dispatch().map_err(|_| "Beat 2 start_dispatch failed".to_string())?;
        let mut regs_in = [[-888i64; MAX_PUB_ROWS]; MAX_REGIONS];
        regs_in[0][0] = active_v1.cols[0][0]; // RO prev(x) = 7
        let (out_regs, scalar_out, _, _, _) = run_v1_silicon_and_verify_parity(
            "sourcebeat-beat2-silicon",
            &sb_prog,
            sb_ro_mask,
            true,
            1,
            &regs_in,
            1,
            9999,
        )?;
        let mut cand_cols = [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
        cand_cols[0] = out_regs[1];
        cand_cols[1] = out_regs[2];
        cand_cols[2] = out_regs[3];
        let mut rcpt2 = cap
            .complete_and_revoke(false, false, cand_cols, 1, 3, scalar_out)
            .map_err(|_| "Beat 2 complete_and_revoke failed".to_string())?;

        with_locked_host_pub(&host_pub, "b2-pub", |h| {
            match h.pub_state.publish_or_withhold_attempt(&mut rcpt2) {
                Ok(PublishOutcome::Published { slot, version: 2, cursor: 102 }) => {
                    let v2 = h.pub_state.read_active().map_err(|_| "b2 read_active v2 failed".to_string())?;
                    if v2.cols[0][0] != 7 || v2.cols[1][0] != 7 || v2.cols[2][0] != 7 || v2.scalar_export != 0 || v2.cursor != 102 {
                        return Err("Beat 2 snapshot mismatch (expected 7, 7, 7, 0 at cursor 102)".into());
                    }
                    h.immutable_slots[slot] = Some(Arc::new(v2));
                }
                _ => return Err("Beat 2 publish failed".into()),
            }
            Ok(())
        })?;
    }

    // Zero-row control on live silicon (`nrows = 0`, dirty sentinel 9999 MUST become 0!)
    {
        let regs_zero = [[0x5555i64; MAX_PUB_ROWS]; MAX_REGIONS];
        let (_, s0, _, _, _) = run_v1_silicon_and_verify_parity(
            "sourcebeat-nrows0-silicon",
            &sb_prog,
            sb_ro_mask,
            true,
            1,
            &regs_zero,
            0,
            9999,
        )?;
        if s0 != 0 {
            return Err(format!("SourceBeat nrows=0 expected scalar_out=0, got {s0}"));
        }
    }

    // ------------------------------------------------------------------------
    // 8b. REAL mid-attempt prefix execution + interruption + bit-identical retry
    //     (HIGH #3 fix: runs uninterrupted baseline of `sb_prog_12`, then executes
    //      REAL 4-op prefix on live silicon stopping before LtS+Reduce, withholds,
    //      verifies COMPLETE committed `SnapView` unchanged, retries identical full
    //      6-op bytes on same frozen v2 inputs, compares EVERY declared output
    //      bit-for-bit against uninterrupted baseline & verifies cursor advances ONCE!)
    //     + post-commit idempotent ack (idle AND while Beat 4 is active!) + stale rejection
    // ------------------------------------------------------------------------
    let mut rcpt_beat3_retired = {
        let sb_prog_12 = [
            OpV1::SetConst { dst: 0, val: 12 },
            OpV1::Fill { dst: 1, val_reg: 0 },                        // step 1: write x = 12
            OpV1::MapUn { dst: 2, src: 0, op: UnOpV1::Copy },         // step 2: old_x = prev(x)
            OpV1::MapUn { dst: 3, src: 1, op: UnOpV1::Copy },         // step 3: new_x = curr(x)
            OpV1::MapBin { dst: 4, a: 2, b: 3, op: BinOpV1::LtS },    // step 4: old_x < new_x
            OpV1::Reduce { dst_reg: 1, src: 4, op: RedOp::Add },      // step 5: count
        ];
        // Step 1: Uninterrupted baseline from frozen v2 (`prev(x) = 7`, `nrows = 1`)
        let v2_before = with_locked_host_pub(&host_pub, "b3-snap-v2", |h| {
            h.pub_state.read_active().map_err(|_| "b3 read_active v2 failed".to_string())
        })?;
        let mut frozen_in = [[-555i64; MAX_PUB_ROWS]; MAX_REGIONS];
        frozen_in[0][0] = v2_before.cols[0][0]; // 7
        let (base_regs, base_scalar, _, _, sb12_digest) = run_v1_silicon_and_verify_parity(
            "sourcebeat-beat3-uninterrupted-baseline",
            &sb_prog_12,
            sb_ro_mask,
            true,
            1,
            &frozen_in,
            1,
            -123,
        )?;
        if base_regs[1][0] != 12 || base_regs[2][0] != 7 || base_regs[3][0] != 12 || base_scalar != 1 {
            return Err("Uninterrupted Beat 3 baseline unexpected!".into());
        }

        // Step 2: Pin v2, start Beat 3, execute REAL 4-op prefix (stops BEFORE LtS + Reduce!)
        // on live Windows x64 silicon, observe partial candidate outputs, and interrupt!
        let desc3_a = make_desc(3, 1, sb12_digest, 2, 102, 103, 1, make_disjoint_grant(1, 4, 3, KERNEL_RESERVED_TOP_PFN + 0x300));
        let (pin_v2, mut cap_int) = with_locked_host_pub(&host_pub, "b3-int-begin", |h| {
            let pin_v2 = h.pub_state.pin_active_reader().map_err(|_| "pin_v2 failed".to_string())?;
            let cap_int = match h.pub_state.begin_attempt(&desc3_a) {
                Ok(BeginOutcome::Started { cap, .. }) => cap,
                _ => return Err("Beat 3 interrupted begin_attempt failed".into()),
            };
            Ok((pin_v2, cap_int))
        })?;

        cap_int.start_dispatch().map_err(|_| "cap_int start_dispatch failed".to_string())?;
        let (prefix_regs, prefix_scalar, _, _, _) = run_v1_silicon_and_verify_parity(
            "sourcebeat-beat3-prefix-interrupted",
            &sb_prog_12[..4],
            sb_ro_mask,
            false,
            0,
            &frozen_in,
            1,
            -123,
        )?;
        // Confirm the REAL prefix mutated candidate columns `(12, 7, 12)` while leaving scalar untouched (`-123`)!
        if prefix_regs[1][0] != 12 || prefix_regs[2][0] != 7 || prefix_regs[3][0] != 12 || prefix_scalar != -123 {
            return Err("Real 4-op prefix execution did not produce expected partial candidate state!".into());
        }
        let mut partial_cols = [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
        partial_cols[0] = prefix_regs[1];
        partial_cols[1] = prefix_regs[2];
        partial_cols[2] = prefix_regs[3];
        let mut rcpt_int = cap_int
            .complete_and_revoke(false, true, partial_cols, 1, 3, prefix_scalar)
            .map_err(|_| "cap_int complete_and_revoke failed".to_string())?;

        // Withhold interrupted attempt -> ENTIRE committed SnapView MUST equal `v2_before` bit-for-bit!
        let desc3_b = make_desc(3, 1, sb12_digest, 2, 102, 103, 1, make_disjoint_grant(1, 4, 3, KERNEL_RESERVED_TOP_PFN + 0x400));
        let mut cap_retry = with_locked_host_pub(&host_pub, "b3-int-withhold-and-retry", |h| {
            match h.pub_state.publish_or_withhold_attempt(&mut rcpt_int) {
                Ok(PublishOutcome::WithheldInterrupted) => {}
                _ => return Err("Interrupted Beat 3 was NOT withheld with WithheldInterrupted!".into()),
            }
            if !rcpt_int.is_retired() {
                return Err("Interrupted Beat 3 receipt was not retired!".into());
            }
            let after_int = h.pub_state.read_active().map_err(|_| "b3 after_int read_active failed".to_string())?;
            if after_int != v2_before {
                return Err("Interrupted Beat 3 mutated committed SnapView or cursor!".into());
            }
            // Step 3: Bit-identical retry with IDENTICAL frozen beat_id/digest/base/target_cursor!
            match h.pub_state.begin_attempt(&desc3_b) {
                Ok(BeginOutcome::Started { cap, base_version, base_cursor }) => {
                    if base_version != 2 || base_cursor != 102 {
                        return Err("Beat 3 retry did not observe unchanged base (2, 102)".into());
                    }
                    Ok(cap)
                }
                _ => Err("Beat 3 retry begin_attempt failed".into()),
            }
        })?;

        // Execute IDENTICAL full 6-op `sb_prog_12` bytes on live silicon from IDENTICAL `frozen_in`!
        cap_retry.start_dispatch().map_err(|_| "cap_retry start_dispatch failed".to_string())?;
        let (retry_regs, retry_scalar, _, _, retry_digest) = run_v1_silicon_and_verify_parity(
            "sourcebeat-beat3-retry-silicon",
            &sb_prog_12,
            sb_ro_mask,
            true,
            1,
            &frozen_in,
            1,
            -123,
        )?;
        if retry_digest != sb12_digest {
            return Err("Beat 3 retry program digest differed from uninterrupted baseline!".into());
        }
        let mut cand_cols = [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
        cand_cols[0] = retry_regs[1];
        cand_cols[1] = retry_regs[2];
        cand_cols[2] = retry_regs[3];
        let mut rcpt_retry = cap_retry
            .complete_and_revoke(false, false, cand_cols, 1, 3, retry_scalar)
            .map_err(|_| "cap_retry complete_and_revoke failed".to_string())?;

        with_locked_host_pub(&host_pub, "b3-retry-pub", |h| {
            match h.pub_state.publish_or_withhold_attempt(&mut rcpt_retry) {
                Ok(PublishOutcome::Published { slot, version: 3, cursor: 103 }) => {
                    let v3 = h.pub_state.read_active().map_err(|_| "b3 read_active v3 failed".to_string())?;
                    // Bit-exact comparison of EVERY declared output vs uninterrupted baseline!
                    if v3.nrows != 1
                        || v3.ncols != 3
                        || v3.cols[0][0] != base_regs[1][0]
                        || v3.cols[1][0] != base_regs[2][0]
                        || v3.cols[2][0] != base_regs[3][0]
                        || v3.scalar_export != base_scalar
                        || v3.cursor != 103
                        || v3.version != 3
                    {
                        return Err("Beat 3 retry output diverged from uninterrupted baseline or cursor advanced != 1!".into());
                    }
                    for c in 0..MAX_PUB_COLS {
                        for r in 0..MAX_PUB_ROWS {
                            if (c >= 3 || r >= 1) && v3.cols[c][r] != 0 {
                                return Err("Beat 3 retry leaked non-zero padding cell!".into());
                            }
                        }
                    }
                    h.immutable_slots[slot] = Some(Arc::new(v3));
                }
                _ => return Err("Beat 3 retry did not commit (version=3, cursor=103)".into()),
            }
            // Post-switch ack loss when idle: re-sending beat_id=3 MUST return AlreadyCommitted!
            match h.pub_state.begin_attempt(&desc3_b) {
                Ok(BeginOutcome::AlreadyCommitted { version: 3, cursor: 103 }) => {}
                _ => return Err("Post-commit ack retry (begin_attempt idle) did not return AlreadyCommitted!".into()),
            }
            match h.pub_state.publish_or_withhold_attempt(&mut rcpt_retry) {
                Ok(PublishOutcome::AlreadyCommitted { version: 3, cursor: 103 }) => {}
                _ => return Err("Post-commit ack retry (publish idle) did not return AlreadyCommitted!".into()),
            }
            let desc_stale = make_desc(2, 1, sb12_digest, 3, 103, 104, 1, make_disjoint_grant(1, 4, 3, KERNEL_RESERVED_TOP_PFN + 0x450));
            if !matches!(h.pub_state.begin_attempt(&desc_stale), Err(PubErr::StaleBeatId)) {
                return Err("Stale beat_id=2 was not rejected with StaleBeatId!".into());
            }
            // Pinned v2 reader still intact across interruption + retry + ack loss!
            let v2_pin_view = h.pub_state.read_pinned(&pin_v2).ok_or("pin_v2 lost across Beat 3")?;
            if v2_pin_view != v2_before {
                return Err("pin_v2 view corrupted across Beat 3!".into());
            }
            h.pub_state.unpin_reader(pin_v2).map_err(|_| "unpin_reader pin_v2 failed".to_string())?;
            Ok(())
        })?;
        rcpt_retry
    };

    // ------------------------------------------------------------------------
    // 8c. Separate deterministic `Repeat` `fuel_exhausted` withhold test
    //     (NO `allow_partial`! Identical retry exhausts again & never advances cursor!)
    //     ALSO verifies Finding #4: while Beat 4 is active, replaying Beat 3's
    //     `begin_attempt` AND `publish_or_withhold_attempt` returns `AlreadyCommitted`
    //     WITHOUT disturbing active Beat 4!
    // ------------------------------------------------------------------------
    {
        let exhaust_prog = [
            OpV1::SetConst { dst: 0, val: 1 },
            OpV1::SetConst { dst: 1, val: 1 },
            OpV1::Repeat { fuel: 3, cond_reg: 1, body_len: 2 },
            OpV1::SetBinImm { dst: 0, a: 0, imm: 10, op: BinOpV1::Add },
            OpV1::Fill { dst: 0, val_reg: 0 }, // mutates candidate memory during Repeat!
        ];
        // Run twice with identical inputs (beat_id = 4, target_cursor = 104): MUST withhold BOTH times!
        for retry_idx in 0..2u64 {
            let mut a = Arena::new();
            a.add_region(0, &[12]);
            let mut ir_regs = [0i64; MAX_REGS];
            let res = exec_prog_v1(&exhaust_prog, &a.regions, &mut a.mem, &mut ir_regs);
            if !res.ok || !res.fuel_exhausted || a.slice(0) != [31] {
                return Err(format!(
                    "Repeat exhaustion oracle unexpected (retry={retry_idx} ok={} fuel={} mem={:?})",
                    res.ok, res.fuel_exhausted, a.slice(0)
                ));
            }
            let desc4 = make_desc(4, 1, [0x44u8; 32], 3, 103, 104, 1, make_disjoint_grant(1, 3, 3, KERNEL_RESERVED_TOP_PFN + 0x500 + retry_idx * 0x100));
            let mut partial_cand = [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
            partial_cand[0][0] = a.slice(0)[0]; // 31 (partial Repeat output that MUST NOT publish!)
            with_locked_host_pub(&host_pub, "b4-fuel", |h| {
                let mut cap = match h.pub_state.begin_attempt(&desc4) {
                    Ok(BeginOutcome::Started { cap, .. }) => cap,
                    _ => return Err(format!("Fuel withhold retry={retry_idx} begin_attempt failed")),
                };
                // While Beat 4 is active, replay committed Beat 3 -> MUST return AlreadyCommitted!
                let desc3_replay = make_desc(3, 1, [0x33u8; 32], 3, 103, 103, 1, desc4.grant);
                match h.pub_state.begin_attempt(&desc3_replay) {
                    Ok(BeginOutcome::AlreadyCommitted { version: 3, cursor: 103 }) => {}
                    _ => return Err("Replay begin_attempt(3) while Beat 4 active did NOT return AlreadyCommitted!".into()),
                }
                match h.pub_state.publish_or_withhold_attempt(&mut rcpt_beat3_retired) {
                    Ok(PublishOutcome::AlreadyCommitted { version: 3, cursor: 103 }) => {}
                    _ => return Err("Replay publish(3) while Beat 4 active did NOT return AlreadyCommitted!".into()),
                }
                cap.start_dispatch().map_err(|_| "Fuel cap start_dispatch failed".to_string())?;
                let mut rcpt = cap
                    .complete_and_revoke(res.fuel_exhausted, false, partial_cand, 1, 3, ir_regs[0])
                    .map_err(|_| "Fuel cap complete_and_revoke failed".to_string())?;
                match h.pub_state.publish_or_withhold_attempt(&mut rcpt) {
                    Ok(PublishOutcome::WithheldFuelExhausted) => {}
                    _ => return Err(format!("Repeat fuel exhaustion retry={retry_idx} was NOT withheld!")),
                }
                let snap = h.pub_state.read_active().map_err(|_| "b4 read_active failed".to_string())?;
                if snap.version != 3 || snap.cursor != 103 || snap.cols[0][0] != 12 || snap.scalar_export != 1 {
                    return Err("Fuel exhaustion leaked partial Repeat state or advanced cursor!".into());
                }
                Ok(())
            })?;
        }
    }

    // ------------------------------------------------------------------------
    // 8d. Adversarial `PublisherAuthority`, `BeatPublisher`, `AttemptCap` & `AttemptReceipt`
    //     negative controls:
    //       - Same-authority drop & recreation produces strictly distinct pub_id (HIGH #1)
    //       - Non-losing `unpin_reader` returns untouched pin on PublisherMismatch & LockNotHeld,
    //         allowing clean recovery on owning publisher (MEDIUM #6)
    //       - `declared_out_count = 8` (MAX_PUB_COLS) accepted, `9` rejected (MEDIUM #7)
    //       - Lock discipline, receipt retirement, base mismatch, cursor regression, page overlap
    // ------------------------------------------------------------------------
    {
        let grant_ok = make_disjoint_grant(1, 3, 3, KERNEL_RESERVED_TOP_PFN + 0x900);
        let desc_ok = make_desc(5, 1, sb_digest, 3, 103, 104, 1, grant_ok);

        // Lock discipline (unlocked `read_active`, `begin_attempt`, `pin_active_reader`, `recycle_retired_slot`)
        {
            let mut g = host_pub.lock().map_err(|_| "adv lock poisoned".to_string())?;
            if !matches!(g.pub_state.read_active(), Err(PubErr::LockNotHeld))
                || !matches!(g.pub_state.begin_attempt(&desc_ok), Err(PubErr::LockNotHeld))
                || !matches!(g.pub_state.pin_active_reader(), Err(PubErr::LockNotHeld))
                || !matches!(g.pub_state.recycle_retired_slot(0), Err(PubErr::LockNotHeld))
            {
                return Err("Unlocked BeatPublisher operation (including read_active) was not rejected with LockNotHeld!".into());
            }
        }

        // Same-authority publisher drop & recreation test (HIGH #1):
        // Mint pub_old (id=2), mint pin_old + rcpt_old, DROP pub_old, recreate pub_new (id=3)
        // with identical cursor/shape -> pub_new MUST reject old pin & old receipt with PublisherMismatch!
        let (pin_old, mut rcpt_old, old_id) = {
            let mut pub_old = authority
                .create_publisher(500, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
                .map_err(|_| "pub_old create_publisher failed".to_string())?;
            let old_id = pub_old.pub_id();
            pub_old.acquire_lock().map_err(|_| "pub_old lock failed".to_string())?;
            let pin_old = pub_old.pin_active_reader().map_err(|_| "pub_old pin failed".to_string())?;
            let desc_old = make_desc(1, 1, sb_digest, 0, 500, 501, 1, grant_ok);
            let mut cap_old = match pub_old.begin_attempt(&desc_old) {
                Ok(BeginOutcome::Started { cap, .. }) => cap,
                _ => return Err("pub_old begin_attempt failed".into()),
            };
            cap_old.start_dispatch().map_err(|_| "pub_old start_dispatch failed".to_string())?;
            let rcpt_old = cap_old
                .complete_and_revoke(false, false, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
                .map_err(|_| "pub_old revoke failed".to_string())?;
            pub_old.release_lock().map_err(|_| "pub_old release failed".to_string())?;
            (pin_old, rcpt_old, old_id)
        }; // pub_old dropped here!
        let mut pub_recreated = authority
            .create_publisher(500, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
            .map_err(|_| "pub_recreated create_publisher failed".to_string())?;
        if pub_recreated.pub_id() <= old_id {
            return Err("Recreated publisher reused or failed to advance pub_id!".into());
        }
        pub_recreated.acquire_lock().map_err(|_| "pub_recreated lock failed".to_string())?;
        if pub_recreated.read_pinned(&pin_old).is_some() {
            return Err("Recreated publisher accepted old dropped publisher's ReaderPin!".into());
        }
        if !matches!(pub_recreated.unpin_reader(pin_old), Err((_, PubErr::PublisherMismatch))) {
            return Err("Recreated publisher did not reject old dropped publisher's pin with PublisherMismatch!".into());
        }
        if !matches!(pub_recreated.publish_or_withhold_attempt(&mut rcpt_old), Err(PubErr::PublisherMismatch)) {
            return Err("Recreated publisher did not reject old dropped publisher's receipt with PublisherMismatch!".into());
        }
        pub_recreated.release_lock().map_err(|_| "pub_recreated release failed".to_string())?;

        // Non-losing `unpin_reader` recovery test (MEDIUM #6):
        // Mint pin_pub2 on pub2 -> rejected by pub1 (returns pin!) -> rejected by unlocked pub2
        // (returns pin!) -> cleanly unpinned on locked pub2!
        let mut pub2 = authority
            .create_publisher(600, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
            .map_err(|_| "pub2 create_publisher failed".to_string())?;
        pub2.acquire_lock().map_err(|_| "pub2 lock failed".to_string())?;
        let pin_pub2 = pub2.pin_active_reader().map_err(|_| "pub2 pin failed".to_string())?;
        let desc_pub2 = make_desc(3, 1, sb_digest, 0, 600, 601, 1, grant_ok);
        let mut cap_pub2 = match pub2.begin_attempt(&desc_pub2) {
            Ok(BeginOutcome::Started { cap, .. }) => cap,
            _ => return Err("pub2 begin_attempt failed".into()),
        };
        cap_pub2.start_dispatch().map_err(|_| "pub2 start_dispatch failed".to_string())?;
        let mut rcpt_pub2 = cap_pub2
            .complete_and_revoke(false, false, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
            .map_err(|_| "pub2 revoke failed".to_string())?;
        pub2.release_lock().map_err(|_| "pub2 release failed".to_string())?;

        let recovered_pin = with_locked_host_pub(&host_pub, "adv-checks", |h| {
            let p = &mut h.pub_state;
            if !matches!(p.acquire_lock(), Err(PubErr::LockContended)) {
                return Err("Double acquire_lock was not rejected with LockContended!".into());
            }
            let desc_zero_beat = make_desc(0, 1, sb_digest, 3, 103, 104, 1, grant_ok);
            if !matches!(p.begin_attempt(&desc_zero_beat), Err(PubErr::InvalidBeatId)) {
                return Err("beat_id=0 was not rejected with InvalidBeatId!".into());
            }
            if !matches!(p.recycle_retired_slot(p.active_slot()), Err(PubErr::SlotInUseOrPinned)) {
                return Err("Recycling active_slot was not rejected!".into());
            }
            // Cross-publisher pin rejected WITHOUT losing pin!
            if p.read_pinned(&pin_pub2).is_some() {
                return Err("Publisher 1 accepted read_pinned for Publisher 2's pin!".into());
            }
            let recovered_pin = match p.unpin_reader(pin_pub2) {
                Err((ret_pin, PubErr::PublisherMismatch)) => ret_pin,
                _ => return Err("Publisher 1 did not return (pin, PublisherMismatch)!".into()),
            };
            // Cross-publisher AttemptReceipt MUST fail with PublisherMismatch EVEN for beat_id=3!
            if !matches!(p.publish_or_withhold_attempt(&mut rcpt_pub2), Err(PubErr::PublisherMismatch)) {
                return Err("Publisher 1 did not reject Publisher 2's AttemptReceipt with PublisherMismatch!".into());
            }

            // Grant bounds, pairwise disjointness, and `declared_out_count <= MAX_PUB_COLS` (8 ok, 9 rejected!)
            let zero_ro = [0u64; MAX_ATTEMPT_RO_PAGES];
            let zero_rw = [0u64; MAX_ATTEMPT_RW_PAGES];
            let g_kern = AttemptPageGrant {
                dom_id: 0, ctx_pfn: 0x50, code_pfn: 0x201, stack_pfn: 0x202, scalar_out_pfn: 0x203,
                ro_in_pfns: zero_ro, ro_in_count: 0, rw_out_pfns: zero_rw, rw_out_count: 0, declared_out_count: 0,
            };
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 3, 103, 104, 1, g_kern)), Err(PubErr::InvalidPageBounds)) {
                return Err("begin_attempt accepted kernel-reserved PFN < 0x100!".into());
            }
            let g_wx = AttemptPageGrant {
                dom_id: 0, ctx_pfn: 0x200, code_pfn: 0x201, stack_pfn: 0x201, scalar_out_pfn: 0x203,
                ro_in_pfns: zero_ro, ro_in_count: 0, rw_out_pfns: zero_rw, rw_out_count: 0, declared_out_count: 0,
            };
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 3, 103, 104, 1, g_wx)), Err(PubErr::PageOverlap)) {
                return Err("begin_attempt accepted overlapping code/stack PFN!".into());
            }
            let mut ro_ov = [0u64; MAX_ATTEMPT_RO_PAGES];
            let mut rw_ov = [0u64; MAX_ATTEMPT_RW_PAGES];
            ro_ov[0] = 0x300;
            rw_ov[0] = 0x300;
            let g_rorw = AttemptPageGrant {
                dom_id: 0, ctx_pfn: 0x200, code_pfn: 0x201, stack_pfn: 0x202, scalar_out_pfn: 0x203,
                ro_in_pfns: ro_ov, ro_in_count: 1, rw_out_pfns: rw_ov, rw_out_count: 1, declared_out_count: 1,
            };
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 3, 103, 104, 1, g_rorw)), Err(PubErr::PageOverlap)) {
                return Err("begin_attempt accepted overlapping RO/RW PFN!".into());
            }
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 3, 103, 104, 1, make_disjoint_grant(1, 2, 3, 0x400))), Err(PubErr::InvalidCount)) {
                return Err("begin_attempt accepted declared_out_count > rw_out_count!".into());
            }
            // Boundary test (MEDIUM #7): declared_out_count = 9 (> MAX_PUB_COLS = 8) rejected!
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 3, 103, 104, 1, make_disjoint_grant(1, 9, 9, 0x420))), Err(PubErr::InvalidCount)) {
                return Err("begin_attempt accepted declared_out_count=9 > MAX_PUB_COLS=8!".into());
            }
            // Base mismatch & cursor regression rejected at begin_attempt!
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 99, 103, 104, 1, grant_ok)), Err(PubErr::BaseMismatch)) {
                return Err("begin_attempt accepted wrong base_version!".into());
            }
            if !matches!(p.begin_attempt(&make_desc(5, 1, sb_digest, 3, 103, 99, 1, grant_ok)), Err(PubErr::CursorRegression)) {
                return Err("begin_attempt accepted target_cursor < base_cursor!".into());
            }
            // Boundary test (MEDIUM #7): declared_out_count = 8 (== MAX_PUB_COLS) ACCEPTED!
            let desc_8 = make_desc(5, 1, sb_digest, 3, 103, 104, 1, make_disjoint_grant(1, 8, 8, 0x440));
            let mut cap8 = match p.begin_attempt(&desc_8) {
                Ok(BeginOutcome::Started { cap, .. }) => cap,
                _ => return Err("begin_attempt rejected valid boundary declared_out_count=8!".into()),
            };
            cap8.start_dispatch().map_err(|_| "cap8 start failed".to_string())?;
            let mut rcpt8 = cap8
                .complete_and_revoke(false, true, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 8, 0)
                .map_err(|_| "cap8 revoke failed".to_string())?;
            // Cleanly cancel attempt 5 via WithheldInterrupted & test retired receipt reuse!
            match p.publish_or_withhold_attempt(&mut rcpt8) {
                Ok(PublishOutcome::WithheldInterrupted) => {}
                _ => return Err("adv attempt 5 cleanup withhold failed".into()),
            }
            // Start attempt 6 and try reusing retired `rcpt8` -> MUST reject with ReceiptRetired!
            let desc_6 = make_desc(6, 1, sb_digest, 3, 103, 104, 1, grant_ok);
            let mut cap6 = match p.begin_attempt(&desc_6) {
                Ok(BeginOutcome::Started { cap, .. }) => cap,
                _ => return Err("adv begin_attempt(6) failed".into()),
            };
            if !matches!(p.publish_or_withhold_attempt(&mut rcpt8), Err(PubErr::ReceiptRetired)) {
                return Err("Reusing retired AttemptReceipt was not rejected with ReceiptRetired!".into());
            }
            cap6.start_dispatch().map_err(|_| "cap6 start failed".to_string())?;
            let mut rcpt6 = cap6
                .complete_and_revoke(false, true, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
                .map_err(|_| "cap6 revoke failed".to_string())?;
            match p.publish_or_withhold_attempt(&mut rcpt6) {
                Ok(PublishOutcome::WithheldInterrupted) => {}
                _ => return Err("adv attempt 6 cleanup withhold failed".into()),
            }
            Ok(recovered_pin)
        })?;

        // Recover `recovered_pin` after unlocked `LockNotHeld` rejection and cleanly unpin on owning `pub2`!
        let recovered_pin = match pub2.unpin_reader(recovered_pin) {
            Err((ret_pin, PubErr::LockNotHeld)) => ret_pin,
            _ => return Err("Unlocked pub2.unpin_reader did not return (pin, LockNotHeld)!".into()),
        };
        pub2.acquire_lock().map_err(|_| "pub2 relock failed".to_string())?;
        pub2.unpin_reader(recovered_pin).map_err(|_| "Recovered pin failed to unpin on owning pub2!".to_string())?;
        pub2.release_lock().map_err(|_| "pub2 final release failed".to_string())?;

        // Independent-authority cross-publisher rejection test (Round 3 HIGH #1):
        // Two independent `PublisherAuthority::new()` calls mint strictly distinct `auth_gen`
        // values even though both mint `pub_id == 1` with identical cursor/shape!
        let mut auth_x = PublisherAuthority::new().map_err(|_| "auth_x new failed".to_string())?;
        let mut auth_y = PublisherAuthority::new().map_err(|_| "auth_y new failed".to_string())?;
        if auth_x.auth_gen() == auth_y.auth_gen() || auth_x.auth_gen() == 0 || auth_y.auth_gen() == 0 {
            return Err(format!(
                "Independent PublisherAuthority instances collided: auth_x={} auth_y={}",
                auth_x.auth_gen(),
                auth_y.auth_gen()
            ));
        }
        let mut pub_x = auth_x
            .create_publisher(700, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
            .map_err(|_| "pub_x create_publisher failed".to_string())?;
        let mut pub_y = auth_y
            .create_publisher(700, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
            .map_err(|_| "pub_y create_publisher failed".to_string())?;
        if pub_x.pub_id() != 1 || pub_y.pub_id() != 1 || pub_x.auth_gen() == pub_y.auth_gen() {
            return Err("Expected identical pub_id==1 with distinct auth_gen across independent authorities!".into());
        }
        pub_x.acquire_lock().map_err(|_| "pub_x lock failed".to_string())?;
        let pin_x = pub_x.pin_active_reader().map_err(|_| "pub_x pin failed".to_string())?;
        let desc_x = make_desc(1, 1, sb_digest, 0, 700, 701, 1, grant_ok);
        let mut cap_x = match pub_x.begin_attempt(&desc_x) {
            Ok(BeginOutcome::Started { cap, .. }) => cap,
            _ => return Err("pub_x begin_attempt failed".into()),
        };
        cap_x.start_dispatch().map_err(|_| "cap_x start failed".to_string())?;
        let mut rcpt_x = cap_x
            .complete_and_revoke(false, false, [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS], 1, 3, 0)
            .map_err(|_| "cap_x revoke failed".to_string())?;
        pub_x.release_lock().map_err(|_| "pub_x release failed".to_string())?;

        pub_y.acquire_lock().map_err(|_| "pub_y lock failed".to_string())?;
        if pub_y.read_pinned(&pin_x).is_some() {
            return Err("Independent-authority pub_y accepted pub_x's ReaderPin!".into());
        }
        let pin_x = match pub_y.unpin_reader(pin_x) {
            Err((ret_pin, PubErr::PublisherMismatch)) => ret_pin,
            _ => return Err("Independent-authority pub_y did not return (pin, PublisherMismatch)!".into()),
        };
        if !matches!(pub_y.publish_or_withhold_attempt(&mut rcpt_x), Err(PubErr::PublisherMismatch)) {
            return Err("Independent-authority pub_y did not reject pub_x's AttemptReceipt!".into());
        }
        // Ordered `begin_attempt` error-priority tests (Round 3 MEDIUM):
        // Stage 3 (`InvalidPageBounds`) precedes Stage 4 (`PageOverlap`);
        // Stage 1 (`InvalidDomain`) precedes Stage 3 (`InvalidPageBounds`);
        // `InvalidBeatId` precedes `BaseMismatch`.
        let mut ro_bad_and_dup = [0u64; MAX_ATTEMPT_RO_PAGES];
        ro_bad_and_dup[0] = 0x50; // invalid kernel-reserved PFN
        let g_bounds_over_overlap = AttemptPageGrant {
            dom_id: 0,
            ctx_pfn: 0x200,
            code_pfn: 0x200, // ALSO overlaps ctx_pfn!
            stack_pfn: 0x202,
            scalar_out_pfn: 0x203,
            ro_in_pfns: ro_bad_and_dup,
            ro_in_count: 1,
            rw_out_pfns: [0u64; MAX_ATTEMPT_RW_PAGES],
            rw_out_count: 0,
            declared_out_count: 0,
        };
        if !matches!(
            pub_y.begin_attempt(&make_desc(1, 1, sb_digest, 0, 700, 701, 1, g_bounds_over_overlap)),
            Err(PubErr::InvalidPageBounds)
        ) {
            return Err("begin_attempt did not prioritize InvalidPageBounds ahead of PageOverlap!".into());
        }
        let mut g_dom_over_bounds = g_bounds_over_overlap;
        g_dom_over_bounds.dom_id = 999;
        if !matches!(
            pub_y.begin_attempt(&make_desc(1, 1, sb_digest, 0, 700, 701, 1, g_dom_over_bounds)),
            Err(PubErr::InvalidDomain)
        ) {
            return Err("begin_attempt did not prioritize InvalidDomain ahead of InvalidPageBounds!".into());
        }
        if !matches!(
            pub_y.begin_attempt(&make_desc(0, 1, sb_digest, 99, 700, 701, 1, grant_ok)),
            Err(PubErr::InvalidBeatId)
        ) {
            return Err("begin_attempt did not prioritize InvalidBeatId ahead of BaseMismatch!".into());
        }
        pub_y.release_lock().map_err(|_| "pub_y release failed".to_string())?;

        // Cleanly unpin recovered `pin_x` on owning `pub_x`
        pub_x.acquire_lock().map_err(|_| "pub_x relock failed".to_string())?;
        pub_x.unpin_reader(pin_x).map_err(|_| "pub_x unpin_reader recovered pin_x failed".to_string())?;
        pub_x.release_lock().map_err(|_| "pub_x final release failed".to_string())?;

        // FaultSafeSync non-hang verification (Round 3 MEDIUM):
        // An injected early failure in a peer thread wakes the waiter immediately (< 1 s) with Err!
        let fail_t0 = Instant::now();
        let sync_fail = Arc::new(FaultSafeSync::new(Duration::from_secs(5)));
        let sync_fail_peer = Arc::clone(&sync_fail);
        let peer_res = std::thread::scope(|sc| {
            let h = sc.spawn(move || -> Result<(), String> {
                let _g = AbortGuard::new(&sync_fail_peer, "injected-early-fail");
                Err("injected early reader error".into())
            });
            let wait_res = sync_fail.wait_until("wait-after-injected-fail", |s| s.commit_done);
            let jr = h.join().map_err(|_| "injected peer panicked".to_string())?;
            Ok::<_, String>((wait_res, jr))
        })?;
        if peer_res.0.is_ok() || peer_res.1.is_ok() || fail_t0.elapsed() > Duration::from_secs(1) {
            return Err(format!(
                "FaultSafeSync did not wake promptly on early peer failure (elapsed={:?})",
                fail_t0.elapsed()
            ));
        }
    }

    // ------------------------------------------------------------------------
    // 8e. Full narrow Ring-3 IR v1 opcode matrix on LIVE Windows x64 silicon
    //     (all MapUn x4, MapBin x9, MapSelect disjoint + 3 in-place aliases, Fill, Reduce(Add))
    //     + negative `emit_v1_ring3` rejections
    // ------------------------------------------------------------------------
    {
        let mut init = [[0i64; MAX_PUB_ROWS]; MAX_REGIONS];
        init[0] = [0, 1, -1, 7, -42, i64::MIN, i64::MAX, 123];
        init[1] = [0, -1, 1, 7, 13, i64::MAX, i64::MIN, -456];
        init[2] = [1, 0, -5, 0, 99, 0, i64::MIN, 1]; // cond for MapSelect
        let ro_012: u16 = (1u16 << 0) | (1u16 << 1) | (1u16 << 2);

        // Program exercising SetConst + Fill + ALL 4 UnOps + ALL 9 BinOps + MapSelect + Reduce(Add)
        let full_matrix_prog = [
            OpV1::SetConst { dst: 0, val: -1234567890123i64 },
            OpV1::Fill { dst: 3, val_reg: 0 },
            OpV1::MapUn { dst: 4, src: 0, op: UnOpV1::Copy },
            OpV1::MapUn { dst: 5, src: 0, op: UnOpV1::Neg },
            OpV1::MapUn { dst: 6, src: 0, op: UnOpV1::BitNot },
            OpV1::MapUn { dst: 7, src: 0, op: UnOpV1::LogNot },
            OpV1::MapBin { dst: 8, a: 0, b: 1, op: BinOpV1::Add },
            OpV1::MapBin { dst: 9, a: 0, b: 1, op: BinOpV1::Sub },
            OpV1::MapBin { dst: 10, a: 0, b: 1, op: BinOpV1::Mul },
            OpV1::MapBin { dst: 11, a: 0, b: 1, op: BinOpV1::And },
            OpV1::MapBin { dst: 12, a: 0, b: 1, op: BinOpV1::Or },
            OpV1::MapBin { dst: 13, a: 0, b: 1, op: BinOpV1::Xor },
            OpV1::MapBin { dst: 14, a: 0, b: 1, op: BinOpV1::Eq },
            OpV1::MapSelect { dst: 15, cond: 2, t: 8, f: 9 },
            OpV1::Reduce { dst_reg: 5, src: 15, op: RedOp::Add },
        ];
        for nrows in [0usize, 1, 7, MAX_PUB_ROWS] {
            run_v1_silicon_and_verify_parity(
                &format!("v1-ring3-matrix-a-n{nrows}"),
                &full_matrix_prog,
                ro_012,
                true,
                5,
                &init,
                nrows,
                -9999,
            )?;
        }

        // Second program testing LtS, LtU, in-place MapUn (`dst==src`), in-place MapBin
        // (`dst==a`, `dst==b`, `dst==a==b`), in-place MapSelect (`dst==cond`, `dst==t`, `dst==f`),
        // AND max scalar register `31` (`MAX_REGS - 1`) + no scalar export!
        let cmp_and_inplace_prog = [
            OpV1::SetConst { dst: 31, val: -19 },
            OpV1::Fill { dst: 9, val_reg: 31 },
            OpV1::MapBin { dst: 3, a: 0, b: 1, op: BinOpV1::LtS },
            OpV1::MapBin { dst: 4, a: 0, b: 1, op: BinOpV1::LtU },
            OpV1::MapUn { dst: 5, src: 2, op: UnOpV1::Copy },
            OpV1::MapSelect { dst: 5, cond: 5, t: 3, f: 4 }, // in-place dst==cond
            OpV1::MapUn { dst: 6, src: 3, op: UnOpV1::Copy },
            OpV1::MapSelect { dst: 6, cond: 2, t: 6, f: 4 }, // in-place dst==t
            OpV1::MapUn { dst: 7, src: 4, op: UnOpV1::Copy },
            OpV1::MapSelect { dst: 7, cond: 2, t: 3, f: 7 }, // in-place dst==f
            OpV1::MapUn { dst: 5, src: 5, op: UnOpV1::Neg },  // in-place MapUn dst==src
            OpV1::MapUn { dst: 6, src: 6, op: UnOpV1::BitNot }, // in-place MapUn dst==src
            OpV1::MapUn { dst: 7, src: 7, op: UnOpV1::LogNot }, // in-place MapUn dst==src
            OpV1::MapBin { dst: 8, a: 5, b: 6, op: BinOpV1::Add },
            OpV1::MapBin { dst: 8, a: 8, b: 7, op: BinOpV1::Sub }, // in-place MapBin dst==a
            OpV1::MapBin { dst: 8, a: 9, b: 8, op: BinOpV1::Sub }, // in-place MapBin dst==b
            OpV1::MapBin { dst: 8, a: 8, b: 8, op: BinOpV1::Mul }, // in-place MapBin dst==a==b
            OpV1::Reduce { dst_reg: 31, src: 8, op: RedOp::Add },  // export via max reg 31!
        ];
        for nrows in [0usize, 1, 7] {
            run_v1_silicon_and_verify_parity(
                &format!("v1-ring3-cmp-inplace-maxreg31-n{nrows}"),
                &cmp_and_inplace_prog,
                ro_012,
                true,
                31,
                &init,
                nrows,
                4242,
            )?;
            run_v1_silicon_and_verify_parity(
                &format!("v1-ring3-no-export-n{nrows}"),
                &cmp_and_inplace_prog,
                ro_012,
                false,
                0,
                &init,
                nrows,
                7777,
            )?;
        }

        // Exact 32-op worst-case boundary (32x MapSelect) accepted on live silicon,
        // and 33-op boundary rejected with `TooManyOps`!
        let max_32_ops = vec![OpV1::MapSelect { dst: 3, cond: 2, t: 0, f: 1 }; MAX_V1_EMIT_OPS];
        let (_, _, b32, i32_cnt, _) = run_v1_silicon_and_verify_parity(
            "v1-ring3-32-mapselect-boundary",
            &max_32_ops,
            ro_012,
            false,
            0,
            &init,
            MAX_PUB_ROWS,
            1111,
        )?;
        if b32 > 2338 || i32_cnt > 512 {
            return Err(format!("32-op worst-case exceeded bounds: {b32}B, {i32_cnt} insns"));
        }
        let over_33_ops = vec![OpV1::MapSelect { dst: 3, cond: 2, t: 0, f: 1 }; MAX_V1_EMIT_OPS + 1];
        if !matches!(emit_v1_ring3(&over_33_ops, ro_012, false, 0), Err(EmitV1Err::TooManyOps)) {
            return Err("33-op program was not rejected with TooManyOps!".into());
        }

        // Negative `emit_v1_ring3` rejections
        if !matches!(emit_v1_ring3(&[], 0, false, 0), Err(EmitV1Err::EmptyProgram)) {
            return Err("Empty program was not rejected by emit_v1_ring3".into());
        }
        if !matches!(
            emit_v1_ring3(&[OpV1::MapUn { dst: 99, src: 0, op: UnOpV1::Copy }], 0, false, 0),
            Err(EmitV1Err::InvalidIndex)
        ) {
            return Err("Out-of-range region index 99 was not rejected with InvalidIndex".into());
        }
        if !matches!(
            emit_v1_ring3(&[OpV1::MapUn { dst: 0, src: 1, op: UnOpV1::Copy }], 1u16 << 0, false, 0),
            Err(EmitV1Err::WritesReadOnlyRegion)
        ) {
            return Err("Write to RO region was not rejected by emit_v1_ring3".into());
        }
        if !matches!(
            emit_v1_ring3(&[OpV1::Fill { dst: 1, val_reg: 3 }], 0, false, 0),
            Err(EmitV1Err::UninitializedScalarReg)
        ) {
            return Err("Fill from uninitialized scalar reg was not rejected by emit_v1_ring3".into());
        }
        if !matches!(
            emit_v1_ring3(&[OpV1::SetConst { dst: 0, val: 1 }], 0, true, 1),
            Err(EmitV1Err::InvalidScalarExport)
        ) {
            return Err("Export of uninitialized scalar reg was not rejected by emit_v1_ring3".into());
        }
        for bad_op in [
            OpV1::Repeat { fuel: 2, cond_reg: 0, body_len: 0 },
            OpV1::If { cond_reg: 0, then_len: 0, else_len: 0 },
            OpV1::SortBy { key: 0, payload: 1, has_payload: false, tag: 2 },
            OpV1::MapBin { dst: 1, a: 0, b: 0, op: BinOpV1::DivS },
            OpV1::MapBin { dst: 1, a: 0, b: 0, op: BinOpV1::RemS },
            OpV1::Reduce { dst_reg: 0, src: 0, op: RedOp::MinS },
        ] {
            if !matches!(emit_v1_ring3(&[bad_op], 0, false, 0), Err(EmitV1Err::UnsupportedOp)) {
                return Err("Unsupported op outside narrow Ring-3 subset was not rejected!".into());
            }
        }
    }

    println!(
        "  [PASS] v1-8. Step 7 (BeatPublisher atomic switch/pin/recycle/ack, AttemptCap W^X/single-use, live x86-64 SourceBeat [{sb_ring3_bytes}B, {sb_insns} insns], interrupt+retry, Repeat fuel withhold, full opcode silicon parity) verified."
    );
    Ok(())
}

// v1-9: exercise the actual source compiler and the CLI's publication path.
use crate::lower_v1::{compile_source_beat_v1, CompiledSourceBeatV1};
use crate::run_v1::{active, locked, publisher, Publisher, Runner, Table};

fn run_v1_chunks_silicon_and_verify_parity(
    runner: &mut Runner<'_>,
    host: &Publisher,
    interrupted: bool,
) -> Result<SnapView, String> {
    let before = active(host)?;
    let (outcome, after) = runner.attempt(host, interrupted)?;
    if interrupted {
        if outcome != PublishOutcome::WithheldInterrupted || after != before || active(host)? != before {
            return Err("interruption leaked a partial snapshot or advanced the cursor".into());
        }
    } else if !matches!(outcome, PublishOutcome::Published { .. })
        || after.version != before.version + 1
        || after.cursor != before.cursor + 1
        || active(host)? != after
    {
        return Err("beat did not publish exactly once".into());
    }
    Ok(after)
}

fn test_wide_silicon_grid() -> Result<(), String> {
    let edges = [
        0,
        1,
        -1,
        32768,
        -32768,
        65536,
        -65536,
        i32::MIN as i64,
        i32::MAX as i64,
        1i64 << 32,
        -(1i64 << 32),
        i64::MIN,
        i64::MAX,
        i64::MIN + 1,
        i64::MAX - 1,
    ];
    let mul = |dst, a, b| OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide };
    // Batch distinct, left-alias, right-alias and square results into disjoint
    // columns. Every pair exercises all four instructions in the same call.
    let ops = [mul(2, 0, 1), mul(3, 3, 1), mul(4, 0, 4), mul(5, 5, 5)];
    for a in edges {
        for batch in edges.chunks(MAX_PUB_ROWS) {
            let mut initial = [[0i64; MAX_PUB_ROWS]; MAX_REGIONS];
            for (i, &b) in batch.iter().enumerate() {
                for r in [0, 3, 5] {
                    initial[r][i] = a;
                }
                for r in [1, 4] {
                    initial[r][i] = b;
                }
            }
            let (out, ..) = run_v1_silicon_and_verify_parity(
                "wide-grid",
                &ops,
                3,
                false,
                0,
                &initial,
                batch.len(),
                9999,
            )?;
            for (i, &b) in batch.iter().enumerate() {
                let product = total_q16_mul_wide(a, b);
                if product != ((a as i128 * b as i128).div_euclid(65536)) as i64
                    || [out[2][i], out[3][i], out[4][i]] != [product; 3]
                    || out[5][i] != total_q16_mul_wide(a, a)
                {
                    return Err(format!("wide multiply/alias failed for ({a},{b})"));
                }
            }
        }
    }
    let mut initial = [[0; MAX_PUB_ROWS]; MAX_REGIONS];
    initial[0][0] = i64::MAX;
    initial[1][0] = -32768;
    let chain = [mul(2, 0, 1); 14];
    let (out, _, _, count, _) =
        run_v1_silicon_and_verify_parity("wide-13", &chain[..13], 3, false, 0, &initial, 1, 0)?;
    if count != 497
        || out[2][0] != total_q16_mul_wide(i64::MAX, -32768)
        || !matches!(emit_v1_ring3(&chain, 3, false, 0), Err(EmitV1Err::ProgramTooLarge))
    {
        return Err("expected 13 wide products (497 instructions) accepted and 14 (535) rejected".into());
    }
    Ok(())
}

fn source(src: &str) -> Result<(crate::ast::ProgramAst, CompiledSourceBeatV1), String> {
    let ast = crate::parser::parse(src).map_err(|d| d.render("v1-9", src))?;
    let p = compile_source_beat_v1(&ast, None).map_err(|d| d.render("v1-9", src))?;
    let mut lo = 0;
    for c in &p.chunks {
        let hi = c.range.end;
        if c.range.start != lo
            || hi <= lo
            || hi - lo > MAX_V1_EMIT_OPS
            || matches!(p.whole_ops[hi - 1], OpV1::SetConst { .. })
            || matches!(p.whole_ops[lo], OpV1::Fill { .. })
            || c.emitted.len() > block_emit_v1::MAX_V1_EMIT_BYTES
            || c.emitted.insn_count() > validator::MAX_BLOCK_INSNS
            || c.emitted.has_scalar_export() != (hi == p.whole_ops.len() && p.scalar_export.is_some())
        {
            return Err("invalid chunk boundary, budget or scalar flag".into());
        }
        lo = hi;
    }
    if lo != p.whole_ops.len() {
        return Err("missing operations".into());
    }
    let contract = crate::lower_v1::contract_for(&p.cols, p.ro_input_mask, p.scalar_export.is_some(), 8);
    let _ = crate::rung3::compare("source", &p.whole_ops, &p.whole_ops, &[], &contract);
    Ok((ast, p))
}

fn test_canonical_source() -> Result<(), String> {
    let (ast, p) = source(include_str!("../examples/sourcebeat_canonical.block"))?;
    if p.ro_input_mask != 1
        || p.scalar_export.as_deref() != Some("count")
        || !ast.dump().contains("export count = count_rows")
    {
        return Err("canonical input layout or export lost".into());
    }
    let mut runner = Runner::new(&ast, &p)?;
    let mut initial = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    initial[0][0] = 3;
    let host = publisher(initial, 1, 3, 0)?;
    for expected in [(7, 3, 7, 1), (7, 7, 7, 0)] {
        let s = run_v1_chunks_silicon_and_verify_parity(&mut runner, &host, false)?;
        if (s.cols[0][0], s.cols[1][0], s.cols[2][0], s.scalar_export) != expected {
            return Err(format!("canonical expected {expected:?}"));
        }
    }
    let empty = publisher(initial, 0, 3, 9999)?;
    if run_v1_chunks_silicon_and_verify_parity(&mut runner, &empty, false)?.scalar_export != 0 {
        return Err("empty count retained old scalar".into());
    }
    Ok(())
}

// The reader holds a real lease while the writer dispatches without the
// mutex. Both channel ends are dropped on failure so neither side can hang.
fn with_reader<T>(host: &Publisher, write: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    let before = active(host)?;
    std::thread::scope(|scope| {
        let (ready, wait_ready) = std::sync::mpsc::channel();
        let (release, wait_release) = std::sync::mpsc::channel();
        let reader = scope.spawn(move || -> Result<(), String> {
            let pin = locked(host, |s| s.pin_active_reader().map_err(|_| "pin failed".into()))?;
            ready.send(()).map_err(|_| "reader handshake failed")?;
            wait_release.recv().map_err(|_| "writer stopped")?;
            locked(host, |s| {
                let snapshot = s.read_pinned(&pin);
                s.unpin_reader(pin).map_err(|_| "unpin failed")?;
                if snapshot != Some(before) {
                    return Err("reader saw a changed snapshot".into());
                }
                Ok(())
            })
        });
        wait_ready.recv().map_err(|_| "reader stopped")?;
        let result = write();
        let protected = locked(host, |s| {
            if s.recycle_retired_slot(before.slot) != Err(PubErr::SlotInUseOrPinned) {
                return Err("publisher recycled a pinned slot".into());
            }
            Ok(())
        });
        release.send(()).map_err(|_| "reader stopped")?;
        reader.join().map_err(|_| "reader panicked")??;
        protected?;
        let value = result?;
        locked(host, |s| {
            s.recycle_retired_slot(before.slot).map_err(|_| "could not recycle retired slot".into())
        })?;
        Ok(value)
    })
}

fn orbit_beat(runner: &mut Runner<'_>, host: &Publisher) -> Result<SnapView, String> {
    let base = active(host)?;
    let col = |i: usize| &base.cols[i][..base.nrows];
    let (x, y, vx, vy, count) = ref_blackhole_orbit_beat(col(0), col(1), col(2), col(3));
    let view = run_v1_chunks_silicon_and_verify_parity(runner, host, false)?;
    for (i, expected) in [x, y, vx, vy].iter().enumerate() {
        if view.cols[i][..base.nrows] != expected[..] {
            return Err(format!("orbit reference mismatch for column {i} at beat {}", view.version));
        }
    }
    if view.scalar_export != count {
        return Err(format!("orbit expected {count} inside"));
    }
    Ok(view)
}

fn test_orbit_source() -> Result<(), String> {
    let (ast, p) = source(include_str!("../examples/blackhole_q16_count.block"))?;
    let again = compile_source_beat_v1(&ast, Some("orbit_step")).map_err(|d| d.message)?;
    let sizes: Vec<_> = p.chunks.iter()
        .map(|c| (c.range.len(), c.emitted.len(), c.emitted.insn_count()))
        .collect();
    if sizes != [(5, 560, 100), (31, 1821, 338), (31, 2240, 415)] {
        return Err(format!("orbit chunk ops/bytes/instructions changed: {sizes:?}"));
    }
    if p.program_digest != again.program_digest
        || p.scalar_export.as_deref() != Some("inside_horizon")
    {
        return Err("orbit chunking, digest or export mismatch".into());
    }
    let last = &p.chunks.last().ok_or("missing final chunk")?.emitted;
    let xy = (1u16 << p.cols[0].out_region) | (1u16 << p.cols[1].out_region);
    if last.writes_mask() & xy != xy || !last.has_scalar_export() {
        return Err("interruption must precede both position writes and count".into());
    }
    let mut runner = Runner::new(&ast, &p)?;
    let mut bodies: Table = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    bodies[0] = [16384, 65536, -65536, 131072, -131072, 196608, -1, 49152];
    bodies[1] = [0, 0, 32768, 0, 65536, 65536, 32768, 0];
    bodies[2] = [16384, 0, 16384, -8192, 12288, -4096, 9999, -131072];
    bodies[3] = [-16384, 49152, -32768, 32768, -24576, 16384, -9999, 0];
    let host = publisher(bodies, 8, 4, 9999)?;
    let first = with_reader(&host, || orbit_beat(&mut runner, &host))?;
    if first.cols[0][7] != 14848 || first.scalar_export != 3 {
        return Err("plunger was not counted at beat end".into());
    }
    for _ in 1..8 {
        with_reader(&host, || orbit_beat(&mut runner, &host))?;
    }

    let mut target: Table = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    target[0][..6].copy_from_slice(&[32768, 80265, 98304, 1, 1i64 << 32, 65536]);
    target[1][..6].copy_from_slice(&[32768, 0, 98304, 65536, 0, 0]);
    target[2][5] = -122880;
    target[3][5] = 131072;
    let t = orbit_beat(&mut runner, &publisher(target, 6, 4, 9999)?)?;
    if t.cols[2][..4] != [-4096, -5017, -1536, -1]
        || t.cols[0][4] != (1i64 << 32) - (1i64 << 24)
        || (t.cols[0][5], t.cols[1][5], t.scalar_export) != (32768, 32768, 1)
    {
        return Err("threshold, negative floor or 2^32 product failed".into());
    }
    orbit_beat(&mut runner, &publisher(target, 0, 4, 9999)?)?;

    let retry = publisher(bodies, 8, 4, 9999)?;
    let actual = with_reader(&retry, || {
        let frozen = active(&retry)?;
        let withheld = run_v1_chunks_silicon_and_verify_parity(&mut runner, &retry, true)?;
        if withheld != frozen {
            return Err("prefix changed frozen inputs".into());
        }
        orbit_beat(&mut runner, &retry)
    })?;
    if actual != first || actual.cursor != 1 || actual.version != 1 {
        return Err("retry differs from uninterrupted baseline".into());
    }
    Ok(())
}

fn test_source_diagnostics() -> Result<(), String> {
    let table = "table t { a: i64, b: i64, q: q16 }";
    let blocks = "block set for each r in t { write r.a r.a = 7 }
                  block copy for each r in t { read r.a write r.b r.b = r.a }";
    for (body, expected) in [
        ("run set run set", "E0228"),
        ("run copy run set", "E0225"),
        ("export s = sum_rows(for each r in t { r.a }) export x = 1", "E0103"),
        ("export s = sum_rows(for each r in t { r.a }) run set", "E0102"),
        ("export s = sum_rows(for each r in t { r.a }) set;", "E0102"),
        ("export s = unknown(for each r in t { r.a })", "E0102"),
        ("export s = sum_rows(for each r in wrong { r.a })", "E0222"),
        ("export s = sum_rows(for each r in t { r.missing })", "E0207"),
        ("export s = sum_rows(for each r in t { x.q })", "E0224"),
        ("export s = sum_rows(for each r in t { missing })", "E0213"),
        ("export s = sum_rows(for each r in t { let v = 1 let v = 2 v })", "E0210"),
        ("export s = sum_rows(for each r in t { r.q + r.a })", "E0229"),
        ("export s = sum_rows(for each r in t { smin(r.q, r.a) })", "E0229"),
        ("export s = sum_rows(for each r in t { r.a << 64 })", "E0216"),
        ("export s = sum_rows(for each r in t { r.a << 2 })", "E0402"),
        ("export s = sum_rows(for each r in t { r.a >> 2 })", "E0402"),
        ("export s = sum_rows(for each r in t { r.a >>> 2 })", "E0402"),
        ("export s = sum_rows(for each r in t { let unused = r.a << 1; r.a })", "E0402"),
        ("export s = sum_rows(for each r in t { select(1, 1, 2.0) })", "E0229"),
    ] {
        let src = format!("{table} {blocks} beat demo {{ {body} }}");
        let err = crate::parser::parse(&src).and_then(|a| compile_source_beat_v1(&a, None)).err();
        if err.as_ref().map(|e| e.code) != Some(expected) {
            return Err(format!("{body}: expected {expected}, got {err:?}"));
        }
    }
    for (decl, code) in [
        ("block b for each r in t domain 0 { read r.a write r.b r.b = r.a }", "E0406"),
        ("block b for each r in t domain 1 { read r.a write r.b r.b = r.a }", "E0406"),
        ("block b for each r in t { update r.b let unused = ~shl(r.b, 1); r.b = r.b }", "E0402"),
        ("block b for each r in t { update r.b r.b = smax(r.b, sar(r.b, 1)) }", "E0402"),
        ("block b for each r in t budget <= 1 { read r.a write r.b r.b = r.a + 1 }", "E0407"),
        ("block b for each r in t { write r.b r.b = r.a }", "E0215"),
        ("block b for each r in u { write r.b r.b = 1 }", "E0222"),
        ("block b(in a) -> (out b) { a }", "E0230"),
    ] {
        let src = format!("{table} {blocks} {decl} beat demo {{ run set run b }}");
        let err = crate::parser::parse(&src).and_then(|a| compile_source_beat_v1(&a, None)).err();
        if err.as_ref().map(|e| e.code) != Some(code) {
            return Err(format!("{decl}: expected {code}, got {err:?}"));
        }
    }
    let ast = crate::parser::parse(include_str!("../examples/sourcebeat_canonical.block"))
        .map_err(|d| d.message)?;
    let legacy = crate::resolve::resolve_program(&ast, Default::default()).map_err(|d| d.message)?;
    let err = crate::lower::lower_program(&legacy, Default::default()).err();
    if !err.is_some_and(|e| e.code == "E0304" && e.message.contains("run-v1")) {
        return Err("legacy lowerer dropped a scalar export".into());
    }
    Ok(())
}

fn test_source_shift_validation() -> Result<(), String> {
    // Compilation is independent of the row count. Separately exercise the
    // eager AST oracle with zero rows and with a negative operand.
    for (op, shifted) in [("shl", -16i64), ("shr", i64::MAX - 3), ("sar", -4)] {
        for (body, value) in [
            (format!("let unused = {op}(r.x, 1); r.x"), -8),
            (format!("{op}(r.x, 1)"), shifted),
        ] {
            let src = format!("table t {{ x: i64 }} beat go {{
                export s = sum_rows(for each r in t {{ {body} }}) }}");
            let ast = crate::parser::parse(&src).map_err(|d| d.message)?;
            for rows in [0, 1] {
                let input = std::collections::HashMap::from([("x".to_string(), vec![-8; rows])]);
                let view = ast.eval_beat_v1_table("go", &input, rows)?;
                let expected = if rows == 0 { 0 } else { value };
                if view.scalar_export != Some(("s".to_string(), expected)) {
                    return Err(format!("wrong AST result for {body} at {rows} rows"));
                }
                if !compile_source_beat_v1(&ast, None).is_err_and(|d| d.code == "E0402") {
                    return Err(format!("expected E0402 for {body} at {rows} rows"));
                }
            }
        }
    }
    println!("    Dead and live shl/shr/sar rejected with E0402, AST checked at 0 and 1 rows");
    Ok(())
}

fn test_source_q16_clamps() -> Result<(), String> {
    let program = |expr: &str| format!(
        "table t {{ x: q16 }} block b for each r in t {{
            update r.x r.x = {expr}
        }} beat go {{ run b }}"
    );
    for name in ["clamp", "sclamp"] {
        for args in ["0, 1, 2.0", "0, 2.0, 1", "1, 0, 2.0", "1, 2.0, 0", "2.0, 0, 1", "2.0, 1, 0"] {
            let expr = format!("{name}({args})");
            let ast = crate::parser::parse(&program(&expr)).map_err(|d| d.message)?;
            if !compile_source_beat_v1(&ast, None).is_err_and(|d| d.code == "E0229") {
                return Err(format!("expected E0229 for {expr}"));
            }
        }
        // The select predicate is a boolean. Only its two values must agree.
        let (ast, p) = source(&program(&format!(
            "select(r.x < 0.0, {name}(0, 0.0, 2.0), {name}(r.x, 0, 2.0))"
        )))?;
        let mut input: Table = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
        input[0][..3].copy_from_slice(&[-65536, 98304, 196608]);
        let host = publisher(input, 3, 1, 0)?;
        let view = run_v1_chunks_silicon_and_verify_parity(&mut Runner::new(&ast, &p)?, &host, false)?;
        if view.cols[0][..3] != [0, 98304, 131072] {
            return Err(format!("incorrect Q16 {name} with literal zero"));
        }
    }
    println!("    12 mixed clamp/sclamp cases rejected with E0229, valid Q16 zeros matched on silicon");
    Ok(())
}

fn test_source_builtins() -> Result<(), String> {
    let src = "table t { x: i64, y: u64, z: i64 }
        block calc for each r in t {
            read r.x read r.y write r.z
            let a = min(r.y, 5) ^ max(r.y, 6)
            let b = smin(r.x, -1) + smax(r.x, 1)
            let c = sclamp(abs(r.x), 1, 10) + clamp(r.y, 0, 9)
            let d = (r.y > 5) & (r.y >= 6) & (r.y != 0)
            r.z = select(d, ~a | b, c)
        }
        beat go { run calc export sum = sum_rows(for each r in t {
            let v = r.z - prev(r.z); if r.x <= 0 { v } else { -v };
        }); }";
    let (ast, p) = source(src)?;
    let mut runner = Runner::new(&ast, &p)?;
    let mut input = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    input[0][..3].copy_from_slice(&[-8, 0, 10]);
    input[1][..3].copy_from_slice(&[1, -1, 4]);
    input[2][..3].copy_from_slice(&[6, 4, 3]);
    let view = run_v1_chunks_silicon_and_verify_parity(&mut runner, &publisher(input, 3, 3, 9999)?, false)?;
    if view.cols[2][..3] != [9, 5, 14] || view.scalar_export != -7 {
        return Err("signed/unsigned selection or previous sum mismatch".into());
    }
    if runner.attempt(&publisher(input, 0, 3, 9999)?, false)?.1.scalar_export != 0 {
        return Err("empty sum retained prior scalar".into());
    }
    let (ast, p) = source(
        "table t { a: i64 } beat go {
        export n = count_rows(for each r in t { r.a }) }",
    )?;
    if Runner::new(&ast, &p)?.attempt(&publisher(input, 3, 1, 9999)?, false)?.1.scalar_export != 2 {
        return Err("nonzero count normalization failed".into());
    }
    Ok(())
}

fn test_source_q16_modes() -> Result<(), String> {
    let mut input: Table = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    let (ast, p) = source(
        "const S = 65536.0 * 65536.0
        table t { x: q16 } block square for each r in t {
            update r.x r.x = q16_mul(r.x,r.x) + S
        } beat go { run square }",
    )?;
    input[0][0] = 1i64 << 32;
    let s = Runner::new(&ast, &p)?.attempt(&publisher(input, 1, 1, 42)?, false)?.1;
    if s.cols[0][0] != 1i64 << 49 || s.scalar_export != 42 {
        return Err("wide constant/explicit product or carried scalar mismatch".into());
    }
    if !crate::resolve::resolve_program(&ast, Default::default())
        .is_err_and(|d| d.code == "E0232" && d.message.contains("run-v1"))
    {
        return Err("legacy constant folding silently lost a wide Q16 product".into());
    }

    // Products 2^64 and 2^80 distinguish a disagreement in bits 63..79
    // from an overflow where both shifted results truncate to zero.
    let (ast, p) = source(
        "table t { x: q16 export } block square for each r in t {
             update r.x r.x = q16_mul(r.x, r.x)
         } beat go { run square }",
    )?;
    input[0][..2].copy_from_slice(&[1i64 << 32, 1i64 << 40]);
    let wide = Runner::new(&ast, &p)?.attempt(&publisher(input, 2, 1, 0)?, false)?.1;
    let legacy = crate::resolve::resolve_program(&ast, Default::default()).map_err(|d| d.message)?;
    let lowered = crate::lower::lower_program(&legacy, Default::default()).map_err(|d| d.message)?;
    let mut hw = crate::GuardedTable::new_zeroed();
    hw.cols[0][..2].copy_from_slice(&[1u64 << 32, 1u64 << 40]);
    let mut reference = hw.to_verified_table(2);
    for step in lowered.steps_for_beat(0) {
        let _ = block_ir::interp_block(&step.ir, &mut reference);
    }
    for step in crate::lower::compile_beat(&lowered, &lowered.beats[0], true, true)? {
        crate::ExecBlock::from_emitted(&step.emitted)?.call(&mut hw.cols, 2);
        hw.check_guards()?;
    }
    if wide.cols[0][..2] != [1i64 << 48, 0] || hw.cols[0][..2] != [0, 0]
        || (0..2).any(|i| reference.get(0, i) != Some(0))
    {
        return Err("runtime Q16 narrow/wide boundary changed".into());
    }
    println!("    Q16 constant 2^49 vs E0232, runtime wide [2^48, 0], narrow [0, 0]");
    Ok(())
}

fn test_chunk_limits_and_regions() -> Result<(), String> {
    // Only the instruction budget forces this split. There are 14 maps and
    // 3054 bytes before splitting, but 535 instructions including the frame.
    let powers = |base: &str| {
        let read = if base == "y" { "read r.y" } else { "" };
        format!(
            "table t {{ x: q16 y: q16 }}
        block power for each r in t {{ {read} update r.x r.x = (r.{base} * r.x) {} }}
        beat go {{ run power }}",
            " * r.x".repeat(13)
        )
    };
    let (ast, p) = source(&powers("x"))?;
    if p.chunks.len() != 2 || p.chunks[1].emitted.insn_count() != 497 || p.chunks[0].range != (0..1) {
        return Err("instruction-limited split did not pack 13 products".into());
    }
    let mut input = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    input[0][0] = -65536;
    let view = Runner::new(&ast, &p)?.attempt(&publisher(input, 1, 2, 0)?, false)?.1;
    if view.cols[0][0] != -65536 {
        return Err("scratch value lost between chunks".into());
    }
    // The final chunk stays identical. A digest of just that chunk would miss this edit.
    let (_, edited) = source(&powers("y"))?;
    if p.program_digest == edited.program_digest
        || !p.chunks[1].emitted.sha256().eq_digest(&edited.chunks[1].emitted.sha256())
    {
        return Err("digest did not distinguish a prefix-only edit".into());
    }

    let mut src = String::from("table t { a: i64 b: i64 c: i64 d: i64 e: i64 f: i64 g: i64 h: i64 }");
    let mut steps = String::new();
    for c in 'a'..='h' {
        src.push_str(&format!(" block flip_{c} for each r in t {{ update r.{c} r.{c} = ~r.{c} }}"));
        steps.push_str(&format!(" run flip_{c}"));
    }
    src.push_str(&format!(" beat go {{ {steps} }}"));
    let (ast, p) = source(&src)?;
    let v = Runner::new(&ast, &p)?.attempt(&publisher(input, 1, 8, 0)?, false)?.1;
    for (i, c) in p.cols.iter().enumerate() {
        if c.ro_region != Some(i as u8) || c.out_region != (i + 8) as u8 || v.cols[i][0] != !input[i][0] {
            return Err("eight-column region layout mismatch".into());
        }
    }
    let overflow = src.replace("~r.a", "r.a + 1");
    let ast = crate::parser::parse(&overflow).map_err(|d| d.message)?;
    if !compile_source_beat_v1(&ast, None).is_err_and(|e| e.code == "E0401") {
        return Err("exhausted scratch pool must not overwrite an input or output".into());
    }
    Ok(())
}

fn test_source_scratch_lifetimes() -> Result<(), String> {
    // Extend both force calculations to five thresholds and a fallback.
    // One row per branch, with y and the initial velocity zero.
    let ladder = include_str!("../examples/blackhole_q16_count.block").replace(
        "if r2 < NEAR_R2 {",
        "if r2 < 0.625 { 1.0 } else if r2 < 0.875 { 0.5 }
         else if r2 < 1.125 { 0.25 } else if r2 < NEAR_R2 {",
    );
    let (ast, p) = source(&ladder)?;
    let mut input: Table = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    input[0][..6].copy_from_slice(&[49152, 57344, 65536, 73728, 98304, 196608]);
    let view = Runner::new(&ast, &p)?.attempt(&publisher(input, 6, 4, 0)?, false)?.1;
    if view.cols[2][..6] != [-49152, -28672, -16384, -9216, -6144, -3072] {
        return Err("five-band gravity ladder selected the wrong force".into());
    }

    input[0][0] = 5;
    for chained in [false, true] {
        let mut src = String::from("table t { x: i64 y: i64 }
            block b for each r in t { read r.x write r.y ");
        for i in 0..15 {
            let arg = if chained && i > 0 { format!("d{}", i - 1) } else { "r.x".to_string() };
            src.push_str(&format!("let d{i} = {arg} + 1 "));
        }
        src.push_str("r.y = r.x + 1 } beat go { run b }");
        let (ast, p) = source(&src)?;
        let view = Runner::new(&ast, &p)?.attempt(&publisher(input, 1, 2, 0)?, false)?.1;
        if p.whole_ops.len() != 3 || view.cols[1][0] != 6 {
            return Err("dead lets affected emitted work or the live result".into());
        }
    }

    // All generated assignment lets are live, but only until the next assignment.
    let chain = format!("table t {{ x: i64 }}
        block inc for each r in t {{ update r.x {} }} beat go {{ run inc }}",
        "r.x = r.x + 1 ".repeat(15));
    let (ast, p) = source(&chain)?;
    let view = Runner::new(&ast, &p)?.attempt(&publisher(input, 1, 1, 0)?, false)?.1;
    if view.cols[0][0] != 20 {
        return Err("assignment chain lost a live intermediate".into());
    }
    println!("    Five-band orbit, 15 dead lets, dead chain and 15 live assignments passed");
    Ok(())
}

fn check_ro_trap(mode: &str) -> Result<(), String> {
    use std::os::windows::process::CommandExt;
    let mut child = std::process::Command::new(std::env::current_exe().map_err(|e| e.to_string())?)
        .args(["__test-ro-trap", mode])
        .creation_flags(0x0800_0000) // CREATE_NO_WINDOW
        .spawn()
        .map_err(|e| e.to_string())?;
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        let reason = match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(5));
                continue;
            }
            Ok(None) => "timed out after 5 seconds".to_string(),
            Err(e) => e.to_string(),
        };
        child.kill().map_err(|e| format!("RO probe {mode} {reason}, kill failed: {e}"))?;
        child.wait().map_err(|e| e.to_string())?;
        return Err(format!("RO probe {mode} {reason}"));
    };
    if status.code() != Some(0x524f_0001) {
        return Err(format!("RO probe {mode} expected VEH sentinel 0x524F_0001, got {status}"));
    }
    println!("    PAGE_READONLY {mode} verified exact write fault, VEH exit 0x524F_0001");
    Ok(())
}

fn test_source_negative_controls() -> Result<(), String> {
    check_ro_trap("fresh")?;
    check_ro_trap("refreshed")?;

    // Change only the IR oracle, leaving both the original emitted code and
    // the AST intact. Signed -1 < 7 is true, unsigned MAX < 7 is false.
    let (ast, mut p) = source(include_str!("../examples/sourcebeat_canonical.block"))?;
    let op = p.whole_ops.iter_mut().find_map(|ir| match ir {
        OpV1::MapBin { op, .. } if matches!(*op, BinOpV1::LtS) => Some(op),
        _ => None,
    }).ok_or("canonical signed comparison missing")?;
    *op = BinOpV1::LtU;
    let mut input: Table = [[0; MAX_PUB_ROWS]; MAX_PUB_COLS];
    input[0][0] = -1;
    let host = publisher(input, 1, 3, 9999)?;
    let before = active(&host)?;
    let err = Runner::new(&ast, &p)?.attempt(&host, false).err().ok_or("planted IR fault escaped")?;
    if !err.contains("IR/silicon mismatch") || active(&host)? != before
        || locked(&host, |s| Ok(s.has_active_attempt()))?
    {
        return Err(format!("IR fault failed to withhold publication or release the attempt: {err}"));
    }
    let clean = compile_source_beat_v1(&ast, None).map_err(|d| d.message)?;
    // Change only the AST. The clean IR and its emitted bytes still agree on x = 7.
    let mut changed = ast.clone();
    let write = changed.items.iter_mut().find_map(|item| match item {
        crate::ast::TopItem::Block(b) if b.name == "write_x" => Some(b),
        _ => None,
    }).ok_or("canonical writer missing")?;
    write.ret_expr.kind = crate::ast::ExprKind::IntLit(8);
    let err = Runner::new(&changed, &clean)?.attempt(&host, false).err().ok_or("planted AST fault escaped")?;
    // Runner propagates the original mismatch only after checking WithheldInterrupted.
    if err != "AST/IR/silicon mismatch in column x" || active(&host)? != before
        || locked(&host, |s| Ok(s.has_active_attempt()))?
    {
        return Err(format!("AST fault failed to withhold publication or release the attempt: {err}"));
    }
    let view = run_v1_chunks_silicon_and_verify_parity(&mut Runner::new(&ast, &clean)?, &host, false)?;
    if view.scalar_export != 1 {
        return Err("retry after withheld faults gave an incorrect count".into());
    }
    println!("    IR and AST mismatches both withheld, unchanged snapshot, retry published once");
    Ok(())
}

fn test_step8a_q16_silicon_sourcebeat_and_blackhole_e2e() -> Result<(), String> {
    test_wide_silicon_grid()?;
    test_canonical_source()?;
    test_orbit_source()?;
    test_source_diagnostics()?;
    test_source_shift_validation()?;
    test_source_q16_clamps()?;
    test_source_builtins()?;
    test_source_q16_modes()?;
    test_chunk_limits_and_regions()?;
    test_source_scratch_lifetimes()?;
    test_source_negative_controls()?;
    println!("  [PASS] v1-9. 225 wide Q16 pairs + aliases, 497/535 instruction boundary, canonical, 8x8 orbit + 6 thresholds + empty, pinned interruption/retry, builtins and diagnostics.");
    Ok(())
}

pub fn controls(base: &CompiledSourceBeatV1, opt: &CompiledSourceBeatV1,
    mut negative: impl FnMut(&str, &[OpV1], &[OpV1], &block_rewrite_v1::RwContract)) -> Result<(), String> {
    use crate::lower_v1::{contract_for, regions};
    use block_ir_v1::{BinOpV1 as B, OpV1 as O, UnOpV1 as U};
    use block_rewrite_v1::{RwContract, RwErr as E, RwHint, RwHintKind};
    let mut check = |label: &str, p: &[O], q: &[O], hints: &[RwHint], c: &RwContract| {
        let verdict = crate::rung3::compare(label, p, q, hints, c);
        if verdict.is_err() { negative(label, p, q, c); }
        verdict
    };
    let mut c = RwContract {
        regions: regions(4),
        mem_len: 64,
        nrows: 4,
        ro_input_mask: 0,
        obs_mask: 4,
        has_obs_reg: false,
        obs_reg: 31,
    };
    let copy = |dst, src| O::MapUn {
        dst,
        src,
        op: U::Copy,
    };
    let add = |a, b| O::MapBin {
        dst: 2,
        a,
        b,
        op: B::Add,
    };
    let mul = |dst, a, b| O::MapBin {
        dst,
        a,
        b,
        op: B::Q16MulWide,
    };
    let neg = |dst, src| O::MapUn { dst, src, op: U::Neg };
    let hint = [RwHint {
        kind: RwHintKind::CopyFoldBin,
        orig_idx: 0,
        opt_idx: 0,
    }];
    // Exact one-row witness_contract(), bad() and folded() from the proof.
    let witness = RwContract {
        regions: regions(1), mem_len: 16, nrows: 1, ro_input_mask: 1,
        obs_mask: 4, has_obs_reg: false, obs_reg: 0,
    };
    let mismatch = Err(E::ObsRegionMismatch(2));
    if check("witness", &[copy(2, 0), add(2, 2)], &[add(0, 2)], &[], &witness) != mismatch
        || block_rewrite_v1::witness_copy_add().is_err()
    {
        return Err("concrete rejection or acceptance witness disagrees with Verus".into());
    }
    // Both halves allocate every possible node. All registers are private.
    let constants: Vec<_> = (0..256).map(|val| O::SetConst { dst: 0, val }).collect();
    if check("capacity", &constants[..128], &constants[128..], &[], &witness).is_err() {
        return Err("48 input slots plus 256 distinct constants must fit".into());
    }
    if check("N1", &[copy(2, 0), add(2, 2)], &[add(0, 2)], &hint, &c) != mismatch
        || check("alias-self", &[copy(2, 2), add(2, 1)], &[add(2, 1)], &hint, &c).is_err()
        || check("alias-double", &[copy(2, 0), add(2, 0)], &[add(0, 0)], &hint, &c).is_err()
    {
        return Err("N1 copy alias or positive twins".into());
    }
    if check("N2",
        &[copy(2, 0), copy(0, 3), add(2, 1)],
        &[copy(0, 3), add(0, 1)],
        &hint,
        &c,
    ) != mismatch
    {
        return Err("N2 clobbered source".into());
    }
    let orbit = contract_for(&base.cols, base.ro_input_mask, true, 8);
    let mut wrong = base.whole_ops.clone();
    for op in &mut wrong[60..] {
        if let O::MapBin {
            op: B::Q16MulWide,
            a,
            b,
            ..
        } = op
        {
            if *a == *b && matches!(*a, 4 | 5) {
                *a -= 4;
                *b -= 4;
            }
        }
    }
    if check("N3", &base.whole_ops, &wrong, &hint, &orbit) != Err(E::ObsRegMismatch) {
        return Err("N3 post-update radius reused the pre-update inputs".into());
    }
    let fill = |dst, val| [O::SetConst { dst: 0, val }, O::Fill { dst, val_reg: 0 }];
    let abc = [fill(0, 256), fill(1, 128), fill(3, 131072)].concat();
    let tail = |p: &[O], q: &[O]| [p, q].concat();
    if check("N4",
        &tail(&abc, &[mul(2, 0, 1), mul(2, 2, 3)]),
        &tail(&abc, &[mul(2, 1, 3), mul(2, 0, 2)]),
        &[],
        &c,
    ) != mismatch
    {
        return Err("N4 wide multiplication reassociated".into());
    }
    let xy = [fill(0, 1), fill(1, 32768)].concat();
    if check("N5",
        &tail(&xy, &[neg(2, 0), mul(2, 2, 1)]),
        &tail(&xy, &[mul(2, 0, 1), neg(2, 2)]),
        &[],
        &c,
    ) != mismatch
    {
        return Err("N5 negation crossed a rounding step".into());
    }
    if check("N6", &[copy(2, 0)], &[], &[], &c) != mismatch {
        return Err("N6 live output dropped".into());
    }
    c.regions[1].len = 2;
    if check("N7", &[copy(1, 0), copy(2, 1)], &[copy(2, 0)], &[], &c) != Err(E::BadContract) {
        return Err("N7 nonuniform zero padding".into());
    }
    c.regions = regions(4);
    if check("N8", &fill(2, 1), &fill(2, 1)[1..], &[], &c) != Err(E::RegLocality) {
        return Err("N8 Fill without adjacent initializer".into());
    }
    for (i, _) in opt.whole_ops.iter().enumerate() {
        let mut corrupt = opt.whole_ops.clone();
        corrupt.remove(i);
        if check(&format!("deletion-{i:02}"), &base.whole_ops, &corrupt, &hint, &orbit).is_ok() {
            return Err(format!("accepted missing live op {i}"));
        }
    }
    for (name, op) in [("ordered-sub", B::Sub), ("ordered-lts", B::LtS), ("ordered-ltu", B::LtU)] {
        let f = |a, b| O::MapBin { dst: 2, a, b, op };
        if check(name, &[f(0, 1)], &[f(1, 0)], &[], &c) != mismatch {
            return Err("commuted ordered operands".into());
        }
    }
    for v in [0, 65536] {
        for op in [mul(2, 0, 1), mul(2, 1, 0)] {
            let target = if v == 0 {
                fill(2, 0).to_vec()
            } else {
                vec![copy(2, 0)]
            };
            if check("identity", &tail(&fill(1, v), &[op]), &target, &[], &c).is_err() {
                return Err("Q16 identity/zero".into());
            }
        }
    }
    c.ro_input_mask = 1;
    if check("RO", &[], &[copy(0, 1)], &[], &c) != Err(E::RoWrite)
        || check("unsupported",
            &[O::MapBin {
                dst: 2,
                a: 0,
                b: 1,
                op: B::Shl,
            }],
            &[],
            &[],
            &c,
        ) != Err(E::UnsupportedOp)
    {
        return Err("RO or supported subset guard".into());
    }
    c.has_obs_reg = true;
    if check("empty", &[], &[], &[], &c).is_err()
        || check("locality",
            &[],
            &[O::SetConst { dst: 31, val: 2 }, O::SetConst { dst: 31, val: 2 }],
            &[],
            &c,
        ) != Err(E::RegLocality)
    {
        return Err("empty or repeated scalar export".into());
    }
    println!(
        "    N1-N8 rejected (N7 layout guard), positive twins accepted, {} live deletions rejected",
        opt.whole_ops.len()
    );
    Ok(())
}

fn algebra_tests() -> Result<(), String> {
    use block_algebra_v1::{
        analyze_clamped_z as analyze, eval_countdown_closed as closed, summarize_clamped_z as summary,
    };
    let replay = |s: &[i32], mut x: i64, h: i64| {
        let mut hit = false;
        for &d in s {
            x = (x + d as i64).clamp(0, h);
            hit |= x == 0;
        }
        (x, hit)
    };
    let mut streams = vec![vec![]];
    for len in 0..3 {
        let last = streams.clone();
        for mut s in last.into_iter().filter(|s| s.len() == len) {
            for d in -3..=3 {
                s.push(d);
                streams.push(s.clone());
                s.pop();
            }
        }
    }
    for h in 0..=6i64 {
        for a in &streams {
            let t = summary(a, h as u32);
            for x in 0..=h {
                if ((x + t.shift).clamp(t.lo, t.hi), x < t.z) != replay(a, x, h) {
                    return Err(format!("clamped summary {a:?} cap {h} at {x}"));
                }
            }
            for b in streams.iter().take(57) {
                let (mut value, mut hit, mut comm, mut erase) = (true, true, true, true);
                for x in 0..=h {
                    let (u, hu) = replay(a, x, h);
                    let (v, hv) = replay(b, x, h);
                    let (uv, huv) = replay(b, u, h);
                    let (vu, hvu) = replay(a, v, h);
                    value &= u == v;
                    hit &= hu == hv;
                    comm &= (uv, hu || huv) == (vu, hv || hvu);
                    erase &= u == replay(a, 0, h).0;
                }
                if analyze(a, b, h as u32) != (value, hit, comm, erase) {
                    return Err(format!("algebra comparison {a:?} {b:?} cap {h}"));
                }
            }
        }
    }
    // Cold transfer between two different event producers. Only a complete
    // action (including the zero threshold) may reuse the first producer's table.
    let mut actions = std::collections::BTreeMap::new();
    let action_key = |events: &[i32]| {
        let t = summary(events, 10);
        (t.cap, t.shift, t.lo, t.hi, t.z)
    };
    for (producer, consumer) in [(&[2, 3][..], &[5][..]), (&[4, 6][..], &[10][..])] {
        let table: Vec<_> = (0..=10).map(|x| replay(producer, x, 10)).collect();
        actions.insert(action_key(producer), table);
        let reused = actions.get(&action_key(consumer)).ok_or("clamped action miss")?;
        if (0..=10).any(|x| reused[x as usize] != replay(consumer, x, 10)) {
            return Err("clamped transfer disagrees with consumer".into());
        }
    }
    if actions.contains_key(&action_key(&[-10, 10])) {
        return Err("clamped transfer hid zero hit".into());
    }
    let single = summary(&[-3], 10);
    let x = 15i64;
    if replay(&[-3], x, 10).0 != 10
        || (x + single.shift).clamp(single.lo, single.hi) != 7
        || !matches!(analyze(&[-10, 10], &[10], 10), (true, false, _, true))
        || replay(&[-10, 10], 9, 10) != (10, true)
        || replay(&[10], 9, 10) != (10, false)
        || summary(&[], 10).z != 0
        || summary(&[0], 10).z != 1
        || summary(&[1], 0).z != 1
        || !matches!(analyze(&[2, 3], &[5], 10), (true, true, true, false))
    {
        return Err("clamped threshold, cross-stream action or input domain control".into());
    }
    for x in (-1..=20).chain([i64::MAX]) {
        for fuel in 0..=22 {
            let p = [
                OpV1::Repeat {
                    cond_reg: 3,
                    body_len: 1,
                    fuel,
                },
                OpV1::SetBinImm {
                    dst: 3,
                    a: 3,
                    op: block_ir_v1::BinOpV1::Sub,
                    imm: 1,
                },
            ];
            let mut regs = [17; 32];
            regs[3] = x;
            let mut mem = [23; 16];
            let r = block_ir_v1::exec_prog_v1(&p, &crate::lower_v1::regions(1), &mut mem, &mut regs);
            if !r.ok
                || mem != [23; 16]
                || regs.iter().enumerate().any(|(i, &v)| i != 3 && v != 17)
                || (x >= 0
                    && (closed(x, fuel, false) != Some((regs[3], r.fuel_exhausted))
                        || closed(x, fuel, true) != Some((regs[3], true))))
                || (x < 0
                    && (closed(x, fuel, false).is_some() || regs[3] != -1 - fuel as i64 || !r.fuel_exhausted))
            {
                return Err(format!("countdown x={x} fuel={fuel}"));
            }
        }
    }
    println!("    Clamped values and hits, all four decisions, guarded countdown and frame replay passed");
    Ok(())
}

fn four_way(
    ast: &crate::ast::ProgramAst,
    base: &CompiledSourceBeatV1,
    opt: &CompiledSourceBeatV1,
    input: Table,
    n: usize,
    beats: usize,
) -> Result<(), String> {
    let c = crate::lower_v1::contract_for(&base.cols, base.ro_input_mask, base.scalar_export.is_some(), n);
    crate::rung3::compare("four-way", &base.whole_ops, &opt.whole_ops, &[], &c)
        .map_err(|_| "actual shape rejected")?;
    let mut a = Runner::new(ast, base)?;
    let mut b = Runner::new(ast, opt)?;
    let left = publisher(input, n, base.cols.len(), -7)?;
    let right = publisher(input, n, base.cols.len(), -7)?;
    for i in 0..beats {
        // Both Runner calls check AST, every IR region, and live machine code.
        let old = active(&left)?.slot;
        let x = run_v1_chunks_silicon_and_verify_parity(&mut a, &left, false)?;
        let y = run_v1_chunks_silicon_and_verify_parity(&mut b, &right, false)?;
        if x.cols != y.cols || x.scalar_export != y.scalar_export {
            return Err(format!("four-way mismatch beat {i}"));
        }
        for host in [&left, &right] {
            locked(host, |s| {
                s.recycle_retired_slot(old).map_err(|_| "recycle failed".into())
            })?;
        }
    }
    Ok(())
}

fn pin(p: &CompiledSourceBeatV1, expected: &[(usize, usize, usize, usize, &str)]) -> Result<(), String> {
    if p.chunks.len() != expected.len() {
        return Err("chunk count".into());
    }
    for (chunk, &(lo, hi, bytes, insns, sha)) in p.chunks.iter().zip(expected) {
        let e = &chunk.emitted;
        let digest = e
            .sha256()
            .words
            .iter()
            .map(|x| format!("{x:08x}"))
            .collect::<String>();
        if chunk.range != (lo..hi) || e.len() != bytes || e.insn_count() != insns || sha != digest {
            return Err(format!("orbit code changed at {lo}..{hi}: {digest}"));
        }
    }
    Ok(())
}

fn transfer() -> Result<(), String> {
    use crate::lower_v1::compile_with_cache;
    let mut cache = crate::rewrite_v1::RewriteCacheSet::differential();
    let programs = [
        "table orchard { apples:i64 crates:i64 }
         block pack for each tree in orchard { read tree.apples write tree.crates
          tree.crates = (tree.apples + 3) * (tree.apples + 3) } beat harvest { run pack }",
        "table city { homes:i64 people:i64 }
         block census for each zone in city { read zone.people write zone.homes
          zone.homes = (zone.people + 17) * (zone.people + 17) } beat measure { run census }",
    ];
    for (i, src) in programs.iter().enumerate() {
        let (ast, base) = source(src)?;
        let opt = compile_with_cache(&ast, None, Some(&mut cache)).map_err(|d| d.message)?;
        if cache.exact_hits != 0
            || cache.pattern_hits != i
            || cache.rejected != 0
            || opt.whole_ops.len() >= base.whole_ops.len()
        {
            return Err(format!(
                "cross-app transfer {i} hit={} saved={}",
                cache.pattern_hits,
                base.whole_ops.len() as i64 - opt.whole_ops.len() as i64
            ));
        }
        let mut input = [[0; 8]; 8];
        input[1 - i] = [1, 2, 3, 4, 5, 6, i64::MIN, i64::MAX];
        input[i] = [-11, -12, -13, -14, -15, -16, -17, -18];
        four_way(&ast, &base, &opt, input, 8, 1)?;
    }
    // An aliasing change alters the alpha key and cannot license a stale operand.
    crate::rewrite_v1::hostile_transfer()?;
    println!("    Distinct sources A -> B: cold pattern hit, no exact hit, saved ops and four-way parity");
    Ok(())
}

pub fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

pub fn generated(index: usize, rng: &mut u64) -> (String, Option<usize>) {
    let k = splitmix(rng) % 5000 + 1;
    let family = index % 16;
    if family == 0 {
        let n = [31, 32, 33, 63, 64, 65][(index / 16) % 6];
        let mut expr = "r.x".to_owned();
        for _ in 0..n {
            expr.push_str([" + r.x", " - r.x", " ^ r.x"][splitmix(rng) as usize % 3]);
        }
        return (format!("table t {{ x:i64 }} block chain for each r in t {{ update r.x r.x = {expr} }} beat go {{ run chain }}"),Some(n));
    }
    if family == 1 {
        let slots = 14 + (index / 16) % 3;
        let mut src = "table t { a:i64 b:i64 c:i64 d:i64 e:i64 f:i64 g:i64 h:i64 }".to_string();
        let mut steps = String::new();
        for col in ('a'..='h').take(slots - 8) {
            let op = if splitmix(rng) % 2 == 0 { "~" } else { "-" };
            src += &format!(" block f_{col} for each r in t {{ update r.{col} r.{col} = {op}r.{col} }}");
            steps += &format!(" run f_{col}");
        }
        return (format!("{src} beat go {{ {steps} }}"), None);
    }
    if family == 2 {
        let ladder = include_str!("../examples/blackhole_q16_count.block").replace(
            "if r2 < NEAR_R2 {",
            &format!(
                "if r2 < 0.625 {{ 1.0 }} else if r2 < 0.875 {{ 0.5 }}
                else if r2 < 1.125 {{ 0.{k} }} else if r2 < NEAR_R2 {{"
            ),
        );
        return (ladder, None);
    }
    if family == 3 {
        return (
            format!(
                "table t {{ x:q16 y:q16 }}
            block a for each r in t {{read prev(r.x) update r.y r.y = r.y + r.x * r.x }}
            block b for each r in t {{update r.x r.x = r.x + {k}.0 }}
            beat go {{run a run b export total = sum_rows(for each r in t {{ r.x * r.x }}) }}"
            ),
            None,
        );
    }
    let (ty,expr)=match family {
        4=>("q16",format!("if r.x < 0.0 {{ if r.y < 1.0 {{ -1.0 }} else {{ r.x * 0.5 }} }} else {{ r.y * 1.0 + {k}.0 }}")),
        5=>("q16",format!("(r.x * r.y) * {k}.0 - r.x * (r.y * {k}.0)")),
        6=>("q16",format!("(-r.x * 0.5) - (-(r.x * 0.5)) + r.y * {k}.0")),
        7=>("q16",format!("r.x * 0 + (r.y * 1.0) * {k}.0")),
        8=>("i64",format!("clamp(r.x + r.y, {k}, 0)")),
        9=>("i64",format!("sclamp(r.x - r.y, {k}, -1)")),
        10=>("i64",format!("(r.x ^ r.y) + ((r.y ^ r.x) * {k})")),
        11=>("i64",format!("if r.x < r.y {{ (r.x - r.y) * {k} }} else {{ r.y - r.x }}")),
        12=>("q16",format!("(r.x * r.y) + (r.y * r.x) + {k}.0")),
        13=>("q16",format!("sclamp(r.x + r.y, {k}.0, 0.0)")),
        14=>("i64",format!("((r.x & r.y) | (r.y & r.x)) ^ {k}")),
        _=>("i64",format!("(r.x + {k}) * (r.x + {k}) + r.y")),
    };
    let agg = if splitmix(rng) & 1 == 0 {
        "sum_rows(for each r in t { r.x })"
    } else {
        "count_rows(for each r in t { r.x < r.y })"
    };
    let mut body = format!("({expr})");
    for _ in 0..(splitmix(rng) % 4) {
        let operand = if splitmix(rng) & 1 == 0 { "r.x" } else { "r.y" };
        let op = ["+", "-", "*"][splitmix(rng) as usize % 3];
        body = format!("({body} {op} {operand})");
    }
    (
        format!(
            "table t {{ x:{ty} y:{ty} }} block edit for each r in t {{
        read r.y update r.x let dead = r.x + r.y r.x = {body}
        }} beat go {{ run edit export result = {agg} }}"
        ),
        None,
    )
}

fn differential() -> Result<(), String> {
    const EDGES: [i64; 13] = [
        0,
        1,
        -1,
        32768,
        -32768,
        65536,
        -65536,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        1i64 << 32,
        i64::MIN,
        i64::MAX,
    ];
    let mut cache = crate::rewrite_v1::RewriteCacheSet::differential();
    let mut wins = 0;
    let mut distinct = std::collections::BTreeSet::new();
    let mut index = 0;
    let mut draws = 0;
    let mut edges = 0;
    for seed in [
        0x7a1d053cffa08961u64,
        0xfedcba9876543210,
        0x58b,
        0x4c115f2277640053,
    ] {
        let mut rng = seed;
        for _ in 0..64 {
            let (src, count) = generated(index, &mut rng);
            let n = [0, 1, 7, 8][(index + index / 16) % 4];
            let result = (|| -> Result<(), String> {
                let (ast, p) = source(&src)?;
                if count.is_some_and(|l| l != p.whole_ops.len()) {
                    return Err(format!("expected {count:?}, got {}", p.whole_ops.len()));
                }
                let q = crate::lower_v1::compile_with_cache(&ast, None, Some(&mut cache))
                    .map_err(|d| d.message)?;
                if q.original.is_some() {
                    wins += 1;
                }
                if index % 16 == 2 && q.original.is_none() {
                    return Err("ladder was not shared".into());
                }
                let mut input = [[0; 8]; 8];
                for col in &mut input[..p.cols.len()] {
                    for x in &mut col[..n] {
                        let v = splitmix(&mut rng);
                        *x = if draws % 4 == 0 || v & 7 == 0 {
                            edges += 1;
                            EDGES[(v >> 8) as usize % EDGES.len()]
                        } else {
                            v as i64
                        };
                        draws += 1;
                    }
                }
                four_way(&ast, &p, &q, input, n, 1)
            })();
            result.map_err(|e| format!("seed {seed:#x} case {index} rows {n}: {e}\n{src}"))?;
            distinct.insert(src);
            index += 1;
        }
    }
    if distinct.len() < 200
        || wins == 0
        || edges * 4 < draws
        || cache.rejected > 0
        || cache.rematerialized == 0
    {
        return Err(format!(
            "coverage or rejected candidates: {} distinct, {wins} wins, {} rejected",
            distinct.len(),
            cache.rejected
        ));
    }
    println!("    SplitMix64: {index} cases, {} distinct, {wins} changed, {edges}/{draws} edge inputs, {} rematerializations",distinct.len(),cache.rematerialized);
    Ok(())
}

fn reject_physical_columns(ast: &crate::ast::ProgramAst) -> Result<(), String> {
    use crate::resolve::{resolve_source_v1, ResolvedExpr};
    // SourceBeat resolution normally constructs only CurrColRef / PrevColRef.
    // Inject the legacy form at that boundary, one site per compilation.
    for export in [false, true] {
        let mut p = resolve_source_v1(ast).map_err(|d| d.message)?;
        if export {
            p.beats[0].scalar_body.as_mut().ok_or("missing scalar")?.expr = ResolvedExpr::ColRef(0);
        } else {
            let step = p.beats[0].step_block_indices[0];
            p.blocks[step].ret_expr = ResolvedExpr::ColRef(0);
        }
        if !crate::lower_v1::compile_resolved(ast, &p, None, None).is_err_and(|d| d.code == "E0408") {
            return Err(format!("wrong diagnostic for physical column (export={export})"));
        }
    }
    Ok(())
}

fn in_place_rewrites() -> Result<(), String> {
    use crate::lower_v1::{contract_for, partition};
    use crate::rewrite_v1::RewriteCacheSet;
    use crate::span::Span;
    let copy = |dst, src| OpV1::MapUn { dst, src, op: UnOpV1::Copy };
    let add = |dst, a, b| OpV1::MapBin { dst, a, b, op: BinOpV1::Add };
    // Use writable physical inputs 0 and 1 directly. Independent source
    // semantics supply the oracle even though normal lowering uses RO pages.
    let mut c = contract_for(&[], 0, false, 8);
    c.obs_mask = 3;
    let mut input = [[0; MAX_PUB_ROWS]; MAX_REGIONS];
    input[0] = [i64::MIN, -1, 2, 3, 4, 5, 6, i64::MAX];
    input[1] = [9, 8, 7, 6, 5, 4, 3, -2];
    let table = std::collections::HashMap::from([
        ("x".to_string(), input[0].to_vec()), ("y".to_string(), input[1].to_vec()),
    ]);
    for (label, src, orig, count) in [
        (
            "swap",
            "table t { x:i64 y:i64 }
             block a for each r in t { read prev(r.y) write r.x r.x = r.y }
             block b for each r in t { read prev(r.x) write r.y r.y = r.x }
             beat go { run a run b }",
            vec![copy(2, 0), copy(0, 1), copy(1, 2), copy(3, 2)],
            3,
        ),
        (
            "live input",
            "table t { x:i64 y:i64 }
             block a for each r in t { read prev(r.x) update r.y r.y = r.y + r.x * r.x }
             block b for each r in t { update r.x r.x = r.x + 7 }
             beat go { run a run b }",
            vec![
                copy(4, 0), OpV1::MapBin { dst: 3, a: 4, b: 4, op: BinOpV1::Mul },
                add(1, 1, 3), OpV1::SetConst { dst: 0, val: 7 }, OpV1::Fill { dst: 2, val_reg: 0 },
                add(0, 4, 2), copy(5, 1),
            ],
            6,
        ),
    ] {
        let (ast, _) = source(src)?;
        let expected = ast.eval_beat_v1_table("go", &table, c.nrows)?;
        let cert = certify_prog_v1_checked(&orig, &c.regions, c.mem_len).map_err(fmt_reject)?;
        let chunks = partition(&orig, 0, false, Span::default()).map_err(|d| d.message)?;
        let mut cache = RewriteCacheSet::differential();
        let (opt, _, _, _) = cache.optimize(&orig, &c, &chunks, cert.work_bound, Span::default())
            .ok_or_else(|| format!("{label} failed to find a cheaper schedule"))?;
        if opt.len() != count || cache.rejected != 0 || crate::rung3::compare(label, &orig, &opt, &[], &c).is_err() {
            return Err(format!("{label} schedule or checker regression"));
        }
        for ops in [&orig, &opt] {
            let (hw, ..) = run_v1_silicon_and_verify_parity(label, ops, 0, false, 31, &input, c.nrows, -7)?;
            if hw[0] != expected.cols["x"][..] || hw[1] != expected.cols["y"][..] {
                return Err(format!("{label} AST, IR and silicon disagree"));
            }
        }
    }
    Ok(())
}

pub fn pin_step8b(base: &CompiledSourceBeatV1, opt: &CompiledSourceBeatV1) -> Result<(), String> {
    pin(
        base,
        &[
            (
                0,
                5,
                560,
                100,
                "ab52606a72a3cf818aeae6b9936ae4cb654d9605e6f36c09ed936ba637ae4d58",
            ),
            (
                5,
                36,
                1821,
                338,
                "80c5c7bd1351220e4b4843338443e0d5138bdb479f4ebb8cd3332577366ecb27",
            ),
            (
                36,
                67,
                2240,
                415,
                "d815485adc1194853913842bab7a0804714b35820fe834fc8a41a74ecddfd2c4",
            ),
        ],
    )?;
    pin(
        opt,
        &[
            (
                0,
                10,
                741,
                133,
                "a3d38237e3955bdbfadef9f8888089c553fbef8e7288352307dab59f624daca6",
            ),
            (
                10,
                41,
                2519,
                471,
                "fc8815700a1facb7d53596673d4ecc959b2d177ff2b392e2056fb76a8f885b91",
            ),
        ],
    )?;
    Ok(())
}

fn test_step8b() -> Result<(), String> {
    use crate::lower_v1::compile_with_cache;
    let (ast, base) = source(include_str!("../examples/blackhole_q16_count.block"))?;
    let mut cache = crate::rewrite_v1::RewriteCacheSet::differential();
    let compile = |cache: &mut crate::rewrite_v1::RewriteCacheSet| {
        compile_with_cache(&ast, None, Some(cache)).map_err(|d| d.message)
    };
    let opt = compile(&mut cache)?;
    if base.whole_ops.len() != 67 || opt.whole_ops.len() != 41 || opt.chunks.len() != 2 {
        return Err("orbit failed rewrite gate".into());
    }
    if cache.ranking.as_slice() != [((3, 853, 4621, 467), (2, 604, 3260, 305))] {
        return Err(format!("orbit cost drift: {:?}", cache.ranking));
    }
    if compile(&mut cache)?.program_digest != opt.program_digest || cache.exact_hits != 1 {
        return Err("exact cache hit changed code".into());
    }
    pin_step8b(&base, &opt)?;
    let bodies = crate::run_v1::orbit_inputs();
    four_way(&ast, &base, &opt, bodies, 8, 5)?;
    controls(&base, &opt, |_,_,_,_| {})?;
    reject_physical_columns(&ast)?;
    in_place_rewrites()?;
    algebra_tests()?;
    transfer()?;
    differential()?;
    cache.poison_for_test()?;
    if compile(&mut cache)?.program_digest != base.program_digest
        || cache.rejected != 1
        || cache.exact_hits != 2
        || !cache.exact_is_empty()
    {
        return Err("empty exact entry escaped replay or eviction".into());
    }
    if compile(&mut cache)?.program_digest != opt.program_digest {
        return Err("cache did not recover after eviction".into());
    }
    let poison = cache.poison_constant_for_test()?;
    let c = crate::lower_v1::contract_for(&base.cols, base.ro_input_mask, true, MAX_PUB_ROWS);
    certify_prog_v1_checked(&poison, &c.regions, c.mem_len).map_err(fmt_reject)?;
    crate::lower_v1::partition(&poison, c.ro_input_mask, true, Default::default()).map_err(|d| d.message)?;
    use block_rewrite_v1::RwErr;
    if !matches!(crate::rung3::compare("poison", &base.whole_ops, &poison, &[], &c),
        Err(RwErr::ObsRegionMismatch(_) | RwErr::ObsRegMismatch))
        || compile(&mut cache)?.program_digest != base.program_digest
        || cache.exact_hits != 3
        || cache.rejected != 2
        || !cache.exact_is_empty()
    {
        return Err("certified but inequivalent cached program escaped replay, fallback or eviction".into());
    }
    println!("    E0408 body/export, witness pair, 304 nodes, swap + live input, schedule retry and both poisons passed");
    println!("  [PASS] v1-10. Orbit 67/3 -> 41/2, five beats, cache replay, N1-N8, algebra and differential suite.");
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
    test_step7_beat_publisher_attempt_cap_and_ring3_silicon()?;
    test_step8a_q16_silicon_sourcebeat_and_blackhole_e2e()?;
    test_step8b()?;
    crate::rewrite_v1::negative_f2()?;
    crate::rung3::verify()?;
    println!("=== [blockc test-v1] ALL 10 IR V1 TEST SUITES PASSED ===");
    Ok(())
}
