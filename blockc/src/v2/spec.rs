//! A plain reference on active slices. Source programs use the parsed names
//! directly. Only the pre-existing raw-IR fixtures need the IR adapter below.
//! No calls to the production resolver, lowering, IR evaluator or code generator.
use super::{
    syntax::{Program, Statement},
    Result,
};
use block_ir_v2::{BinOpV1 as B, CmpOp as C, LayoutV2, OpV1, OpV2, RedOp as R, UnOpV1 as U};

fn unit(name: &str) -> i64 {
    match name {
        "add" | "or" | "xor" => 0,
        "mul" => 1,
        "and" => -1,
        "min" => i64::MAX,
        "max" => i64::MIN,
        _ => unreachable!(),
    }
}
fn binary(name: &str, a: i64, b: i64) -> i64 {
    match name {
        "add" => a.wrapping_add(b),
        "sub" => a.wrapping_sub(b),
        "mul" => a.wrapping_mul(b),
        "div" | "rem" | "divu" | "remu" if b == 0 => 0,
        "div" => a.wrapping_div(b),
        "rem" => a.wrapping_rem(b),
        "divu" => ((a as u64) / (b as u64)) as i64,
        "remu" => ((a as u64) % (b as u64)) as i64,
        "and" => a & b,
        "or" => a | b,
        "xor" => a ^ b,
        "min" => a.min(b),
        "max" => a.max(b),
        "eq" => (a == b) as i64,
        "ne" => (a != b) as i64,
        "lt" => (a < b) as i64,
        "le" => (a <= b) as i64,
        "ltu" => ((a as u64) < b as u64) as i64,
        "qmul" => (i128::from(a) * i128::from(b)).div_euclid(65536) as i64,
        "<<" => a.wrapping_shl(b as u32),
        ">>" => a.wrapping_shr(b as u32),
        ">>>" => (a as u64).wrapping_shr(b as u32) as i64,
        _ => unreachable!("checked binary operator {name}"),
    }
}
fn unary(name: &str, a: i64) -> i64 {
    match name {
        "copy" => a,
        "neg" => a.wrapping_neg(),
        "abs" => a.wrapping_abs(),
        "not" => !a,
        "lognot" => (a == 0) as i64,
        "popcnt" => a.count_ones() as i64,
        "bitrev32" => (a as u32).reverse_bits() as i64,
        _ => unreachable!(),
    }
}
fn choose(c: i64, t: i64, f: i64) -> i64 {
    if c != 0 {
        t
    } else {
        f
    }
}
fn from_reg(name: &str) -> usize {
    name[1..].parse().expect("checked register")
}

pub(crate) struct SpecBeatV2 {
    offsets: [usize; 16],
    lens: [usize; 16],
    words: Vec<i64>,
    regs: [i64; 32],
}
impl SpecBeatV2 {
    pub(crate) fn new(l: &LayoutV2, m: &[i64], regs: [i64; 32]) -> Self {
        Self {
            offsets: l.offsets,
            lens: l.region_lens,
            words: m.to_vec(),
            regs,
        }
    }
    pub(super) fn source(p: &Program<'_>, m: &[i64]) -> Self {
        let mut lens = [0; 16];
        for (i, r) in p.regions.iter().enumerate() {
            lens[i] = r.capacity;
        }
        Self {
            offsets: std::array::from_fn(|i| 4096 * i),
            lens,
            words: m.to_vec(),
            regs: [0; 32],
        }
    }
    pub(super) fn exported(&self, p: &Program<'_>) -> i64 {
        p.export.map_or(0, |x| self.regs[from_reg(x)])
    }
    pub(crate) fn compare(
        &self,
        label: &str,
        step: usize,
        mem: &[i64],
        regs: &[i64; 32],
        lens: [usize; 16],
    ) -> Result<()> {
        if self.words != mem {
            let i = self.words.iter().zip(mem).position(|(a, b)| a != b);
            return Err(format!(
                "{label} step {step}: SpecBeatV2 memory mismatch at {i:?}"
            ));
        }
        if self.lens != lens || &self.regs != regs {
            return Err(format!(
                "{label} step {step}: SpecBeatV2 length {:?} or register {:?} mismatch",
                (0..16).find(|&i| self.lens[i] != lens[i]),
                (0..32).find(|&i| self.regs[i] != regs[i])
            ));
        }
        Ok(())
    }
    fn col(&self, r: u8) -> &[i64] {
        let start = self.offsets[r as usize];
        &self.words[start..start + self.lens[r as usize]]
    }
    fn at(&self, r: u8, i: usize) -> i64 {
        self.col(r).get(i).copied().unwrap_or(0)
    }
    fn replace(&mut self, d: u8, values: &[i64]) {
        let off = self.offsets[d as usize];
        self.words[off..off + values.len()].copy_from_slice(values);
    }
    // Evaluate over the pre-state, including when a source aliases the output.
    fn map(&mut self, d: u8, f: impl Fn(&Self, usize) -> i64) {
        let tmp: Vec<_> = (0..self.col(d).len()).map(|i| f(self, i)).collect();
        self.replace(d, &tmp);
    }
    fn scan(&mut self, d: u8, x: u8, op: &str, inclusive: bool, reverse: bool, reset: bool) {
        let input = self.col(x);
        let mut result = vec![unit(op); self.col(d).len()];
        let mut acc = unit(op);
        for j in 0..result.len() {
            let i = if reverse { result.len() - 1 - j } else { j };
            if reset && i >= input.len() {
                continue;
            }
            let next = binary(op, acc, input.get(i).copied().unwrap_or(unit(op)));
            result[i] = if inclusive { next } else { acc };
            acc = next;
        }
        self.replace(d, &result);
    }
    fn reduce(&mut self, r: usize, x: u8, op: &str) {
        self.regs[r] = self.col(x).iter().fold(unit(op), |a, &b| binary(op, a, b));
    }
    fn compact(&mut self, d: u8, x: u8, p: u8, r: usize) {
        let selected: Vec<_> = self
            .col(x)
            .iter()
            .zip(self.col(p))
            .filter_map(|(&v, &m)| (m != 0).then_some(v))
            .take(self.col(d).len())
            .collect();
        self.replace(d, &selected);
        self.lens[d as usize] = selected.len();
        self.regs[r] = selected.len() as i64;
    }
    fn scatter(&mut self, d: u8, x: u8, v: u8, op: Option<&str>, prev: Option<u8>) {
        let mut dst = self.col(d).to_vec();
        let mut old = vec![-1; prev.map_or(0, |p| self.col(p).len())];
        for (i, &idx) in self.col(x).iter().enumerate() {
            if let Some(slot) = dst.get_mut(idx as usize) {
                if i < old.len() {
                    old[i] = *slot;
                }
                *slot = if let Some(name) = op {
                    binary(
                        name,
                        *slot,
                        self.col(v).get(i).copied().unwrap_or(unit(name)),
                    )
                } else {
                    self.at(v, i)
                };
            }
        }
        self.replace(d, &dst);
        if let Some(p) = prev {
            self.replace(p, &old);
        }
    }

    pub(super) fn statement(&mut self, p: &Program<'_>, s: &Statement<'_>) {
        let id = |x: &str| {
            p.regions
                .iter()
                .position(|r| r.name == x)
                .expect("checked source column") as u8
        };
        let a = &s.args;
        if s.op == "reduce" {
            self.reduce(from_reg(s.dest), id(a[1]), a[0]);
            return;
        }
        let d = id(s.dest);
        match s.op {
            "const" => {
                let n = a[0].parse().unwrap();
                self.map(d, |_, _| n);
            }
            "iota" => self.map(d, |_, i| i as i64),
            "copy" | "abs" | "not" | "neg" | "lognot" | "popcnt" | "bitrev32" => {
                let x = id(a[0]);
                self.map(d, |m, i| unary(s.op, m.at(x, i)));
            }
            "select" => {
                let (c, t, f) = (id(a[0]), id(a[1]), id(a[2]));
                self.map(d, |m, i| choose(m.at(c, i), m.at(t, i), m.at(f, i)));
            }
            "gather" => {
                let (table, idx) = (id(a[0]), id(a[1]));
                self.map(d, |m, i| {
                    m.col(idx).get(i).map_or(0, |&k| m.at(table, k as usize))
                });
            }
            "scan" => self.scan(d, id(a[1]), a[0], false, false, true),
            "compact" => self.compact(d, id(a[0]), id(a[1]), from_reg(a[2])),
            "scatter" => self.scatter(d, id(a[0]), id(a[1]), None, None),
            "scatter_add" => self.scatter(d, id(a[0]), id(a[1]), Some("add"), None),
            "scatter_combine" => self.scatter(d, id(a[1]), id(a[2]), Some(a[0]), None),
            "scatter_fetch_add" => self.scatter(d, id(a[0]), id(a[1]), Some("add"), Some(id(a[2]))),
            op => {
                let x = id(a[0]);
                if let Ok(n) = a[1].parse::<i64>() {
                    self.map(d, |m, i| binary(op, m.at(x, i), n));
                } else {
                    let y = id(a[1]);
                    self.map(d, |m, i| binary(op, m.at(x, i), m.at(y, i)));
                }
            }
        }
    }

    // Raw fixture adapter. The source path above never calls this function.
    pub(crate) fn step_ir(&mut self, op: OpV2) -> Result<()> {
        use OpV2::*;
        match op {
            Legacy { op } => self.legacy(op)?,
            MapConst { dst, val } => self.map(dst, |_, _| val),
            Iota { dst } => self.map(dst, |_, i| i as i64),
            MapUn { dst, src, op } => self.map(dst, |m, i| unary(un(op), m.at(src, i))),
            MapBin { dst, a, b, op } => {
                self.map(dst, |m, i| binary(bin(op), m.at(a, i), m.at(b, i)))
            }
            MapBinImm { dst, src, op, imm } => {
                self.map(dst, |m, i| binary(bin(op), m.at(src, i), imm))
            }
            ShlImm { dst, src, shift } => self.map(dst, |m, i| m.at(src, i) << shift),
            SarImm { dst, src, shift } => self.map(dst, |m, i| m.at(src, i) >> shift),
            ShrImm { dst, src, shift } => {
                self.map(dst, |m, i| ((m.at(src, i) as u64) >> shift) as i64)
            }
            MapCmp { dst, a, b, op } => self.map(dst, |m, i| {
                binary(
                    match op {
                        C::LtS => "lt",
                        C::LeS => "le",
                        C::LtU => "ltu",
                        C::Eq => "eq",
                        C::Ne => "ne",
                    },
                    m.at(a, i),
                    m.at(b, i),
                )
            }),
            Q16Mul { dst, a, b } => self.map(dst, |m, i| binary("qmul", m.at(a, i), m.at(b, i))),
            Select { dst, cond, t, f } => {
                self.map(dst, |m, i| choose(m.at(cond, i), m.at(t, i), m.at(f, i)))
            }
            Copy { dst, src } => self.map(dst, |m, i| m.at(src, i)),
            Gather { dst, table, idx } => self.map(dst, |m, i| {
                m.col(idx).get(i).map_or(0, |&k| m.at(table, k as usize))
            }),
            ScatterCombine { dst, idx, val, op } => {
                self.scatter(dst, idx, val, Some(red(op)), None)
            }
            ScatterFetchAdd {
                dst,
                idx,
                val,
                prev_dst,
            } => self.scatter(dst, idx, val, Some("add"), Some(prev_dst)),
            Compact {
                dst,
                src,
                pred,
                dst_len_reg,
            } => self.compact(dst, src, pred, dst_len_reg as usize),
            Scan { dst, src, op } => self.scan(dst, src, red(op), false, false, true),
            Reduce { dst_reg, src, op } => self.reduce(dst_reg as usize, src, red(op)),
        }
        Ok(())
    }
    fn legacy(&mut self, op: OpV1) -> Result<()> {
        use OpV1::*;
        let r = self.regs;
        let reg = |k: u8| r[k as usize];
        match op {
            SetConst { dst, val } => self.regs[dst as usize] = val,
            SetUn { dst, src, op } => self.regs[dst as usize] = unary(un(op), reg(src)),
            SetBin { dst, a, b, op } => self.regs[dst as usize] = binary(bin(op), reg(a), reg(b)),
            SetBinImm { dst, a, imm, op } => self.regs[dst as usize] = binary(bin(op), reg(a), imm),
            SetSelect { dst, cond, t, f } => {
                self.regs[dst as usize] = choose(reg(cond), reg(t), reg(f))
            }
            SetRegionLen { dst, region } => self.regs[dst as usize] = self.col(region).len() as i64,
            Load {
                dst,
                region,
                idx_reg,
            } => self.regs[dst as usize] = self.at(region, reg(idx_reg) as usize),
            Store {
                region,
                idx_reg,
                val_reg,
            } => {
                let i = reg(idx_reg) as usize;
                if i < self.col(region).len() {
                    self.words[self.offsets[region as usize] + i] = reg(val_reg);
                }
            }
            Swap {
                region,
                idx_a_reg,
                idx_b_reg,
            } => {
                let (a, b) = (reg(idx_a_reg) as usize, reg(idx_b_reg) as usize);
                if a.max(b) < self.col(region).len() {
                    let start = self.offsets[region as usize];
                    self.words.swap(start + a, start + b);
                }
            }
            Fill { dst, val_reg } => self.map(dst, |_, _| reg(val_reg)),
            MapUn { dst, src, op } => self.step_ir(OpV2::MapUn { dst, src, op })?,
            MapBin { dst, a, b, op } => self.step_ir(OpV2::MapBin { dst, a, b, op })?,
            MapSelect { dst, cond, t, f } => self.step_ir(OpV2::Select { dst, cond, t, f })?,
            Reduce { dst_reg, src, op } => self.reduce(dst_reg as usize, src, red(op)),
            Scan {
                dst,
                src,
                op,
                inclusive,
                reverse,
            } => self.scan(
                dst,
                src,
                red(op),
                inclusive,
                reverse,
                !inclusive && !reverse,
            ),
            Gather { dst, table, idx } => self.step_ir(OpV2::Gather { dst, table, idx })?,
            Scatter { dst, idx, val } => self.scatter(dst, idx, val, None, None),
            Compact {
                dst,
                src,
                mask,
                dst_len_reg,
            } => self.compact(dst, src, mask, dst_len_reg as usize),
            SortBy {
                key,
                payload,
                tag,
                has_payload,
            } => {
                let mut idx: Vec<_> = (0..self.col(key).len()).collect();
                idx.sort_by_key(|&i| self.at(key, i));
                self.map(key, |m, i| m.at(key, idx[i]));
                if has_payload {
                    self.map(payload, |m, i| m.at(payload, idx[i]));
                }
                self.map(tag, |_, i| idx[i] as i64);
            }
            If { .. } | Repeat { .. } => return Err("structured control outside V2".into()),
        }
        Ok(())
    }
}
fn un(o: U) -> &'static str {
    match o {
        U::Copy => "copy",
        U::Neg => "neg",
        U::Abs => "abs",
        U::BitNot => "not",
        U::LogNot => "lognot",
        U::Popcnt => "popcnt",
        U::BitRev32 => "bitrev32",
    }
}
fn bin(o: B) -> &'static str {
    match o {
        B::Add => "add",
        B::Sub => "sub",
        B::Mul => "mul",
        B::And => "and",
        B::Or => "or",
        B::Xor => "xor",
        B::MinS => "min",
        B::MaxS => "max",
        B::DivS => "div",
        B::DivU => "divu",
        B::RemS => "rem",
        B::RemU => "remu",
        B::LtS => "lt",
        B::LtU => "ltu",
        B::LeS => "le",
        B::Eq => "eq",
        B::Ne => "ne",
        B::Shl => "<<",
        B::ShrU => ">>>",
        B::ShrS => ">>",
        B::Q16MulWide => "qmul",
    }
}
fn red(o: R) -> &'static str {
    match o {
        R::Add => "add",
        R::Mul => "mul",
        R::MinS => "min",
        R::MaxS => "max",
        R::And => "and",
        R::Or => "or",
        R::Xor => "xor",
    }
}
