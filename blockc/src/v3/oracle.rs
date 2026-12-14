//! Independent replay of effects over physical regions. Never called by compile.
use super::*;
use Source::*;
pub(super) struct SpecTypeOracleV3;
struct State<'a> {
    p: &'a Program,
    ready: u32,
    regs: u32,
    kinds: [Option<Ty>; 32],
    lengths: [(u16, Option<(u8, usize)>); 32],
    epochs: [usize; 32],
}
impl State<'_> {
    fn read(&self, x: u8) -> Result<()> {
        ensure(
            x < 32 && self.ready >> x & 1 == 1,
            "oracle undefined column",
        )
    }
    fn scalar(&self, x: u8) -> Result<()> {
        ensure(x < 32 && self.regs >> x & 1 == 1, "oracle undefined scalar")
    }
    fn set(&mut self, x: u8, t: Option<Ty>) -> Result<()> {
        ensure(x < 32, "oracle register")?;
        self.regs |= 1 << x;
        self.kinds[x as usize] = t;
        Ok(())
    }
    fn kind(&self, x: u8) -> Result<Option<Ty>> {
        self.scalar(x)?;
        Ok(self.kinds[x as usize])
    }
    fn scalar_index(&self, x: u8) -> Result<()> {
        ensure(self.kind(x)?.unwrap_or(Long).index(), "oracle index type")
    }
    fn combine(&mut self, d: u8, a: u8, b: Option<Ty>, op: Bin) -> Result<()> {
        let left = self.kind(a)?;
        ensure(
            left.is_none()
                || b.is_none()
                || left == b
                || matches!(op, Bin::Shl | Bin::ShrS | Bin::ShrU),
            "oracle scalar width",
        )?;
        self.set(
            d,
            if matches!(op, Bin::Eq | Bin::Ne | Bin::LtS | Bin::LeS | Bin::LtU) {
                Some(Word)
            } else {
                left.or(b)
            },
        )
    }
    fn assignable(&self, d: u8, v: Source) -> Result<()> {
        let valid = match v {
            Reg(x) => self.kind(x)?.is_none_or(|t| t == self.ty(d)),
            Col(x) => self.ty(x) == self.ty(d),
            Imm(n) => match self.ty(d) {
                Word => u32::try_from(n).is_ok(),
                Byte => u8::try_from(n).is_ok(),
                _ => true,
            },
            _ => false,
        };
        ensure(valid, "oracle source width")
    }
    fn write(&mut self, x: u8) -> Result<()> {
        ensure(
            x < 32 && self.p.layout.rw >> x & 1 == 1,
            "oracle permission",
        )?;
        self.epochs[x as usize] += 1;
        self.ready |= 1 << x;
        Ok(())
    }
    fn ty(&self, x: u8) -> Ty {
        self.p.types[x as usize]
    }
    fn equal(&self, a: u8, b: u8) -> Result<()> {
        ensure(
            self.lengths[a as usize] == self.lengths[b as usize],
            "oracle active length",
        )
    }
    fn width(&self, a: u8, b: u8) -> Result<()> {
        ensure(self.ty(a) == self.ty(b), "oracle width")
    }
    fn input(&self, s: Source) -> Result<()> {
        match s {
            Col(x) | Len(x) => self.read(x),
            Reg(x) => self.scalar(x),
            _ => Ok(()),
        }
    }
    fn op(&mut self, o: Op, looping: bool) -> Result<()> {
        use Op::*;
        match o {
            Const { dst, .. } => self.set(dst, None),
            Move { dst, src } | SetUn { dst, src, .. } => self.set(dst, self.kind(src)?),
            SetBin { dst, a, b, op } => self.combine(dst, a, self.kind(b)?, op),
            SetBinImm { dst, a, op, imm } => {
                self.scalar(a)?;
                if matches!(op, Bin::Shl | Bin::ShrU | Bin::ShrS) {
                    ensure((0..64).contains(&imm), "oracle shift")?;
                }
                if op == Bin::And && matches!(imm, -1 | 255 | 4294967295) {
                    self.set(
                        dst,
                        Some(match imm {
                            -1 => Long,
                            255 => Byte,
                            _ => Word,
                        }),
                    )
                } else {
                    self.combine(dst, a, None, op)
                }
            }
            SetSelect { dst, cond, t, f } => {
                self.scalar(cond)?;
                let a = self.kind(t)?;
                let b = self.kind(f)?;
                ensure(a.is_none() || b.is_none() || a == b, "oracle branches")?;
                self.set(dst, a.or(b))
            }
            SetRegionLen { dst, region } => {
                self.read(region)?;
                self.set(dst, Some(Long))
            }
            ScalarLoad {
                dst,
                region,
                idx_reg,
            } => {
                self.read(region)?;
                self.scalar_index(idx_reg)?;
                self.set(dst, Some(self.ty(region)))
            }
            ScalarStore {
                region,
                idx_reg,
                val_reg,
            } => {
                self.read(region)?;
                self.scalar_index(idx_reg)?;
                self.assignable(region, Reg(val_reg))?;
                self.write(region)
            }
            ExportScalar { src } => {
                ensure(!looping, "oracle export")?;
                self.scalar(src)
            }
            Fill { dst, val } => {
                ensure(matches!(val, Imm(_) | Reg(_)), "oracle fill")?;
                self.input(val)?;
                self.write(dst)?;
                self.assignable(dst, val)
            }
            Iota { dst } => {
                self.write(dst)?;
                ensure(self.ty(dst).index(), "oracle iota")
            }
            Copy { dst, src } | Scan { dst, src, .. } => {
                self.read(src)?;
                self.write(dst)?;
                self.equal(dst, src)?;
                self.width(dst, src)
            }
            MapUn { dst, src, op } => {
                self.read(src)?;
                self.write(dst)?;
                self.equal(dst, src)?;
                if op == Un::Copy {
                    ensure(
                        self.ty(src) != Fixed && self.ty(dst) != Fixed,
                        "oracle conversion",
                    )
                } else {
                    self.width(dst, src)
                }
            }
            MapBin { dst, a, b, op } => self.map(dst, a, b, op),
            MapBinImm { dst, a, imm, op } => self.map(dst, a, Imm(imm), op),
            MapBinReg { dst, a, reg, op } => self.map(dst, a, Reg(reg), op),
            Select { dst, cond, t, f } => {
                for x in [cond, t, f] {
                    self.read(x)?;
                }
                self.write(dst)?;
                for x in [cond, t, f] {
                    self.equal(dst, x)?;
                }
                self.width(dst, t)?;
                self.width(dst, f)
            }
            Compact {
                dst,
                src,
                mask,
                dst_len_reg,
            } => {
                ensure(!looping && dst != src && dst != mask, "oracle filter")?;
                self.read(src)?;
                self.read(mask)?;
                self.write(dst)?;
                self.width(dst, src)?;
                self.equal(dst, src)?;
                self.equal(dst, mask)?;
                let l = &mut self.lengths[dst as usize];
                ensure(l.1.is_none(), "oracle compact bound")?;
                l.1 = Some((mask, self.epochs[mask as usize]));
                self.set(dst_len_reg, Some(Long))
            }
            Reduce { dst_reg, src, .. } => {
                self.read(src)?;
                self.set(dst_reg, Some(Long))
            }
            Gather { dst, table, idx } => {
                self.read(table)?;
                self.read(idx)?;
                self.write(dst)?;
                self.equal(dst, idx)?;
                self.width(dst, table)?;
                ensure(
                    dst != idx && dst != table && self.ty(idx).index(),
                    "oracle gather",
                )
            }
            Scatter { dst, idx, val } | ScatterCombine { dst, idx, val, .. } => {
                self.scatter(dst, idx, val, None)
            }
            ScatterAddImm { dst, idx, imm } => self.scatter(dst, idx, Imm(imm), None),
            ScatterFetchAdd {
                dst,
                idx,
                val,
                prev_dst,
            } => self.scatter(dst, idx, val, Some(prev_dst)),
            ScatterFetchAddImm {
                dst,
                idx,
                imm,
                prev_dst,
            } => self.scatter(dst, idx, Imm(imm), Some(prev_dst)),
            _ => Err("outside surface IR".into()),
        }
    }
    fn map(&mut self, d: u8, a: u8, b: Source, op: Bin) -> Result<()> {
        self.read(a)?;
        self.input(b)?;
        self.write(d)?;
        self.equal(d, a)?;
        if matches!(op, Bin::Shl | Bin::ShrS | Bin::ShrU) {
            ensure(matches!(b, Imm(0..=63) | Reg(_)), "oracle shift")?;
        } else {
            self.assignable(a, b)?;
        }
        if let Col(r) = b {
            self.equal(d, r)?;
            self.width(a, r)?;
        }
        if op == Bin::Q16MulWide {
            ensure(matches!(self.ty(a), Long | Fixed), "oracle q16 width")?;
        }
        if matches!(op, Bin::Eq | Bin::Ne | Bin::LeS | Bin::LtS) {
            ensure(self.ty(d) == Word, "oracle comparison")
        } else {
            self.width(a, d)
        }
    }
    fn scatter(&mut self, d: u8, x: u8, v: Source, prev: Option<u8>) -> Result<()> {
        self.read(d)?;
        self.read(x)?;
        self.input(v)?;
        self.write(d)?;
        ensure(
            self.ty(x).index() && x != d && matches!(v, Col(_) | Imm(_) | Reg(_)),
            "oracle scatter",
        )?;
        self.assignable(d, v)?;
        if let Col(a) = v {
            self.width(a, d)?;
            self.equal(x, a)?;
            ensure(a != d && Some(a) != prev, "oracle value alias")?;
        }
        if let Some(y) = prev {
            self.write(y)?;
            self.equal(x, y)?;
            ensure(
                self.ty(d).index() && self.ty(y) == Long && y != d && y != x,
                "oracle fetch",
            )?;
        }
        Ok(())
    }
}
impl SpecTypeOracleV3 {
    pub(super) fn verify(c: &Compiled) -> Result<()> {
        Self::check(&c.p)?;
        ensure((1..=8).contains(&c.images.len()), "oracle chunk count")?;
        let stmts = c.p.stmts();
        let mut start = 0;
        for img in &c.images {
            ensure(
                img.end > start
                    && img.end <= stmts.len()
                    && img.count <= 512
                    && img.bytes.len() <= 4096,
                "oracle chunk bound",
            )?;
            let audit = validator_v2::validate_block_v2(&img.bytes, 512)
                .map_err(|_| "oracle validation")?;
            ensure(
                img.count == audit.insn_count
                    && img.bytes.len() == audit.byte_len
                    && frame::s1_packed(&img.bytes, &stmts[start..img.end])
                        == block_emit_v3_ops::Gate::Pass,
                "oracle frame",
            )?;
            // S1 covers selected instruction patterns. It does not certify
            // every prologue byte. Compare with the verified frame as well.
            let frame = frame::pack_chunk_v3(&c.p.layout, &stmts[start..img.end])
                .ok_or("oracle framing")?;
            ensure(frame.as_bytes() == img.bytes, "oracle frame identity")?;
            start = img.end;
        }
        ensure(stmts.len() == start, "oracle coverage")
    }
    pub(super) fn check(p: &Program) -> Result<()> {
        let l = &p.layout;
        ensure(
            p.carry.len() <= 16 && p.tables.len() <= 16,
            "oracle snapshot",
        )?;
        ensure(
            l.ro & 0xffff0000 == 0
                && l.rw & 65535 == 0
                && p.outputs <= p.rw()
                && p.carry.len() + p.outputs <= 16
                && 2 * p.snapshot() + p.rw() <= 48,
            "oracle regions",
        )?;
        ensure(
            l.ro == (1u32 << p.ro()) - 1 && l.rw == ((1u32 << p.rw()) - 1) << 16,
            "oracle layout masks",
        )?;
        let mut seen = 0u32;
        for &x in &p.carry {
            ensure(
                x < 16 && l.ro >> x & 1 == 1 && seen >> x & 1 == 0 && p.tables.contains(&(x, None)),
                "oracle carry",
            )?;
            seen |= 1 << x;
        }
        let mut used = 0u32;
        for &(src, dst) in &p.tables {
            ensure(src < 16 && l.ro >> src & 1 == 1, "oracle table")?;
            ensure(used >> src & 1 == 0, "oracle table alias")?;
            used |= 1 << src;
            if let Some(d) = dst {
                ensure(
                    (16..16 + p.outputs).contains(&(d as usize))
                        && p.types[src as usize] == p.types[d as usize]
                        && l.cap[src as usize] == l.cap[d as usize],
                    "oracle successor",
                )?;
                ensure(used >> d & 1 == 0, "oracle successor alias")?;
                used |= 1 << d;
            } else {
                ensure(seen >> src & 1 == 1, "oracle missing carry")?;
            }
        }
        for i in 0..32 {
            ensure(
                l.cap[i] <= 4096
                    && l.elem[i] == p.types[i].width()
                    && ((l.ro | l.rw) >> i & 1 != 0) == !p.names[i].is_empty(),
                "oracle layout",
            )?;
        }
        let mut s = State {
            p,
            ready: l.ro,
            regs: 0,
            kinds: [None; 32],
            lengths: l.cap.map(|n| (n, None)),
            epochs: [0; 32],
        };
        for node in &p.ops {
            match node {
                Node::One(k) => s.op(*k, false)?,
                Node::Repeat(c, f, b) => {
                    s.scalar_index(*c)?;
                    ensure((1..=4096).contains(f) && !b.is_empty(), "oracle fuel")?;
                    let before = (s.ready, s.regs, s.kinds);
                    for k in b {
                        s.op(*k, true)?;
                    }
                    s.scalar_index(*c)?;
                    let once = (s.ready, s.regs, s.kinds);
                    for k in b {
                        s.op(*k, true)?;
                    }
                    s.ready = before.0;
                    s.regs = before.1;
                    for i in 0..32 {
                        if before.1 >> i & 1 != 0 {
                            ensure(s.kinds[i] == once.2[i], "oracle loop type")?;
                        }
                    }
                }
                Node::Sort(t) => {
                    let mut mask = 0;
                    for x in [Some(t.key), Some(t.tag), t.payload].into_iter().flatten() {
                        s.read(x)?;
                        s.write(x)?;
                        s.equal(x, t.key)?;
                        ensure(mask >> x & 1 == 0, "oracle sort alias")?;
                        mask |= 1u32 << x;
                    }
                    ensure(
                        s.ty(t.key).index() && s.ty(t.tag).index(),
                        "oracle sort width",
                    )?;
                }
            }
        }
        for x in 16..16 + p.outputs {
            s.read(x as u8)?;
        }
        ensure(
            matches!(p.ops.last(), Some(Node::One(Op::ExportScalar { .. }))),
            "oracle missing export",
        )
    }
}
