use super::parse::{literal, Tokens};
use super::*;
use Source::*;
#[derive(Clone, Copy)]
struct Value(Source, Option<Ty>);
#[derive(Clone, Copy)]
struct Var {
    read: Value,
    write: Option<u8>,
    ready: bool,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Full(u16),
    Filter(u16, u8, usize),
}

// Integer storage is shared with the caller. No references or enum layouts
// are serialized. The two payload halves preserve all signed literal bits.
impl Value {
    fn to_words(self) -> [u32; 4] {
        let (tag, n) = match self.0 {
            Col(r) => (0, r as u64),
            Reg(r) => (1, r as u64),
            Imm(v) => (2, v as u64),
            Len(r) => (3, r as u64),
            Row => (4, 0),
        };
        [tag, n as u32, (n >> 32) as u32, self.1.map_or(0, |t| t as u32)]
    }
    fn from_words([tag, lo, hi, t]: [u32; 4]) -> Self {
        let src = match tag {
            0 => Col(lo as u8),
            1 => Reg(lo as u8),
            2 => Imm(((hi as u64) << 32 | lo as u64) as i64),
            3 => Len(lo as u8),
            _ => Row,
        };
        Self(src, Ty::decode(t))
    }
}
impl Var {
    fn to_words(self, name: Span) -> [u64; 6] {
        let [tag, lo, hi, ty] = self.read.to_words();
        [
            name.0 as u64,
            tag as u64,
            lo as u64 | ((hi as u64) << 32),
            ty as u64,
            self.write.map_or(256, u64::from),
            self.ready as u64,
        ]
    }
    fn from_words([_, tag, n, ty, write, ready]: [u64; 6]) -> Self {
        Self {
            read: Value::from_words([tag as u32, n as u32, (n >> 32) as u32, ty as u32]),
            write: u8::try_from(write).ok(),
            ready: ready != 0,
        }
    }
}

#[derive(Default)]
struct Regions {
    items: [u8; 16],
    n: usize,
}
impl Regions {
    fn push(&mut self, r: u8) -> Check<()> {
        ensure(self.n < self.items.len(), "RW region limit")?;
        self.items[self.n] = r;
        self.n += 1;
        Ok(())
    }
    fn swap_remove(&mut self, j: usize) -> u8 {
        self.n -= 1;
        self.items.swap(j, self.n);
        self.items[self.n]
    }
}

struct Builder<'a, 's> {
    t: Tokens<'a, 's>,
    p: Program<'a>,
    vars: &'a mut [[u64; 6]; MAX_VARS],
    undo: &'a mut [[u64; 7]; MAX_UNDO],
    nvars: usize,
    evaluated: usize,
    line: u16,
    line_cursor: usize,
    line_count: u16,
    free: Regions,
    temps: Regions,
    next: u8,
    temp: u8,
    shape: [Shape; 32],
    version: [usize; 32],
    vector: Option<Shape>,
    in_loop: bool,
}
fn col(v: Value) -> Check<u8> {
    if let Value(Col(r), _) = v {
        Ok(r)
    } else {
        Err("column required")
    }
}
fn same(a: Value, b: Value) -> Check<()> {
    ensure(a.1.is_none() || b.1.is_none() || a.1 == b.1, "width mismatch")?;
    if let (Some(t), Imm(n)) = (a.1, b.0) {
        ensure(block_ir_v3::norm(t.width(), n) == n, "literal out of range")?;
    }
    Ok(())
}
fn red(s: &[u8]) -> Check<RedOp> {
    match s {
        b"add" => Ok(RedOp::Add),
        b"xor" => Ok(RedOp::Xor),
        b"or" => Ok(RedOp::Or),
        b"and" => Ok(RedOp::And),
        b"mul" => Ok(RedOp::Mul),
        b"min" => Ok(RedOp::MinS),
        b"max" => Ok(RedOp::MaxS),
        _ => Err("invalid reduction"),
    }
}
impl Builder<'_, '_> {
    fn put(&mut self, name: Span, v: Var) -> Check<()> {
        ensure(self.find(name).is_none(), "duplicate name")?;
        ensure(self.nvars < MAX_VARS, "variable limit")?;
        self.vars[self.nvars] = v.to_words(name);
        self.nvars += 1;
        Ok(())
    }
    fn find(&self, name: Span) -> Option<usize> {
        let key = name.bytes(self.t.src);
        self.vars[..self.nvars]
            .iter()
            .position(|v| Span(v[0] as u32).bytes(self.t.src) == key)
    }
    fn value(&self, name: Span) -> Check<Value> {
        let s = name.bytes(self.t.src);
        let neg = name.0 >> 31 != 0;
        if !neg && s.first().is_some_and(u8::is_ascii_alphabetic) {
            if let Some(i) = self.find(name) {
                let v = Var::from_words(self.vars[i]);
                ensure(v.ready, "uninitialized variable")?;
                return Ok(v.read);
            }
        }
        let (n, t) = literal(s, neg)?;
        Ok(Value(Imm(n), t))
    }
    fn size(&mut self) -> Check<u16> {
        ensure(self.t.peek() != b"-", "constant outside 0..4096")?;
        let n = self.t.span();
        self.t.take()?;
        match self.value(n)? {
            Value(Imm(i), None) if (0..=4096).contains(&i) => Ok(i as u16),
            _ => Err("constant outside 0..4096"),
        }
    }
    fn region(&mut self, name: Span, t: Ty, n: u16, ro: bool, scratch: bool) -> Check<u8> {
        if scratch {
            if let Some(j) = self.free.items[..self.free.n]
                .iter()
                .position(|&r| self.p.types[r as usize] == t && self.shape[r as usize] == Shape::Full(n))
            {
                let r = self.free.swap_remove(j);
                self.p.names[r as usize] = name;
                return Ok(r);
            }
        }
        let r = if ro {
            let i = self.p.ro();
            ensure(i < 16, "RO region limit")?;
            self.p.layout.ro |= 1 << i;
            i
        } else {
            let i = 16 + self.p.rw();
            ensure(i < 32, "RW region limit")?;
            self.p.layout.rw |= 1 << i;
            i
        };
        self.p.names[r] = name;
        self.p.types[r] = t;
        self.p.widths[r] = t.bytes() as u8;
        self.p.layout.elem[r] = t.width();
        self.p.layout.cap[r] = n;
        self.shape[r] = Shape::Full(n);
        Ok(r as u8)
    }
    fn reg(&mut self, temporary: bool) -> Check<u8> {
        ensure(self.next + self.temp < 32, "scalar register limit")?;
        if temporary {
            self.temp += 1;
            Ok(32 - self.temp)
        } else {
            self.next += 1;
            Ok(self.next - 1)
        }
    }
    fn emit(&mut self, k: OpV3) -> Check<()> {
        ensure(block_ir_v3::check(&self.p.layout, k), "IR permission or alias")?;
        let i = self.p.n_ops;
        ensure(i < MAX_OPS, "operation limit")?;
        self.p.ops[i] = k;
        self.p.n_ops += 1;
        if !self.in_loop {
            self.p.push(StmtSlot::Straight(i), self.line)?;
        }
        Ok(())
    }
    fn scalar(&mut self, v: Value) -> Check<u8> {
        match v.0 {
            Reg(x) => Ok(x),
            Imm(val) => {
                let dst = self.reg(true)?;
                self.emit(OpV3::Const { dst, val })?;
                Ok(dst)
            }
            _ => Err("scalar required"),
        }
    }
    fn def(&mut self) -> Check<()> {
        let kind = self.t.take()?;
        let name = self.t.id()?;
        if kind == b"const" {
            self.t.need("=")?;
            let v = literal(self.t.take()?, false)?;
            self.put(
                name,
                Var {
                    read: Value(Imm(v.0), v.1),
                    ready: true,
                    write: None,
                },
            )?;
        } else if kind == b"carry" {
            let x = col(self.value(name)?)?;
            ensure(
                self.p.tables[..self.p.n_tables].iter().any(|&(r, _)| r == x),
                "carry requires table",
            )?;
            ensure(!self.p.carry[..self.p.n_carry].iter().any(|&v| v == x), "duplicate carry")?;
            ensure(self.p.n_carry < MAX_CARRY, "carry limit")?;
            self.p.carry[self.p.n_carry] = x;
            self.p.n_carry += 1;
        } else {
            ensure(matches!(kind, b"table" | b"input" | b"output"), "declaration")?;
            self.t.need(":")?;
            let ty = self.t.ty()?;
            self.t.need("[")?;
            let n = self.size()?;
            self.t.need("]")?;
            let r = self.region(name, ty, n, kind != b"output", false)?;
            if kind == b"table" {
                ensure(self.p.n_tables < MAX_TABLES, "table limit")?;
                self.p.tables[self.p.n_tables] = (r, None);
                self.p.n_tables += 1;
            }
            self.put(
                name,
                Var {
                    read: Value(Col(r), Some(ty)),
                    write: (kind == b"output").then_some(r),
                    ready: kind != b"output",
                },
            )?;
        }
        self.t.need(";")
    }
    fn target(&mut self, ty: Ty, src: u8, dst: Option<u8>) -> Check<u8> {
        let s = self.shape[src as usize];
        if let Some(d) = dst {
            ensure(self.shape[d as usize] == s, "length mismatch")?;
            return Ok(d);
        }
        let Shape::Full(n) = s else {
            return Err("temporary needs fixed length");
        };
        let r = self.region(Span::TEMP, ty, n, false, true)?;
        self.version[r as usize] += 1;
        self.temps.push(r)?;
        Ok(r)
    }
    fn result(&self, id: u32) -> Value {
        Value::from_words(self.t.nodes[id as usize])
    }

    fn expr(&mut self, root: u32, out: Option<u8>) -> Check<Value> {
        while self.evaluated <= root as usize {
            let i = self.evaluated;
            let [kind, a, b, c] = self.t.nodes[i];
            let dest = if i == root as usize { out } else { None };
            if kind != parse::IF {
                self.t.fault = Span(a).start();
            }
            let name = Span(a).bytes(self.t.src);
            let value = match kind {
                parse::NAME => self.value(Span(a))?,
                parse::INDEX => {
                    let column = self.value(Span(a))?;
                    let region = col(column)?;
                    let v = self.result(b);
                    ensure(v.1.unwrap_or(Long).index(), "index width")?;
                    let idx_reg = self.scalar(v)?;
                    let dst = self.reg(true)?;
                    self.emit(OpV3::ScalarLoad { dst, region, idx_reg })?;
                    Value(Reg(dst), column.1)
                }
                parse::BINARY => self.binary(name, self.result(b), self.result(c), dest)?,
                parse::IF => self.select(self.result(a), self.result(b), self.result(c), dest)?,
                parse::CALL => {
                    ensure(a >> 31 == 0 && c <= 2, "invalid call")?;
                    let mut vs = [Value(Imm(0), None); 2];
                    if c > 0 {
                        vs[0] = self.result(b);
                    }
                    if c > 1 {
                        vs[1] = self.result(self.t.args[b as usize] as u32);
                    }
                    self.call(name, &vs[..c as usize], dest)?
                }
                _ => return Err("expression"),
            };
            self.t.nodes[i] = value.to_words();
            self.evaluated += 1;
        }
        Ok(self.result(root))
    }
    fn select(&mut self, c: Value, t: Value, f: Value, out: Option<u8>) -> Check<Value> {
        same(t, f)?;
        let ty = t.1.or(f.1).unwrap_or(Long);
        if let Col(cond) = c.0 {
            let dst = self.target(ty, cond, out)?;
            let (t, f) = (col(t)?, col(f)?);
            ensure(
                [t, f]
                    .iter()
                    .all(|&r| self.shape[r as usize] == self.shape[dst as usize]),
                "if branch shape",
            )?;
            self.emit(OpV3::Select { dst, cond, t, f })?;
            Ok(Value(Col(dst), Some(ty)))
        } else {
            let cond = self.scalar(c)?;
            let t = self.scalar(t)?;
            let f = self.scalar(f)?;
            let dst = self.reg(true)?;
            self.emit(OpV3::SetSelect { dst, cond, t, f })?;
            Ok(Value(Reg(dst), Some(ty)))
        }
    }
    fn call(&mut self, op: &[u8], vs: &[Value], out: Option<u8>) -> Check<Value> {
        match (op, vs) {
            (b"iota", []) => {
                let dst = out.ok_or("iota destination")?;
                let ty = self.p.types[dst as usize];
                ensure(ty.index(), "iota type")?;
                self.emit(OpV3::Iota { dst })?;
                Ok(Value(Col(dst), Some(ty)))
            }
            (b"fill", [v]) => {
                let dst = out.ok_or("fill destination")?;
                let t = Some(self.p.types[dst as usize]);
                same(Value(Col(dst), t), *v)?;
                ensure(matches!(v.0, Reg(_) | Imm(_)), "fill scalar")?;
                self.emit(OpV3::Fill { dst, val: v.0 })?;
                Ok(Value(Col(dst), t))
            }
            // Signed Q16.16 bits in i64 columns. Keep explicit
            // numeric casts between fixed and integer types illegal.
            (b"q16_mul", [a, b]) => {
                ensure(a.1 == Some(Long) && matches!(a.0, Col(_)), "q16_mul i64 column")?;
                self.binary(b"q16_mul", *a, *b, out)
            }
            (b"max" | b"min", [a, b]) => self.binary(op, *a, *b, out),
            (b"u32" | b"i64" | b"u8", [a]) => {
                let t = match op {
                    b"u32" => Word,
                    b"u8" => Byte,
                    _ => Long,
                };
                ensure(a.1 != Some(Fixed), "fixed cast")?;
                if let Col(src) = a.0 {
                    let dst = self.target(t, src, out)?;
                    self.emit(OpV3::MapUn {
                        dst,
                        src,
                        op: UnOpV1::Copy,
                    })?;
                    Ok(Value(Col(dst), Some(t)))
                } else {
                    let x = self.scalar(*a)?;
                    let dst = self.reg(true)?;
                    self.emit(OpV3::SetBinImm {
                        dst,
                        a: x,
                        imm: block_ir_v3::norm(t.width(), -1),
                        op: BinOpV1::And,
                    })?;
                    Ok(Value(Reg(dst), Some(t)))
                }
            }
            (b"len", [v]) => {
                let dst = self.reg(true)?;
                self.emit(OpV3::SetRegionLen {
                    dst,
                    region: col(*v)?,
                })?;
                Ok(Value(Reg(dst), Some(Long)))
            }
            (s, [v]) if s.starts_with(b"reduce_") => {
                let dst_reg = self.reg(true)?;
                self.emit(OpV3::Reduce {
                    dst_reg,
                    src: col(*v)?,
                    op: red(&s[7..])?,
                })?;
                Ok(Value(Reg(dst_reg), Some(Long)))
            }
            (b"scan_add", [v]) => {
                let src = col(*v)?;
                let dst = self.target(v.1.ok_or("column type")?, src, out)?;
                self.emit(OpV3::Scan {
                    dst,
                    src,
                    op: RedOp::Add,
                    inclusive: false,
                    reverse: false,
                })?;
                Ok(Value(Col(dst), v.1))
            }
            (b"gather", [a, b]) => {
                let table = col(*a)?;
                let idx = col(*b)?;
                ensure(b.1.ok_or("column type")?.index(), "gather index")?;
                let dst = self.target(a.1.ok_or("column type")?, idx, out)?;
                self.emit(OpV3::Gather { dst, table, idx })?;
                Ok(Value(Col(dst), a.1))
            }
            (b"compact", [a, b]) => {
                ensure(!self.in_loop, "repeat shape change")?;
                let src = col(*a)?;
                let mask = col(*b)?;
                let dst = out.ok_or("compact destination")?;
                let Shape::Full(n) = self.shape[src as usize] else {
                    return Err("compact source length");
                };
                ensure(
                    self.shape[mask as usize] == Shape::Full(n) && self.shape[dst as usize] == Shape::Full(n),
                    "compact length",
                )?;
                let dst_len_reg = self.reg(true)?;
                self.emit(OpV3::Compact {
                    dst,
                    src,
                    mask,
                    dst_len_reg,
                })?;
                self.shape[dst as usize] = Shape::Filter(n, mask, self.version[mask as usize]);
                Ok(Value(Col(dst), a.1))
            }
            _ => Err("invalid call"),
        }
    }
    fn binary(&mut self, s: &[u8], a: Value, b: Value, out: Option<u8>) -> Check<Value> {
        if !matches!(s, b"<<" | b">>") {
            same(a, b)?;
            same(b, a)?;
        }
        let ty = a.1.or(b.1).unwrap_or(Long);
        let (op, invert) = match s {
            b"q16_mul" => (BinOpV1::Q16MulWide, false),
            b"+" => (BinOpV1::Add, false),
            b"-" => (BinOpV1::Sub, false),
            b"*" => (
                if ty == Fixed {
                    BinOpV1::Q16MulWide
                } else {
                    BinOpV1::Mul
                },
                false,
            ),
            b"/" if ty != Fixed => (BinOpV1::DivS, false),
            b"%" if ty != Fixed => (BinOpV1::RemS, false),
            b"<<" => (BinOpV1::Shl, false),
            b">>" => (if ty == Long { BinOpV1::ShrS } else { BinOpV1::ShrU }, false),
            b"&" | b"&&" => (BinOpV1::And, false),
            b"|" | b"||" => (BinOpV1::Or, false),
            b"^" => (BinOpV1::Xor, false),
            b"<" => (BinOpV1::LtS, false),
            b"<=" => (BinOpV1::LeS, false),
            b">" => (BinOpV1::LeS, true),
            b">=" => (BinOpV1::LtS, true),
            b"==" => (BinOpV1::Eq, false),
            b"!=" => (BinOpV1::Ne, false),
            b"max" => (BinOpV1::MaxS, false),
            b"min" => (BinOpV1::MinS, false),
            _ => return Err("operator"),
        };
        if matches!(s, b"<<" | b">>") {
            ensure(matches!(b.0, Imm(0..=63) | Reg(_)), "shift amount")?;
        }
        let t = if matches!(op, BinOpV1::LtS | BinOpV1::LeS | BinOpV1::Eq | BinOpV1::Ne) {
            Word
        } else {
            ty
        };
        if let Col(left) = a.0 {
            let dst = self.target(t, left, out)?;
            if let Col(r) = b.0 {
                ensure(
                    self.shape[left as usize] == self.shape[r as usize],
                    "operand length",
                )?;
            }
            self.emit(match b.0 {
                Imm(imm) => OpV3::MapBinImm {
                    dst,
                    a: left,
                    imm,
                    op,
                },
                Reg(reg) => OpV3::MapBinReg {
                    dst,
                    a: left,
                    reg,
                    op,
                },
                b => OpV3::MapBin { dst, a: left, b, op },
            })?;
            if invert {
                self.emit(OpV3::MapUn {
                    dst,
                    src: dst,
                    op: UnOpV1::LogNot,
                })?;
            }
            Ok(Value(Col(dst), Some(t)))
        } else {
            let a = self.scalar(a)?;
            let dst = self.reg(true)?;
            // Keep the canonical mask-immediate form for explicit casts.
            let k = match b.0 {
                Imm(imm) if op != BinOpV1::And || !matches!(imm, -1 | 255 | 4294967295) => {
                    OpV3::SetBinImm { dst, a, imm, op }
                }
                _ => OpV3::SetBin {
                    dst,
                    a,
                    b: self.scalar(b)?,
                    op,
                },
            };
            self.emit(k)?;
            if invert {
                self.emit(OpV3::SetUn {
                    dst,
                    src: dst,
                    op: UnOpV1::LogNot,
                })?;
            }
            Ok(Value(Reg(dst), Some(t)))
        }
    }
    fn reset(&mut self) -> Check<()> {
        self.temp = 0;
        self.t.used = 0;
        self.evaluated = 0;
        for i in 0..self.temps.n {
            self.free.push(self.temps.items[i])?;
        }
        self.temps.n = 0;
        Ok(())
    }
    fn assign(&mut self, name: Span, fresh: bool) -> Check<()> {
        let mut hint = None;
        let mut local_array = false;
        if fresh && self.t.eat(":") {
            let t = self.t.ty()?;
            if self.t.eat("[") {
                let n = self.size()?;
                self.t.need("]")?;
                let r = self.region(name, t, n, false, true)?;
                local_array = true;
                self.put(
                    name,
                    Var {
                        read: Value(Col(r), Some(t)),
                        ready: false,
                        write: Some(r),
                    },
                )?;
            } else {
                hint = Some(t);
            }
        }
        if fresh && !local_array {
            let reg = self.reg(false)?;
            self.put(
                name,
                Var {
                    read: Value(Reg(reg), hint),
                    ready: false,
                    write: Some(reg),
                },
            )?;
        }
        let slot = self.find(name).ok_or("undeclared destination")?;
        let var = Var::from_words(self.vars[slot]);
        let d = var.write.ok_or("read-only destination")?;
        let array = matches!(var.read.0, Col(_));
        if self.t.eat("[") {
            ensure(
                array && var.ready && col(var.read)? == d,
                "store requires initialized RW",
            )?;
            let x = self.t.expr(0, 0)?;
            self.t.need("]")?;
            self.t.need("=")?;
            let e = self.t.expr(0, 0)?;
            let index = self.expr(x, None)?;
            ensure(index.1.unwrap_or(Long).index(), "store index width")?;
            let idx_reg = self.scalar(index)?;
            let val = self.expr(e, None)?;
            same(var.read, val)?;
            let val_reg = self.scalar(val)?;
            self.emit(OpV3::ScalarStore {
                region: d,
                idx_reg,
                val_reg,
            })?;
            self.version[d as usize] += 1;
            return Ok(());
        }
        self.t.need("=")?;
        let e = self.t.expr(0, 0)?;
        let v = self.expr(e, array.then_some(d))?;
        same(var.read, v)?;
        let value = if array {
            if let Some(s) = self.vector {
                ensure(self.shape[d as usize] == s, "vector loop shape")?;
            }
            let src = col(v)?;
            if src != d {
                ensure(self.shape[src as usize] == self.shape[d as usize], "copy length")?;
                self.emit(OpV3::Copy { dst: d, src })?;
            }
            self.version[d as usize] += 1;
            Value(Col(d), var.read.1)
        } else {
            match v.0 {
                Imm(val) => self.emit(OpV3::Const { dst: d, val })?,
                Reg(src) => self.emit(OpV3::Move { dst: d, src })?,
                _ => return Err("expected scalar"),
            }
            Value(Reg(d), var.read.1.or(v.1).or(Some(Long)))
        };
        self.vars[slot] = Var {
            read: value,
            write: Some(d),
            ready: true,
        }
        .to_words(Span(self.vars[slot][0] as u32));
        Ok(())
    }
    fn bulk(&mut self, s: &[u8]) -> Check<()> {
        self.t.need("(")?;
        let mut vs = [Value(Imm(0), None); 4];
        let mut n = 0;
        loop {
            let e = self.t.expr(0, 0)?;
            ensure(n < 4, "bulk operation")?;
            vs[n] = self.expr(e, None)?;
            n += 1;
            if self.t.eat(")") {
                break;
            }
            self.t.need(",")?;
        }
        let args = &vs[..n];
        match (s, args) {
            (b"sort_by", [a, b, ..]) if args.len() <= 3 => {
                ensure(
                    !self.in_loop && a.1.unwrap_or(Byte).index() && b.1.unwrap_or(Byte).index(),
                    "sort widths or nesting",
                )?;
                let key = col(*a)?;
                let tag = col(*b)?;
                let payload = args.get(2).copied().map(col).transpose()?;
                let mut used = 0u32;
                for r in [Some(key), Some(tag), payload].into_iter().flatten() {
                    ensure(
                        r >= 16 && used & (1 << r) == 0 && self.shape[r as usize] == self.shape[key as usize],
                        "sort alias or live length",
                    )?;
                    used |= 1 << r;
                    self.version[r as usize] += 1;
                }
                self.p.push(
                    StmtSlot::Sort(block_ir_v3::SortBy { key, tag, payload }),
                    self.line,
                )?;
            }
            (b"scatter" | b"scatter_add" | b"scatter_fetch_add", [a, b, v, ..])
                if args.len() == if s == b"scatter_fetch_add" { 4 } else { 3 } =>
            {
                let dst = col(*a)?;
                let idx = col(*b)?;
                let val = v.0;
                ensure(b.1.ok_or("column type")?.index(), "scatter index")?;
                same(*a, *v)?;
                if let Col(r) = val {
                    ensure(
                        self.shape[r as usize] == self.shape[idx as usize],
                        "scatter length",
                    )?;
                }
                let k = if s == b"scatter_fetch_add" {
                    let prev_dst = col(args[3])?;
                    ensure(
                        a.1.ok_or("column type")?.index()
                            && args[3].1 == Some(Long)
                            && self.shape[prev_dst as usize] == self.shape[idx as usize],
                        "fetch widths or lengths",
                    )?;
                    self.version[prev_dst as usize] += 1;
                    if let Imm(imm) = val {
                        OpV3::ScatterFetchAddImm {
                            dst,
                            idx,
                            imm,
                            prev_dst,
                        }
                    } else {
                        OpV3::ScatterFetchAdd {
                            dst,
                            idx,
                            val,
                            prev_dst,
                        }
                    }
                } else if s == b"scatter_add" {
                    if let Imm(imm) = val {
                        OpV3::ScatterAddImm { dst, idx, imm }
                    } else {
                        OpV3::ScatterCombine {
                            dst,
                            idx,
                            val,
                            op: RedOp::Add,
                        }
                    }
                } else {
                    OpV3::Scatter { dst, idx, val }
                };
                self.emit(k)?;
                self.version[dst as usize] += 1;
            }
            _ => return Err("bulk operation"),
        }
        Ok(())
    }

    // Release locals in name order. This preserves the old allocator's
    // order when several same-shaped scratch columns leave a scope.
    fn leave_scope(&mut self, base: usize) -> Check<()> {
        while self.nvars > base {
            let mut first = base;
            for j in base + 1..self.nvars {
                if Span(self.vars[j][0] as u32).bytes(self.t.src)
                    < Span(self.vars[first][0] as u32).bytes(self.t.src)
                {
                    first = j;
                }
            }
            if let Col(r) = Var::from_words(self.vars[first]).read.0 {
                self.free.push(r)?;
            }
            self.nvars -= 1;
            self.vars.swap(first, self.nvars);
        }
        Ok(())
    }
    fn mark_statement(&mut self) {
        let start = self.t.span().start();
        for &b in &self.t.src[self.line_cursor..start] {
            self.line_count += u16::from(b == b'\n');
        }
        self.line_cursor = start;
        self.line = self.line_count;
        self.t.fault = start;
    }
    // Repeats cannot nest. The entry bindings fit a single undo buffer.
    // A zero-trip loop cannot initialize an outer variable or change its binding.
    fn repeat(&mut self, depth: u8) -> Check<()> {
        ensure(!self.in_loop && self.vector.is_none(), "nested repeat")?;
        self.t.need("up")?;
        self.t.need("to")?;
        let fuel = self.size()? as u32;
        ensure(fuel > 0, "zero fuel")?;
        self.t.need("while")?;
        self.t.need("(")?;
        let n = self.t.id()?;
        self.t.need(")")?;
        let Value(Reg(cond), Some(Long | Word)) = self.value(n)? else {
            return Err("condition register");
        };
        let start = self.p.n_ops;
        let line = self.line;
        ensure(self.nvars <= MAX_UNDO, "undo limit")?;
        for i in 0..self.nvars {
            self.undo[i][..6].copy_from_slice(&self.vars[i]);
        }
        self.in_loop = true;
        self.body(depth + 1)?;
        self.in_loop = false;
        for i in 0..self.nvars {
            let mut words = [0; 6];
            words.copy_from_slice(&self.undo[i][..6]);
            let before = Var::from_words(words);
            let after = Var::from_words(self.vars[i]);
            ensure(
                before.ready == after.ready && before.read.0 == after.read.0,
                "conditional initialization",
            )?;
        }
        let end = self.p.n_ops;
        ensure(start < end, "empty repeat")?;
        self.p.push(
            StmtSlot::Loop {
                cond_reg: cond,
                fuel,
                start,
                end,
            },
            line,
        )
    }
    fn body(&mut self, depth: u8) -> Check<()> {
        ensure(depth < 16, "scope nesting")?;
        self.t.need("{")?;
        let previous = self.nvars;
        let start = self.next;
        while !self.t.eat("}") {
            self.reset()?;
            self.mark_statement();
            if self.t.peek() == b"{" {
                self.body(depth + 1)?;
                continue;
            }
            if self.t.eat("for") {
                ensure(self.vector.is_none(), "nested vector")?;
                self.t.need("each")?;
                let _row = self.t.id()?;
                self.t.need("in")?;
                let n = self.t.id()?;
                let r = col(self.value(n)?)?;
                self.vector = Some(self.shape[r as usize]);
                self.body(depth + 1)?;
                self.vector = None;
                continue;
            }
            if self.t.eat("repeat") {
                self.repeat(depth)?;
                continue;
            }
            if self.t.eat("export") {
                ensure(depth == 0, "nested export")?;
                let e = self.t.expr(0, 0)?;
                let v = self.expr(e, None)?;
                let src = self.scalar(v)?;
                self.emit(OpV3::ExportScalar { src })?;
                self.t.need(";")?;
                ensure(self.t.peek() == b"}", "export must finish beat")?;
                continue;
            }
            let fresh = self.t.eat("let");
            let name = self.t.id()?;
            if !fresh && self.t.peek() == b"(" {
                self.bulk(name.bytes(self.t.src))?;
            } else {
                self.assign(name, fresh)?;
            }
            self.t.need(";")?;
        }
        self.reset()?;
        if depth > 0 {
            self.leave_scope(previous)?;
            self.next = start;
        }
        Ok(())
    }
    fn program(&mut self) -> Check<()> {
        while !self.t.eat("beat") {
            self.def()?;
        }
        self.p.name = self.t.id()?;
        for i in 0..self.p.n_tables {
            let r = self.p.tables[i].0;
            if self.p.carry[..self.p.n_carry].iter().any(|&v| v == r) {
                continue;
            }
            let name = self.p.names[r as usize];
            let dst = self.region(
                name,
                self.p.types[r as usize],
                self.p.layout.cap[r as usize],
                false,
                false,
            )?;
            let j = self.find(name).ok_or("missing successor")?;
            let mut v = Var::from_words(self.vars[j]);
            v.write = Some(dst);
            self.vars[j] = v.to_words(name);
            self.p.tables[i].1 = Some(dst);
        }
        self.p.outputs = self.p.rw();
        ensure(
            self.p.snapshot() <= 16 && self.p.rw() + 2 * self.p.snapshot() <= 48,
            "snapshot limit",
        )?;
        self.body(0)?;
        ensure(
            self.t.peek().is_empty()
                && matches!(
                    self.p.statement(self.p.len().saturating_sub(1)),
                    Some(Statement::Straight(OpV3::ExportScalar { .. }))
                ),
            "beat must export",
        )?;
        for r in 16..16 + self.p.outputs {
            let j = self.find(self.p.names[r]).ok_or("missing successor")?;
            let v = Var::from_words(self.vars[j]);
            ensure(v.ready && col(v.read)? as usize == r, "missing successor")?;
        }
        Ok(())
    }
}

pub fn lower<'a>(bytes: &[u8], scratch: &'a mut Scratch<'_>) -> Result<Program<'a>, CompileErr> {
    scratch.expected = "";
    let (src, n) = lex::scan(bytes, scratch.tok)?;
    let mut b = Builder {
        t: Tokens {
            src,
            tokens: &scratch.tok[..n],
            nodes: scratch.expr,
            args: scratch.args,
            expected: &mut scratch.expected,
            at: 0,
            used: 0,
            fault: 0,
        },
        p: Program::new(scratch.ops, scratch.stmt),
        vars: scratch.vars,
        undo: scratch.undo,
        nvars: 0,
        evaluated: 0,
        line: 1,
        line_cursor: 0,
        line_count: 1,
        free: Regions::default(),
        temps: Regions::default(),
        next: 0,
        temp: 0,
        shape: [Shape::Full(0); 32],
        version: [0; 32],
        vector: None,
        in_loop: false,
    };
    match b.program() {
        Err(msg) => Err(lex::location(bytes, b.t.fault, msg)),
        Ok(()) => Ok(b.p),
    }
}
