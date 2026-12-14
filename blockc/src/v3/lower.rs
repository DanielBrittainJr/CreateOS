use super::*;
use syntax::{literal, Expr, Tokens};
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
struct Builder<'a> {
    t: Tokens<'a>,
    p: Program,
    vars: BTreeMap<String, Var>,
    next: u8,
    temp: u8,
    shape: [Shape; 32],
    version: [usize; 32],
    free: Vec<u8>,
    temps: Vec<u8>,
    vector: Option<Shape>,
    in_loop: bool,
}
fn col(v: Value) -> Result<u8> {
    if let Value(Col(r), _) = v {
        Ok(r)
    } else {
        Err("column required".into())
    }
}
fn same(a: Value, b: Value) -> Result<()> {
    ensure(
        a.1.is_none() || b.1.is_none() || a.1 == b.1,
        "width mismatch",
    )?;
    if let (Some(t), Imm(n)) = (a.1, b.0) {
        ensure(ir::norm(t.width(), n) == n, "literal out of range")?;
    }
    Ok(())
}
fn red(s: &str) -> Result<RedOp> {
    match s {
        "add" => Ok(RedOp::Add),
        "xor" => Ok(RedOp::Xor),
        "or" => Ok(RedOp::Or),
        "and" => Ok(RedOp::And),
        "mul" => Ok(RedOp::Mul),
        "min" => Ok(RedOp::MinS),
        "max" => Ok(RedOp::MaxS),
        _ => Err("invalid reduction".into()),
    }
}
impl Builder<'_> {
    fn put(&mut self, name: String, v: Var) -> Result<()> {
        ensure(self.vars.insert(name, v).is_none(), "duplicate name")
    }
    fn value(&self, name: &str) -> Result<Value> {
        if let Some(v) = self.vars.get(name) {
            ensure(v.ready, "uninitialized variable")?;
            Ok(v.read)
        } else {
            let (n, t) = literal(name)?;
            Ok(Value(Imm(n), t))
        }
    }
    fn size(&mut self) -> Result<u16> {
        ensure(self.t.peek() != "-", "constant outside 0..4096")?;
        let n = self.t.take()?;
        match self.value(n)? {
            Value(Imm(i), None) if (0..=4096).contains(&i) => Ok(i as u16),
            _ => Err("constant outside 0..4096".into()),
        }
    }
    fn region(&mut self, name: &str, t: Ty, n: u16, ro: bool, scratch: bool) -> Result<u8> {
        if scratch {
            if let Some(j) = self.free.iter().position(|&r| {
                self.p.types[r as usize] == t && self.shape[r as usize] == Shape::Full(n)
            }) {
                let r = self.free.swap_remove(j);
                self.p.names[r as usize] = name.into();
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
        self.p.names[r] = name.into();
        self.p.types[r] = t;
        self.p.layout.elem[r] = t.width();
        self.p.layout.cap[r] = n;
        self.shape[r] = Shape::Full(n);
        Ok(r as u8)
    }
    fn reg(&mut self, temporary: bool) -> Result<u8> {
        ensure(self.next + self.temp < 32, "scalar register limit")?;
        if temporary {
            self.temp += 1;
            Ok(32 - self.temp)
        } else {
            self.next += 1;
            Ok(self.next - 1)
        }
    }
    fn emit(&mut self, k: Op) -> Result<()> {
        ensure(ir::check(&self.p.layout, k), "IR permission or alias")?;
        self.p.ops.push(Node::One(k));
        Ok(())
    }
    fn scalar(&mut self, v: Value) -> Result<u8> {
        match v.0 {
            Reg(x) => Ok(x),
            Imm(val) => {
                let dst = self.reg(true)?;
                self.emit(Op::Const { dst, val })?;
                Ok(dst)
            }
            _ => Err("scalar required".into()),
        }
    }
    fn def(&mut self) -> Result<()> {
        let kind = self.t.take()?;
        let name = self.t.id()?;
        if kind == "const" {
            self.t.need("=")?;
            let v = literal(self.t.take()?)?;
            self.put(
                name,
                Var {
                    read: Value(Imm(v.0), v.1),
                    ready: true,
                    write: None,
                },
            )?;
        } else if kind == "carry" {
            let x = col(self.value(&name)?)?;
            let table = self
                .p
                .tables
                .iter_mut()
                .find(|(r, _)| *r == x)
                .ok_or("carry requires table")?;
            ensure(
                table.1.is_none() && !self.p.carry.contains(&x),
                "duplicate carry",
            )?;
            self.p.carry.push(x);
        } else {
            ensure(matches!(kind, "table" | "input" | "output"), "declaration")?;
            self.t.need(":")?;
            let ty = self.t.ty()?;
            self.t.need("[")?;
            let n = self.size()?;
            self.t.need("]")?;
            let r = self.region(&name, ty, n, kind != "output", false)?;
            if kind == "table" {
                self.p.tables.push((r, None));
            }
            self.put(
                name,
                Var {
                    read: Value(Col(r), Some(ty)),
                    write: (kind == "output").then_some(r),
                    ready: kind != "output",
                },
            )?;
        }
        self.t.need(";")
    }
    fn target(&mut self, ty: Ty, src: u8, dst: Option<u8>) -> Result<u8> {
        let s = self.shape[src as usize];
        if let Some(d) = dst {
            ensure(self.shape[d as usize] == s, "length mismatch")?;
            return Ok(d);
        }
        let Shape::Full(n) = s else {
            return Err("temporary needs fixed length".into());
        };
        let r = self.region("$tmp", ty, n, false, true)?;
        self.version[r as usize] += 1;
        self.temps.push(r);
        Ok(r)
    }
    fn expr(&mut self, e: &Expr, out: Option<u8>) -> Result<Value> {
        match e {
            Expr::Name(s) => self.value(s),
            Expr::Index(s, x) => {
                let a = self.value(s)?;
                let region = col(a)?;
                let v = self.expr(x, None)?;
                ensure(v.1.unwrap_or(Long).index(), "index width")?;
                let idx_reg = self.scalar(v)?;
                let dst = self.reg(true)?;
                self.emit(Op::ScalarLoad {
                    dst,
                    region,
                    idx_reg,
                })?;
                Ok(Value(Reg(dst), a.1))
            }
            Expr::Bin(op, a, b) => {
                let a = self.expr(a, None)?;
                let b = self.expr(b, None)?;
                self.binary(op, a, b, out)
            }
            Expr::If(c, t, f) => {
                let c = self.expr(c, None)?;
                let t = self.expr(t, None)?;
                let f = self.expr(f, None)?;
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
                    self.emit(Op::Select { dst, cond, t, f })?;
                    Ok(Value(Col(dst), Some(ty)))
                } else {
                    let cond = self.scalar(c)?;
                    let t = self.scalar(t)?;
                    let f = self.scalar(f)?;
                    let dst = self.reg(true)?;
                    self.emit(Op::SetSelect { dst, cond, t, f })?;
                    Ok(Value(Reg(dst), Some(ty)))
                }
            }
            Expr::Call(op, args) => {
                let vs = args
                    .iter()
                    .map(|x| self.expr(x, None))
                    .collect::<Result<Vec<_>>>()?;
                match (op.as_str(), vs.as_slice()) {
                    ("iota", []) => {
                        let dst = out.ok_or("iota destination")?;
                        let ty = self.p.types[dst as usize];
                        ensure(ty.index(), "iota type")?;
                        self.emit(Op::Iota { dst })?;
                        Ok(Value(Col(dst), Some(ty)))
                    }
                    ("fill", [v]) => {
                        let dst = out.ok_or("fill destination")?;
                        let t = Some(self.p.types[dst as usize]);
                        same(Value(Col(dst), t), *v)?;
                        ensure(matches!(v.0, Reg(_) | Imm(_)), "fill scalar")?;
                        self.emit(Op::Fill { dst, val: v.0 })?;
                        Ok(Value(Col(dst), t))
                    }
                    // Signed Q16.16 bits in i64 columns. Keep explicit
                    // numeric casts between fixed and integer types illegal.
                    ("q16_mul", [a, b]) => {
                        ensure(a.1 == Some(Long) && matches!(a.0, Col(_)), "q16_mul i64 column")?;
                        self.binary("q16_mul", *a, *b, out)
                    }
                    ("max" | "min", [a, b]) => self.binary(op, *a, *b, out),
                    ("u32" | "i64" | "u8", [a]) => {
                        let t = match op.as_str() {
                            "u32" => Word,
                            "u8" => Byte,
                            _ => Long,
                        };
                        ensure(a.1 != Some(Fixed), "fixed cast")?;
                        if let Col(src) = a.0 {
                            let dst = self.target(t, src, out)?;
                            self.emit(Op::MapUn {
                                dst,
                                src,
                                op: Un::Copy,
                            })?;
                            Ok(Value(Col(dst), Some(t)))
                        } else {
                            let x = self.scalar(*a)?;
                            let dst = self.reg(true)?;
                            self.emit(Op::SetBinImm {
                                dst,
                                a: x,
                                imm: ir::norm(t.width(), -1),
                                op: Bin::And,
                            })?;
                            Ok(Value(Reg(dst), Some(t)))
                        }
                    }
                    ("len", [v]) => {
                        let dst = self.reg(true)?;
                        self.emit(Op::SetRegionLen {
                            dst,
                            region: col(*v)?,
                        })?;
                        Ok(Value(Reg(dst), Some(Long)))
                    }
                    (s, [v]) if s.starts_with("reduce_") => {
                        let dst_reg = self.reg(true)?;
                        self.emit(Op::Reduce {
                            dst_reg,
                            src: col(*v)?,
                            op: red(&s[7..])?,
                        })?;
                        Ok(Value(Reg(dst_reg), Some(Long)))
                    }
                    ("scan_add", [v]) => {
                        let src = col(*v)?;
                        let dst = self.target(v.1.unwrap(), src, out)?;
                        self.emit(Op::Scan {
                            dst,
                            src,
                            op: RedOp::Add,
                            inclusive: false,
                            reverse: false,
                        })?;
                        Ok(Value(Col(dst), v.1))
                    }
                    ("gather", [a, b]) => {
                        let table = col(*a)?;
                        let idx = col(*b)?;
                        ensure(b.1.unwrap().index(), "gather index")?;
                        let dst = self.target(a.1.unwrap(), idx, out)?;
                        self.emit(Op::Gather { dst, table, idx })?;
                        Ok(Value(Col(dst), a.1))
                    }
                    ("compact", [a, b]) => {
                        ensure(!self.in_loop, "repeat shape change")?;
                        let src = col(*a)?;
                        let mask = col(*b)?;
                        let dst = out.ok_or("compact destination")?;
                        let Shape::Full(n) = self.shape[src as usize] else {
                            return Err("compact source length".into());
                        };
                        ensure(
                            self.shape[mask as usize] == Shape::Full(n)
                                && self.shape[dst as usize] == Shape::Full(n),
                            "compact length",
                        )?;
                        let dst_len_reg = self.reg(true)?;
                        self.emit(Op::Compact {
                            dst,
                            src,
                            mask,
                            dst_len_reg,
                        })?;
                        self.shape[dst as usize] =
                            Shape::Filter(n, mask, self.version[mask as usize]);
                        Ok(Value(Col(dst), a.1))
                    }
                    _ => Err(format!("invalid call {op}")),
                }
            }
        }
    }
    fn binary(&mut self, s: &str, a: Value, b: Value, out: Option<u8>) -> Result<Value> {
        if !matches!(s, "<<" | ">>") {
            same(a, b)?;
            same(b, a)?;
        }
        let ty = a.1.or(b.1).unwrap_or(Long);
        let (op, invert) = match s {
            "q16_mul" => (Bin::Q16MulWide, false),
            "+" => (Bin::Add, false),
            "-" => (Bin::Sub, false),
            "*" => (
                if ty == Fixed {
                    Bin::Q16MulWide
                } else {
                    Bin::Mul
                },
                false,
            ),
            "/" if ty != Fixed => (Bin::DivS, false),
            "%" if ty != Fixed => (Bin::RemS, false),
            "<<" => (Bin::Shl, false),
            ">>" => (if ty == Long { Bin::ShrS } else { Bin::ShrU }, false),
            "&" | "&&" => (Bin::And, false),
            "|" | "||" => (Bin::Or, false),
            "^" => (Bin::Xor, false),
            "<" => (Bin::LtS, false),
            "<=" => (Bin::LeS, false),
            ">" => (Bin::LeS, true),
            ">=" => (Bin::LtS, true),
            "==" => (Bin::Eq, false),
            "!=" => (Bin::Ne, false),
            "max" => (Bin::MaxS, false),
            "min" => (Bin::MinS, false),
            _ => return Err("operator".into()),
        };
        if matches!(s, "<<" | ">>") {
            ensure(matches!(b.0, Imm(0..=63) | Reg(_)), "shift amount")?;
        }
        let t = if matches!(op, Bin::LtS | Bin::LeS | Bin::Eq | Bin::Ne) {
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
                Imm(imm) => Op::MapBinImm {
                    dst,
                    a: left,
                    imm,
                    op,
                },
                Reg(reg) => Op::MapBinReg {
                    dst,
                    a: left,
                    reg,
                    op,
                },
                b => Op::MapBin {
                    dst,
                    a: left,
                    b,
                    op,
                },
            })?;
            if invert {
                self.emit(Op::MapUn {
                    dst,
                    src: dst,
                    op: Un::LogNot,
                })?;
            }
            Ok(Value(Col(dst), Some(t)))
        } else {
            let a = self.scalar(a)?;
            let dst = self.reg(true)?;
            // Keep the canonical mask-immediate form for explicit casts.
            let k = match b.0 {
                Imm(imm) if op != Bin::And || !matches!(imm, -1 | 255 | 4294967295) => {
                    Op::SetBinImm { dst, a, imm, op }
                }
                _ => Op::SetBin {
                    dst,
                    a,
                    b: self.scalar(b)?,
                    op,
                },
            };
            self.emit(k)?;
            if invert {
                self.emit(Op::SetUn {
                    dst,
                    src: dst,
                    op: Un::LogNot,
                })?;
            }
            Ok(Value(Reg(dst), Some(t)))
        }
    }
    fn reset(&mut self) {
        self.temp = 0;
        self.free.append(&mut self.temps);
    }
    fn assign(&mut self, name: String, fresh: bool) -> Result<()> {
        let mut hint = None;
        let mut local_array = false;
        if fresh && self.t.eat(":") {
            let t = self.t.ty()?;
            if self.t.eat("[") {
                let n = self.size()?;
                self.t.need("]")?;
                let r = self.region(&name, t, n, false, true)?;
                local_array = true;
                self.put(
                    name.clone(),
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
                name.clone(),
                Var {
                    read: Value(Reg(reg), hint),
                    ready: false,
                    write: Some(reg),
                },
            )?;
        }
        let var = *self.vars.get(&name).ok_or("undeclared destination")?;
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
            let index = self.expr(&x, None)?;
            ensure(index.1.unwrap_or(Long).index(), "store index width")?;
            let idx_reg = self.scalar(index)?;
            let val = self.expr(&e, None)?;
            same(var.read, val)?;
            let val_reg = self.scalar(val)?;
            self.emit(Op::ScalarStore {
                region: d,
                idx_reg,
                val_reg,
            })?;
            self.version[d as usize] += 1;
            return Ok(());
        }
        self.t.need("=")?;
        let e = self.t.expr(0, 0)?;
        let v = self.expr(&e, array.then_some(d))?;
        same(var.read, v)?;
        let value = if array {
            if let Some(s) = self.vector {
                ensure(self.shape[d as usize] == s, "vector loop shape")?;
            }
            let src = col(v)?;
            if src != d {
                ensure(
                    self.shape[src as usize] == self.shape[d as usize],
                    "copy length",
                )?;
                self.emit(Op::Copy { dst: d, src })?;
            }
            self.version[d as usize] += 1;
            Value(Col(d), var.read.1)
        } else {
            match v.0 {
                Imm(val) => self.emit(Op::Const { dst: d, val })?,
                Reg(src) => self.emit(Op::Move { dst: d, src })?,
                _ => return Err("expected scalar".into()),
            }
            Value(Reg(d), var.read.1.or(v.1).or(Some(Long)))
        };
        self.vars.insert(
            name,
            Var {
                read: value,
                write: Some(d),
                ready: true,
            },
        );
        Ok(())
    }
    fn bulk(&mut self, s: &str) -> Result<()> {
        self.t.need("(")?;
        let mut args = vec![];
        loop {
            let e = self.t.expr(0, 0)?;
            args.push(self.expr(&e, None)?);
            if self.t.eat(")") {
                break;
            }
            self.t.need(",")?;
        }
        match (s, args.as_slice()) {
            ("sort_by", [a, b, ..]) if args.len() <= 3 => {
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
                        r >= 16
                            && used & (1 << r) == 0
                            && self.shape[r as usize] == self.shape[key as usize],
                        "sort alias or live length",
                    )?;
                    used |= 1 << r;
                    self.version[r as usize] += 1;
                }
                self.p
                    .ops
                    .push(Node::Sort(ir::SortBy { key, tag, payload }));
            }
            ("scatter" | "scatter_add" | "scatter_fetch_add", [a, b, v, ..])
                if args.len() == if s == "scatter_fetch_add" { 4 } else { 3 } =>
            {
                let dst = col(*a)?;
                let idx = col(*b)?;
                let val = v.0;
                ensure(b.1.unwrap().index(), "scatter index")?;
                same(*a, *v)?;
                if let Col(r) = val {
                    ensure(
                        self.shape[r as usize] == self.shape[idx as usize],
                        "scatter length",
                    )?;
                }
                let k = if s == "scatter_fetch_add" {
                    let prev_dst = col(args[3])?;
                    ensure(
                        a.1.unwrap().index()
                            && args[3].1 == Some(Long)
                            && self.shape[prev_dst as usize] == self.shape[idx as usize],
                        "fetch widths or lengths",
                    )?;
                    self.version[prev_dst as usize] += 1;
                    if let Imm(imm) = val {
                        Op::ScatterFetchAddImm {
                            dst,
                            idx,
                            imm,
                            prev_dst,
                        }
                    } else {
                        Op::ScatterFetchAdd {
                            dst,
                            idx,
                            val,
                            prev_dst,
                        }
                    }
                } else if s == "scatter_add" {
                    if let Imm(imm) = val {
                        Op::ScatterAddImm { dst, idx, imm }
                    } else {
                        Op::ScatterCombine {
                            dst,
                            idx,
                            val,
                            op: RedOp::Add,
                        }
                    }
                } else {
                    Op::Scatter { dst, idx, val }
                };
                self.emit(k)?;
                self.version[dst as usize] += 1;
            }
            _ => return Err("bulk operation".into()),
        }
        Ok(())
    }
    fn body(&mut self, depth: u8) -> Result<()> {
        ensure(depth < 16, "scope nesting")?;
        self.t.need("{")?;
        let previous = self.vars.clone();
        let start = self.next;
        while !self.t.eat("}") {
            self.reset();
            if self.t.peek() == "{" {
                self.body(depth + 1)?;
                continue;
            }
            if self.t.eat("for") {
                ensure(self.vector.is_none(), "nested vector")?;
                self.t.need("each")?;
                let _row = self.t.id()?;
                self.t.need("in")?;
                let n = self.t.id()?;
                let r = col(self.value(&n)?)?;
                self.vector = Some(self.shape[r as usize]);
                self.body(depth + 1)?;
                self.vector = None;
                continue;
            }
            if self.t.eat("repeat") {
                ensure(!self.in_loop && self.vector.is_none(), "nested repeat")?;
                self.t.need("up")?;
                self.t.need("to")?;
                let fuel = self.size()? as u32;
                ensure(fuel > 0, "zero fuel")?;
                self.t.need("while")?;
                self.t.need("(")?;
                let n = self.t.id()?;
                self.t.need(")")?;
                let Value(Reg(cond), Some(Long | Word)) = self.value(&n)? else {
                    return Err("condition register".into());
                };
                let cut = self.p.ops.len();
                self.in_loop = true;
                self.body(depth + 1)?;
                self.in_loop = false;
                let body = self
                    .p
                    .ops
                    .drain(cut..)
                    .map(|o| match o {
                        Node::One(k) => Ok(k),
                        _ => Err("repeat body".to_string()),
                    })
                    .collect::<Result<Vec<_>>>()?;
                ensure(!body.is_empty(), "empty repeat")?;
                self.p.ops.push(Node::Repeat(cond, fuel, body));
                continue;
            }
            if self.t.eat("export") {
                ensure(depth == 0, "nested export")?;
                let e = self.t.expr(0, 0)?;
                let v = self.expr(&e, None)?;
                let src = self.scalar(v)?;
                self.emit(Op::ExportScalar { src })?;
                self.t.need(";")?;
                ensure(self.t.peek() == "}", "export must finish beat")?;
                continue;
            }
            let fresh = self.t.eat("let");
            let name = self.t.id()?;
            if !fresh && self.t.peek() == "(" {
                self.bulk(&name)?;
            } else {
                self.assign(name, fresh)?;
            }
            self.t.need(";")?;
        }
        self.reset();
        if depth > 0 {
            if self.in_loop {
                for (name, v) in &previous {
                    let after = &self.vars[name];
                    ensure(
                        after.ready == v.ready && after.read.0 == v.read.0,
                        "conditional initialization",
                    )?;
                }
            }
            self.vars.retain(|n, v| {
                if previous.contains_key(n) {
                    true
                } else {
                    if let Col(r) = v.read.0 {
                        self.free.push(r);
                    }
                    false
                }
            });
            self.next = start;
        }
        Ok(())
    }
}
pub(super) fn lower(source: &str) -> Result<Program> {
    let mut b = Builder {
        t: Tokens::new(source)?,
        p: Program::new(String::new()),
        vars: BTreeMap::new(),
        next: 0,
        temp: 0,
        shape: [Shape::Full(0); 32],
        version: [0; 32],
        free: vec![],
        temps: vec![],
        vector: None,
        in_loop: false,
    };
    while !b.t.eat("beat") {
        b.def()?;
    }
    b.p.name = b.t.id()?;
    for i in 0..b.p.tables.len() {
        let r = b.p.tables[i].0;
        if b.p.carry.contains(&r) {
            continue;
        }
        let name = b.p.names[r as usize].clone();
        let dst = b.region(
            &name,
            b.p.types[r as usize],
            b.p.layout.cap[r as usize],
            false,
            false,
        )?;
        b.vars.get_mut(&name).unwrap().write = Some(dst);
        b.p.tables[i].1 = Some(dst);
    }
    b.p.outputs = b.p.rw();
    ensure(
        b.p.snapshot() <= 16 && b.p.rw() + 2 * b.p.snapshot() <= 48,
        "snapshot limit",
    )?;
    b.body(0)?;
    ensure(
        b.t.peek().is_empty() && matches!(b.p.ops.last(), Some(Node::One(Op::ExportScalar { .. }))),
        "beat must export",
    )?;
    for r in 16..16 + b.p.outputs {
        let v = b.vars[&b.p.names[r]];
        ensure(v.ready && col(v.read)? as usize == r, "missing successor")?;
    }
    Ok(b.p)
}
