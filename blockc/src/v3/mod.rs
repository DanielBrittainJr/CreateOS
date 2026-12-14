//! Host-only blang. The guest consumes the generated data table.
use block_emit_v3_sem as frame;
use block_ir_v3::{
    self as ir, BinOpV1 as Bin, ElemTypeV3 as Width, LayoutV3, OpV3 as Op, RedOp, Source,
    Statement, UnOpV1 as Un,
};
use std::collections::BTreeMap;
mod apps;
mod checks;
mod lower;
mod oracle;
mod reference;
mod syntax;
mod soldiers;
pub fn emit_soldiers(path: &str) -> Result<()> { soldiers::generate(Some(path)) }
type Result<T> = std::result::Result<T, String>;
fn ensure(ok: bool, why: &str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(why.into())
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Ty {
    Long,
    Fixed,
    Word,
    Byte,
}
use Ty::*;
impl Ty {
    fn width(self) -> Width {
        match self {
            Long | Fixed => Width::I64,
            Word => Width::U32,
            Byte => Width::U8,
        }
    }
    fn bytes(self) -> usize {
        match self {
            Long | Fixed => 8,
            Word => 4,
            Byte => 1,
        }
    }
    fn index(self) -> bool {
        matches!(self, Word | Long)
    }
}
#[derive(Clone)]
enum Node {
    One(Op),
    Repeat(u8, u32, Vec<Op>),
    Sort(ir::SortBy),
}
#[derive(Clone)]
struct Program {
    name: String,
    layout: LayoutV3,
    names: [String; 32],
    types: [Ty; 32],
    tables: Vec<(u8, Option<u8>)>,
    carry: Vec<u8>,
    outputs: usize,
    ops: Vec<Node>,
}
impl Program {
    fn new(name: String) -> Self {
        Self {
            name,
            layout: LayoutV3 {
                elem: [Width::I64; 32],
                cap: [0; 32],
                ro: 0,
                rw: 0,
            },
            names: std::array::from_fn(|_| String::new()),
            types: [Long; 32],
            tables: vec![],
            carry: vec![],
            outputs: 0,
            ops: vec![],
        }
    }
    fn ro(&self) -> usize {
        self.layout.ro.count_ones() as usize
    }
    fn rw(&self) -> usize {
        self.layout.rw.count_ones() as usize
    }
    fn snapshot(&self) -> usize {
        self.ro().max(self.outputs + self.carry.len())
    }
    fn stmts(&self) -> Vec<Statement<'_>> {
        self.ops
            .iter()
            .map(|o| match o {
                Node::One(k) => Statement::Straight(*k),
                Node::Sort(s) => Statement::Sort(*s),
                Node::Repeat(c, f, b) => Statement::Loop(ir::Repeat {
                    cond_reg: *c,
                    fuel: *f,
                    body: b,
                }),
            })
            .collect()
    }
}
#[derive(Clone, PartialEq)]
struct Image {
    bytes: Vec<u8>,
    count: usize,
    end: usize,
}
#[derive(Clone)]
struct Compiled {
    p: Program,
    images: Vec<Image>,
}
fn compile(source: &str) -> Result<Compiled> {
    let p = lower::lower(source)?;
    let stmts = p.stmts();
    let v = frame::pack_program_v3(&p.layout, &stmts).ok_or("chunk budget or verification")?;
    let mut images = Vec::new();
    for i in 0..v.count {
        let c = v.chunks[i].as_ref().ok_or("missing chunk")?;
        let bytes = c.as_bytes();
        let report = validator_v2::validate_block_v2(bytes, 512).map_err(|_| "validator_v2")?;
        let end = v.cuts[i + 1];
        ensure(
            report.insn_count == c.count()
                && report.byte_len == bytes.len()
                && bytes.len() <= 4096
                && frame::s1_packed(bytes, &stmts[v.cuts[i]..end]) == block_emit_v3_ops::Gate::Pass,
            "S1 v3",
        )?;
        images.push(Image {
            bytes: bytes.to_vec(),
            count: c.count(),
            end,
        });
    }
    Ok(Compiled { p, images })
}
fn describe(c: &Compiled) {
    let p = &c.p;
    println!(
        "[V3] {} RO={} RW={} R={} S={} pool={} chunks={}/8",
        p.name,
        p.ro(),
        p.rw(),
        p.ro() + p.rw(),
        p.snapshot(),
        2 * p.snapshot() + p.rw(),
        c.images.len()
    );
    for (i, img) in c.images.iter().enumerate() {
        println!(
            "  chunk={} insns={}/512 bytes={}/4096 S1 validator_v2 PASS",
            i,
            img.count,
            img.bytes.len()
        );
    }
}
pub fn file(args: &[String]) -> Result<()> {
    let [path] = args else {
        return Err("compile-v3 <source.block>".into());
    };
    let c = compile(&std::fs::read_to_string(path).map_err(|e| e.to_string())?)?;
    oracle::SpecTypeOracleV3::verify(&c)?;
    describe(&c);
    Ok(())
}
pub fn emit(path: &str) -> Result<()> {
    apps::emit(path)
}
pub fn verify(timed: bool) -> Result<()> {
    checks::controls()?;
    apps::check()?;
    soldiers::generate(None)?;
    if timed {
        checks::latency()?;
    }
    Ok(())
}
