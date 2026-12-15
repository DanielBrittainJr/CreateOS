//! Host adapters, differential packing and independent references for blang.
use block_emit_v3_sem as frame;
use block_ir_v3::{
    self as ir, BinOpV1 as Bin, LayoutV3, OpV3 as Op, Source, Statement, UnOpV1 as Un,
};
#[forbid(unsafe_code)]
#[path = "../../../kernel/core/src/blang_v3_front/mod.rs"]
mod front;
use front::Ty;
use Ty::*;
mod apps;
mod checks;
mod lower;
mod oracle;
mod reference;
mod soldiers;
#[cfg(test)]
#[path = "../../tests/stage14.rs"]
mod stage14;
#[cfg(test)]
mod syntax;
pub fn emit_soldiers(path: &str) -> Result<()> {
    soldiers::generate(Some(path))
}
type Result<T> = std::result::Result<T, String>;
fn ensure(ok: bool, why: &str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(why.into())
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
    window_cut: bool,
}

// Embedded and suite programs must agree with the original greedy packer
// on every byte and boundary. Interactive files can also use window cuts.
fn compile(source: &str) -> Result<Compiled> {
    let c = lower::translate(source)?;
    ensure(!c.window_cut, "window_cut=1")?;
    let stmts = c.p.stmts();
    let v = frame::pack_program_v3(&c.p.layout, &stmts).ok_or("packer acceptance mismatch")?;
    ensure(v.count == c.images.len() && v.cuts[0] == 0, "chunk count")?;
    for (i, image) in c.images.iter().enumerate() {
        let old = v.chunks[i].as_ref().ok_or("missing chunk")?;
        ensure(
            old.as_bytes() == image.bytes
                && old.count() == image.count
                && v.cuts[i + 1] == image.end,
            "packer byte or boundary mismatch",
        )?;
        ensure(
            frame::s1_packed(&image.bytes, &stmts[v.cuts[i]..image.end])
                == block_emit_v3_ops::Gate::Pass,
            "S1 v3",
        )?;
    }
    Ok(c)
}
fn describe(c: &Compiled) {
    let p = &c.p;
    println!(
        "[V3] {} RO={} RW={} R={} S={} pool={} chunks={}/8 window_cut={}",
        p.name,
        p.ro(),
        p.rw(),
        p.ro() + p.rw(),
        p.snapshot(),
        2 * p.snapshot() + p.rw(),
        c.images.len(),
        u8::from(c.window_cut)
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
    let c = lower::translate(&std::fs::read_to_string(path).map_err(|e| e.to_string())?)?;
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
