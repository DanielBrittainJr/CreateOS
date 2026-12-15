//! Bounded compiler. The caller owns both the integer scratch and the typed pools.
//! Only indices survive lowering. A loop borrows the op pool during packing.
mod lex;
pub mod limits;
mod lower;
pub mod pack;
pub(crate) mod parse;

use block_ir_v3::{BinOpV1, ElemTypeV3, LayoutV3, OpV3, RedOp, Source, Statement, UnOpV1};
pub use lex::Span;
use limits::*;
pub use lower::lower;
use Ty::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileErr {
    pub msg: &'static str,
    pub line: u16,
    pub col: u16,
}

type Check<T> = Result<T, &'static str>;
fn ensure(ok: bool, msg: &'static str) -> Check<()> {
    if ok {
        Ok(())
    } else {
        Err(msg)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Ty {
    Long = 1,
    Fixed,
    Word,
    Byte,
}
impl Ty {
    pub fn width(self) -> ElemTypeV3 {
        match self {
            Long | Fixed => ElemTypeV3::I64,
            Word => ElemTypeV3::U32,
            Byte => ElemTypeV3::U8,
        }
    }
    pub fn bytes(self) -> usize {
        match self {
            Long | Fixed => 8,
            Word => 4,
            Byte => 1,
        }
    }
    pub fn index(self) -> bool {
        matches!(self, Word | Long)
    }
    fn decode(n: u32) -> Option<Self> {
        match n {
            1 => Some(Long),
            2 => Some(Fixed),
            3 => Some(Word),
            4 => Some(Byte),
            _ => None,
        }
    }
}

pub struct Scratch<'a> {
    pub tok: &'a mut [u32; MAX_TOKENS],
    pub expr: &'a mut [[u32; 4]; MAX_EXPRS],
    pub args: &'a mut [u16; MAX_ARGS],
    pub vars: &'a mut [[u64; 6]; MAX_VARS],
    pub undo: &'a mut [[u64; 7]; MAX_UNDO],
    pub stmt: &'a mut [[u64; 5]; MAX_STMTS],
    pub ops: &'a mut [OpV3; MAX_OPS],
    // Optional diagnostic detail for host rendering. The primary message is static.
    pub expected: &'static str,
}

pub struct Program<'a> {
    pub name: Span,
    pub layout: LayoutV3,
    pub names: [Span; 32],
    pub types: [Ty; 32],
    pub widths: [u8; 32],
    pub tables: [(u8, Option<u8>); MAX_TABLES],
    pub n_tables: usize,
    pub carry: [u8; MAX_CARRY],
    pub n_carry: usize,
    pub outputs: usize,
    ops: &'a mut [OpV3; MAX_OPS],
    n_ops: usize,
    stmt: &'a mut [[u64; 5]; MAX_STMTS],
    n_stmts: usize,
}
impl<'a> Program<'a> {
    fn new(ops: &'a mut [OpV3; MAX_OPS], stmt: &'a mut [[u64; 5]; MAX_STMTS]) -> Self {
        Self {
            name: Span(0),
            layout: LayoutV3 {
                elem: [ElemTypeV3::I64; 32],
                cap: [0; 32],
                ro: 0,
                rw: 0,
            },
            names: [Span(0); 32],
            types: [Long; 32],
            widths: [0; 32],
            tables: [(0, None); MAX_TABLES],
            n_tables: 0,
            carry: [0; MAX_CARRY],
            n_carry: 0,
            outputs: 0,
            ops,
            n_ops: 0,
            stmt,
            n_stmts: 0,
        }
    }
    pub fn ro(&self) -> usize {
        self.layout.ro.count_ones() as usize
    }
    pub fn rw(&self) -> usize {
        self.layout.rw.count_ones() as usize
    }
    pub fn snapshot(&self) -> usize {
        self.ro().max(self.outputs + self.n_carry)
    }
    pub fn len(&self) -> usize {
        self.n_stmts
    }
    pub fn op_count(&self) -> usize {
        self.n_ops
    }
    pub fn line(&self, i: usize) -> u16 {
        self.stmt.get(i).map_or(1, |w| w[0] as u16)
    }
    pub fn statement(&self, i: usize) -> Option<Statement<'_>> {
        let slot = StmtSlot::from_words(*self.stmt[..self.n_stmts].get(i)?)?;
        let ops = &self.ops[..self.n_ops];
        Some(match slot {
            StmtSlot::Straight(k) => Statement::Straight(*ops.get(k)?),
            StmtSlot::Loop {
                cond_reg,
                fuel,
                start,
                end,
            } => Statement::Loop(block_ir_v3::Repeat {
                cond_reg,
                fuel,
                body: ops.get(start..end)?,
            }),
            StmtSlot::Sort(t) => Statement::Sort(t),
        })
    }
    fn push(&mut self, slot: StmtSlot, line: u16) -> Check<()> {
        ensure(self.n_stmts < MAX_STMTS, "statement limit")?;
        self.stmt[self.n_stmts] = slot.to_words(line);
        self.n_stmts += 1;
        Ok(())
    }
}

enum StmtSlot {
    Straight(usize),
    Loop {
        cond_reg: u8,
        fuel: u32,
        start: usize,
        end: usize,
    },
    Sort(block_ir_v3::SortBy),
}
impl StmtSlot {
    fn to_words(self, line: u16) -> [u64; 5] {
        let l = u64::from(line);
        match self {
            Self::Straight(i) => [l, 0, i as u64, 0, 0],
            Self::Loop {
                cond_reg,
                fuel,
                start,
                end,
            } => [
                l,
                1,
                ((fuel as u64) << 8) | u64::from(cond_reg),
                start as u64,
                end as u64,
            ],
            Self::Sort(t) => [l, 2, t.key as u64, t.tag as u64, t.payload.map_or(256, u64::from)],
        }
    }
    fn from_words([_, tag, a, b, c]: [u64; 5]) -> Option<Self> {
        match tag {
            0 => Some(Self::Straight(a as usize)),
            1 => Some(Self::Loop {
                cond_reg: a as u8,
                fuel: (a >> 8) as u32,
                start: b as usize,
                end: c as usize,
            }),
            2 => Some(Self::Sort(block_ir_v3::SortBy {
                key: a as u8,
                tag: b as u8,
                payload: u8::try_from(c).ok(),
            })),
            _ => None,
        }
    }
}
