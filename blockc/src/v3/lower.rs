//! Host storage and projection for the independent oracle and reference evaluator.
use super::*;
use block_emit_v3_ops::Tape;
use front::{
    limits::*,
    pack::{pack_program_into, Workspace},
};

pub(super) const ZERO: Op = Op::Const { dst: 0, val: 0 };

fn project(src: &str, raw: &front::Program<'_>) -> Result<Program> {
    let mut ops = Vec::with_capacity(raw.len());
    let mut count = 0;
    for i in 0..raw.len() {
        ops.push(match raw.statement(i).ok_or("statement index")? {
            Statement::Straight(o) => {
                count += 1;
                Node::One(o)
            }
            Statement::Sort(s) => Node::Sort(s),
            Statement::Loop(r) => {
                count += r.body.len();
                Node::Repeat(r.cond_reg, r.fuel, r.body.to_vec())
            }
        });
    }
    ensure(count == raw.op_count(), "op coverage")?;
    for r in 0..32 {
        if (raw.layout.ro | raw.layout.rw) >> r & 1 != 0 {
            ensure(raw.widths[r] as usize == raw.types[r].bytes(), "width mismatch")?;
        }
    }
    Ok(Program {
        name: raw.name.text(src).to_owned(),
        layout: raw.layout,
        names: raw.names.map(|span| span.text(src).to_owned()),
        types: raw.types,
        tables: raw.tables[..raw.n_tables].to_vec(),
        carry: raw.carry[..raw.n_carry].to_vec(),
        outputs: raw.outputs,
        ops,
    })
}

pub(super) fn translate(source: &str) -> Result<Compiled> {
    let mut scratch = front::Scratch {
        tok: &mut [0; MAX_TOKENS],
        expr: &mut [[0; 4]; MAX_EXPRS],
        args: &mut [0; MAX_ARGS],
        vars: &mut [[0; 6]; MAX_VARS],
        undo: &mut [[0; 7]; MAX_UNDO],
        stmt: &mut [[0; 5]; MAX_STMTS],
        ops: &mut [ZERO; MAX_OPS],
        expected: "",
    };
    let raw = match front::lower(source.as_bytes(), &mut scratch) {
        Ok(p) => p,
        Err(e) => {
            let sep = if scratch.expected.is_empty() { "" } else { " " };
            return Err(format!(
                "{}{sep}{} at {}:{}",
                e.msg, scratch.expected, e.line, e.col
            ));
        }
    };
    let p = project(source, &raw)?;
    let mut s = Workspace {
        main: &mut Tape::new(),
        tmp: &mut Tape::new(),
        flat: &mut [ZERO; INSNS],
        pc: &mut [usize::MAX; INSNS + 1],
        chunks: &mut [[0; BYTES]; CHUNKS],
        lens: &mut [0; CHUNKS],
        insns: &mut [0; CHUNKS],
        cuts: &mut [0; CHUNKS + 1],
    };
    let packed = match pack_program_into(&raw, &mut s) {
        Ok(v) => v,
        Err(e) => {
            ensure(
                frame::pack_program_v3(&p.layout, &p.stmts()).is_none(),
                "packer rejection mismatch",
            )?;
            return Err(format!(
                "chunk budget or verification at {}:{} ({})",
                e.line, e.col, e.msg
            ));
        }
    };
    let mut images = Vec::with_capacity(packed.count);
    for k in 0..packed.count {
        let bytes = &s.chunks[k][..s.lens[k] as usize];
        let rep = validator_v2::validate_block_v2(bytes, INSNS).map_err(|_| "validator_v2")?;
        ensure(
            rep.insn_count == s.insns[k] as usize && rep.byte_len == bytes.len(),
            "instruction report",
        )?;
        images.push(Image {
            bytes: bytes.to_vec(),
            count: rep.insn_count,
            end: s.cuts[k + 1] as usize,
        });
    }
    Ok(Compiled {
        p,
        images,
        window_cut: packed.window_cut,
    })
}
