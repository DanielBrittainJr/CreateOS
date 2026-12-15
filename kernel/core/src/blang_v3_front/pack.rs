use super::*;
use block_emit_v3_ops::Tape;
use block_emit_v3_sem::{pack_chunk_into, plan_into};

pub struct Workspace<'a> {
    pub main: &'a mut Tape,
    pub tmp: &'a mut Tape,
    pub flat: &'a mut [OpV3; INSNS],
    pub pc: &'a mut [usize; INSNS + 1],
    pub chunks: &'a mut [[u8; BYTES]; CHUNKS],
    pub lens: &'a mut [u16; CHUNKS],
    pub insns: &'a mut [u16; CHUNKS],
    pub cuts: &'a mut [u16; CHUNKS + 1],
}
pub struct Packed {
    pub count: usize,
    pub window_cut: bool,
}

// The proof checks each chunk separately. Sequencing is checked against the host packer.
pub fn pack_program_into(p: &Program<'_>, s: &mut Workspace<'_>) -> Result<Packed, CompileErr> {
    let (mut i, mut k, mut window_cut) = (0, 0, false);
    s.cuts[0] = 0;
    let mut win = [Statement::Straight(OpV3::Const { dst: 0, val: 0 }); STMT_WINDOW];
    while i < p.len() {
        let err = |msg| CompileErr {
            msg,
            line: p.line(i),
            col: 1,
        };
        if k == CHUNKS {
            return Err(err("too many chunks"));
        }
        let w = STMT_WINDOW.min(p.len() - i);
        for (j, slot) in win[..w].iter_mut().enumerate() {
            *slot = p.statement(i + j).ok_or(err("statement"))?;
        }
        let n = plan_into(&p.layout, &win[..w], s.main, s.tmp);
        if n == 0 || n > w {
            return Err(err("chunk budget or verification"));
        }
        let (len, rep) = pack_chunk_into(
            &p.layout,
            &win[..n],
            s.main,
            s.tmp,
            s.flat,
            s.pc,
            &mut s.chunks[k],
        )
        .ok_or(err("chunk"))?;
        s.lens[k] = len as u16;
        s.insns[k] = rep.insn_count as u16;
        s.cuts[k + 1] = (i + n) as u16;
        window_cut |= n == w && i + w < p.len();
        i += n;
        k += 1;
    }
    Ok(Packed { count: k, window_cut })
}
