//! Serialize the checked compiler output. This module runs only on the host.
use crate::{
    lower_v1::*,
    parser,
    run_v1::{orbit_inputs, Table},
};
use block_ir_v1::{BinOpV1, OpV1, RedOp, UnOpV1};
use std::fmt::Write;

fn rust_op(op: OpV1) -> Result<String, String> {
    use OpV1::*;
    macro_rules! name {
        ($op:expr, $ty:ident, $($v:ident),+) => {
            match $op { $($ty::$v => concat!(stringify!($ty), "::", stringify!($v)),)+ }
        }
    }
    Ok(match op {
        SetConst { dst, val } => format!("SetConst {{ dst: {dst}, val: {val} }}"),
        Fill { dst, val_reg } => format!("Fill {{ dst: {dst}, val_reg: {val_reg} }}"),
        MapUn { dst, src, op } => {
            let u = name!(op, UnOpV1, Copy, Neg, BitNot, LogNot, Abs, Popcnt, BitRev32);
            format!("MapUn {{ dst: {dst}, src: {src}, op: {u} }}")
        }
        MapBin { dst, a, b, op } => {
            let b_op = name!(
                op, BinOpV1, Add, Sub, Mul, DivS, RemS, DivU, RemU, And, Or, Xor, Shl, ShrU, ShrS,
                Eq, Ne, LtS, LeS, LtU, MinS, MaxS, Q16MulWide
            );
            format!("MapBin {{ dst: {dst}, a: {a}, b: {b}, op: {b_op} }}")
        }
        MapSelect { dst, cond, t, f } => {
            format!("MapSelect {{ dst: {dst}, cond: {cond}, t: {t}, f: {f} }}")
        }
        Reduce {
            dst_reg,
            src,
            op: RedOp::Add,
        } => format!("Reduce {{ dst_reg: {dst_reg}, src: {src}, op: RedOp::Add }}"),
        _ => return Err("unsupported kernel blob op".into()),
    })
}

fn write_beat(
    s: &mut String,
    id: &str,
    p: CompiledSourceBeatV1,
    init: Table,
    n: usize,
    count: usize,
    optimized: bool,
) -> Result<(), String> {
    let k = p.chunks.len();
    let c = contract_for(&p.cols, p.ro_input_mask, true, n);
    if k != count || p.original.is_some() != optimized || p.scalar_export.is_none() {
        return Err(format!(
            "{id}: unexpected chunk count, optimizer fallback or missing export"
        ));
    }
    check_f2(&p.cols, c.obs_mask, Default::default()).map_err(|e| e.message)?;
    let mut rw = 0u16;
    let mut sha = Vec::new();
    let mut ranges = Vec::new();
    let mut exports = Vec::new();
    let mut lens = Vec::new();
    writeln!(s, "\npub static {id}_CHUNK_BYTES: [&[u8]; {k}] = [").unwrap();
    for (i, chunk) in p.chunks.iter().enumerate() {
        let e = &chunk.emitted;
        if e.has_scalar_export() != (i + 1 == k)
            || e.export_scalar_reg() != EXPORT_REG
            || sha256::sha256_bytes(e.as_bytes()).words != e.sha256().words
        {
            return Err(format!("{id} chunk {i}: inconsistent emission"));
        }
        sha.push(e.sha256().words);
        lens.push(e.len());
        ranges.push((chunk.range.start, chunk.range.end));
        exports.push(e.has_scalar_export());
        rw |= e.writes_mask() | (e.reads_mask() & !p.ro_input_mask);
        s.push_str("    &[\n");
        for row in e.as_bytes().chunks(20) {
            s.push_str("        ");
            for b in row {
                write!(s, "0x{b:02x},").unwrap();
            }
            s.push('\n');
        }
        s.push_str("    ],\n");
    }
    s.push_str("];\n");
    // Both Orbit schedules use the same 14-region physical plan.
    if n == 8 {
        if rw & !0x3ff0 != 0 || p.ro_input_mask != 15 {
            return Err(format!("{id}: unexpected Orbit region layout {rw:#x}"));
        }
        rw = 0x3ff0;
    }
    if rw & p.ro_input_mask != 0 || c.obs_mask & !rw != 0 {
        return Err(format!("{id}: invalid publication layout"));
    }
    writeln!(s, "pub static {id}_OPS: [OpV1; {}] = [", p.whole_ops.len()).unwrap();
    for &op in &p.whole_ops {
        writeln!(s, "    OpV1::{},", rust_op(op)?).unwrap();
    }
    s.push_str("];\n");
    let ro: Vec<_> = p
        .cols
        .iter()
        .map(|col| col.ro_region.unwrap_or(255))
        .collect();
    let out: Vec<_> = p.cols.iter().map(|col| col.out_region).collect();
    let width = p.cols.len();
    writeln!(
        s,
        "pub static {id}_CHUNK_SHA: [[u32; 8]; {k}] = {sha:?};
pub static {id}_CHUNK_RANGE: [(u16, u16); {k}] = {ranges:?};
pub static {id}_HAS_EXPORT: [bool; {k}] = {exports:?};
pub static {id}_EXPORT_REG: u8 = {EXPORT_REG};
pub static {id}_PROGRAM_DIGEST: [u8; 32] = {:?};
pub static {id}_RO_INPUT_MASK: u16 = {};
pub static {id}_RW_MASK: u16 = {rw};
pub static {id}_OBS_MASK: u16 = {};
pub static {id}_COL_RO_REGIONS: [u8; {width}] = {ro:?};
pub static {id}_COL_OUT_REGIONS: [u8; {width}] = {out:?};
pub static {id}_NCOLS: usize = {width};
pub static {id}_NROWS: usize = {n};
pub static {id}_INIT_COLS: [[i64; 8]; 8] = {init:?};",
        p.program_digest, p.ro_input_mask, c.obs_mask
    )
    .unwrap();
    println!("  {id}: {lens:?} bytes, {width} columns, {n} rows, RW={rw:#x}");
    Ok(())
}

pub fn emit(args: &[String]) -> Result<(), String> {
    let [path] = args else {
        return Err("emit-kernel-blobs <out_rs>".into());
    };
    let source = parser::parse(include_str!("../examples/sourcebeat_canonical.block"))
        .map_err(|e| e.message)?;
    let orbit = parser::parse(include_str!("../examples/blackhole_q16_count.block"))
        .map_err(|e| e.message)?;
    let mut s = String::from("// Generated by blockc emit-kernel-blobs for the no_std kernel. Do not edit.\nuse block_ir_v1::{OpV1, BinOpV1, UnOpV1, RedOp};\n");
    let mut init = [[0; 8]; 8];
    init[0] = [3, 7, 9, -1, 0, 0, 0, 0];
    write_beat(
        &mut s,
        "SOURCE",
        compile_source_beat_v1(&source, None).map_err(|e| e.message)?,
        init,
        4,
        1,
        false,
    )?;
    write_beat(
        &mut s,
        "ORBIT",
        compile_source_beat_v1(&orbit, None).map_err(|e| e.message)?,
        orbit_inputs(),
        8,
        3,
        false,
    )?;
    let mut cache = crate::rewrite_v1::RewriteCacheSet::kernel_layout();
    let opt = compile_with_cache(&orbit, None, Some(&mut cache)).map_err(|e| e.message)?;
    write_beat(&mut s, "OPT", opt, orbit_inputs(), 8, 2, true)?;
    std::fs::write(path, s).map_err(|e| format!("{path}: {e}"))
}
