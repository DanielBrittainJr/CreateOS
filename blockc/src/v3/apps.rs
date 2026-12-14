use super::*;
pub(super) const PROGRAMS: [&str; 5] = [
    include_str!("../../examples/create_engine_v3.block"),
    include_str!("../../examples/fastcut_play_v3.block"),
    include_str!("../../examples/fastcut_edit_v3.block"),
    include_str!("../../examples/fast_search_v3.block"),
    include_str!("../../examples/sort4096_v3.block"),
];
pub(super) fn programs() -> Result<Vec<Compiled>> {
    PROGRAMS
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let c = compile(s).map_err(|e| format!("app {i}: {e}"))?;
            oracle::SpecTypeOracleV3::verify(&c).map_err(|e| format!("app {i}: {e}"))?;
            describe(&c);
            Ok(c)
        })
        .collect()
}

use reference::{app, NAMES};
use std::fmt::Write;
// The emitted file contains no executable Rust. The build regenerates it
// and retains full page expectations on the host for the checkpoint walk.
fn execute(g: usize, c: &Compiled, table: &mut String, ram: &mut Vec<u8>) -> Result<()> {
    let p = &c.p;
    let mut l = p.layout;
    if app(g) == 3 {
        let (n, q, _) = reference::search(g);
        l.cap[0] = n as u16;
        l.cap[1] = q as u16;
    }
    let input = reference::inputs(g, &l.cap);
    let (expected, lens, scalar, exhausted) = reference::expected(g, p, &input);
    let mut mem = vec![0; ir::WORDS];
    let mut ctx = [0u64; 65];
    let mut state = Box::new([0u64; 512]);
    let mut widths = [0u8; 32];
    let mut regions: [Vec<u64>; 32] = std::array::from_fn(|r| {
        let w = p.types[r].bytes();
        if (l.ro | l.rw) >> r & 1 == 0 {
            return vec![];
        }
        widths[r] = w as u8;
        vec![0; (input[r].len() * w).div_ceil(4096).max(1) * 512]
    });
    ctx[16] = state.as_mut_ptr() as u64;
    for (r, a) in regions.iter_mut().enumerate() {
        if a.is_empty() {
            continue;
        }
        let n = l.cap[r] as usize;
        mem[ir::ACTIVE + r] = n as i64;
        state[34 + r] = n as u64;
        mem[r * 4096..r * 4096 + n].copy_from_slice(&input[r]);
        let (pi, li) = if r < 16 {
            (r, r + 17)
        } else {
            (r + 17, r + 33)
        };
        ctx[pi] = a.as_mut_ptr() as u64;
        ctx[li] = n as u64;
        let w = widths[r] as usize;
        for (i, &x) in input[r].iter().enumerate() {
            a[i * w / 8] |= (x as u64) << (i * w % 8 * 8);
        }
    }
    let stmts = p.stmts();
    let mut flag = false;
    let mut begin = 0;
    for (j, image) in c.images.iter().enumerate() {
        flag =
            ir::eval_program_v3(&l, &mut mem, flag, &stmts[begin..image.end]).ok_or("eval_v3")?;
        begin = image.end;
        // SAFETY: only the five built-in programs after both static checks,
        // disjoint backing allocations, verified bounds and checked admission.
        unsafe {
            crate::win_exec::execute_v3(&image.bytes, &ctx)?;
        }
        let mut page = [0u64; 512];
        page[0] = mem[ir::EXPORT] as u64;
        page[1] = flag as u64;
        for r in 0..32 {
            page[2 + r] = mem[ir::REG + r] as u64;
            page[34 + r] = mem[ir::ACTIVE + r] as u64;
            let w = widths[r] as usize;
            for (i, &word) in regions[r].iter().enumerate() {
                let mut want = 0;
                for k in 0..8 / w {
                    let idx = i * (8 / w) + k;
                    if idx < l.cap[r] as usize {
                        want |= (mem[r * 4096 + idx] as u64) << (8 * w * k);
                    }
                }
                if want != word {
                    return Err(format!(
                        "{} native chunk {j} r{r} word {i} {word:x} != {want:x}",
                        NAMES[g]
                    ));
                }
            }
        }
        if let Some(i) = page.iter().zip(state.iter()).position(|(a, b)| a != b) {
            return Err(format!(
                "{} native chunk {j} scalar {i}: {} != {}",
                NAMES[g], state[i], page[i]
            ));
        }
    }
    ensure(
        flag == exhausted && mem[ir::EXPORT] == scalar,
        "reference export or fuel",
    )?;
    let mut digest = 14695981039346656037u64;
    for r in 0..32 {
        let n = lens[r] as usize;
        let actual = &mem[r * 4096..r * 4096 + l.cap[r] as usize];
        if mem[ir::ACTIVE + r] != n as i64 || actual != expected[r].as_slice() {
            let at = actual.iter().zip(&expected[r]).position(|(a, b)| a != b);
            return Err(format!(
                "{} reference_check r{r} {} active {} expected {n} mismatch {at:?}",
                NAMES[g],
                p.names[r],
                mem[ir::ACTIVE + r]
            ));
        }
        if !(16..16 + p.outputs).contains(&r) {
            continue;
        }
        for &x in &expected[r][..n] {
            digest = (digest ^ x as u64).wrapping_mul(1099511628211);
        }
    }
    for &word in state.iter() {
        ram.extend(word.to_le_bytes());
    }
    // Serialize independent expected columns, including padding, for QMP.
    for (r, a) in regions.iter().enumerate() {
        let size = ram.len() + 8 * a.len();
        for &x in &expected[r] {
            ram.extend_from_slice(&x.to_le_bytes()[..widths[r] as usize]);
        }
        ram.resize(size, 0);
    }
    let name = NAMES[g];
    let i = app(g);
    writeln!(table,"    Case {{ name: \"{name}\", chunks: C{i}, widths: {widths:?}, lens: {:?}, active: {lens:?}, ro: {}, rw: {}, outputs: {}, carry: &{:?}, scalar: {scalar}, fuel: {flag}, digest: {digest} }},",l.cap,p.ro(),p.rw(),p.outputs,p.carry).unwrap();
    println!("[V3 reference_check] {name} eval_v3 native independent outputs={} scalar={scalar} fuel={flag} digest={digest:016x} PASS",p.outputs);
    Ok(())
}
fn generate() -> Result<(String, Vec<u8>)> {
    let programs = programs()?;
    let mut table=String::from("// Generated from the five v3 sources by emit-v3-blobs. Data only.\nuse super::app_data::Case;\n");
    let mut ram = vec![];
    for (i, c) in programs.iter().enumerate() {
        writeln!(table, "static C{i}: &[&[u8]] = &[").unwrap();
        for image in &c.images {
            table.push_str("    &[\n");
            for row in image.bytes.chunks(24) {
                table.push_str("        ");
                for x in row {
                    write!(table, "{x},").unwrap();
                }
                table.push('\n');
            }
            table.push_str("    ],\n");
        }
        table.push_str("];\n");
    }
    table.push_str("pub static CASES: &[Case] = &[\n");
    for g in 0..NAMES.len() {
        execute(g, &programs[app(g)], &mut table, &mut ram)?;
    }
    table.push_str("];\n");
    Ok((table, ram))
}
pub(super) fn check() -> Result<()> {
    generate()?;
    Ok(())
}
pub(super) fn emit(path: &str) -> Result<()> {
    let (table, ram) = generate()?;
    let path = std::path::Path::new(path);
    ensure(path.extension().is_some_and(|x| x == "rs"), "require .rs")?;
    std::fs::write(path.with_extension("ram"), ram)
        .and_then(|_| std::fs::write(path, table))
        .map_err(|e| e.to_string())
}
