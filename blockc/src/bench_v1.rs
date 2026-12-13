//! Fixed-input Windows call/return measurements. All code and parity checks
//! run outside the raw interval. The publisher measurement includes its checks.
use crate::lower_v1::{
    beat_digest, compile_source_beat_v1, compile_source_beat_v1_opt,
    CompiledSourceBeatV1 as Program, CompiledV1Chunk, EXPORT_REG,
};
use crate::run_v1::{publisher, Runner, Table};
use block_ir_v1::OpV1;
use std::io::Write;
use std::time::Instant;

const TRIALS: usize = 31;
const CALLS: usize = 20_000;
const ATTEMPTS: usize = 128;
const ATTEMPT_BUILDS: [usize; 3] = [0, 1, 3];
const ROWS: usize = 8;

fn force_three(p: &mut Program) -> Result<(), String> {
    if p.chunks.len() != 2 {
        return Err("V2 requires two natural chunks".into());
    }
    let end = p.chunks[0].range.end;
    let cut = (1..end)
        .filter(|&i| !matches!(p.whole_ops[i], OpV1::Fill { .. }))
        .min_by_key(|&i| i.abs_diff(end / 2))
        .ok_or("no register-local V2 cut")?;
    let mut chunks = Vec::new();
    for range in [0..cut, cut..end, end..p.whole_ops.len()] {
        let emitted = block_emit_v1::emit_v1_ring3(
            &p.whole_ops[range.clone()],
            p.ro_input_mask,
            range.end == p.whole_ops.len(),
            EXPORT_REG,
        )
        .map_err(|_| "forced partition rejected")?;
        chunks.push(CompiledV1Chunk { range, emitted });
    }
    p.chunks = chunks;
    p.program_digest = beat_digest(p);
    Ok(())
}

fn attempts(
    runner: &mut Runner<'_>,
    input: &Table,
    expected: &beat_pub::SnapView,
    count: usize,
) -> Result<u128, String> {
    let mut elapsed = 0;
    for _ in 0..count {
        let host = publisher(*input, ROWS, 4, -7)?;
        let start = Instant::now();
        let (_, view) = runner.attempt(&host, false)?;
        elapsed += start.elapsed().as_nanos();
        if view.cols != expected.cols || view.scalar_export != expected.scalar_export {
            return Err("whole-attempt parity".into());
        }
    }
    Ok(elapsed)
}

fn report(name: &str, mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    let median = values[values.len() / 2];
    println!(
        "{name} ns | median {median:.3} | min {:.3} | max {:.3}",
        values[0],
        values[values.len() - 1]
    );
    median
}

pub fn run(args: &[String]) -> Result<(), String> {
    let (mut csv, mut emit_dir) = (None, None);
    for pair in args.chunks(2) {
        match pair {
            [flag, path] if flag == "--csv" && csv.is_none() => csv = Some(path),
            [flag, path] if flag == "--emit-dir" && emit_dir.is_none() => {
                emit_dir = Some(std::path::Path::new(path))
            }
            _ => return Err("usage: blockc bench-v1 [--csv PATH] [--emit-dir DIR]".into()),
        }
    }
    let ast = crate::parser::parse(include_str!("../examples/blackhole_q16_count.block"))
        .map_err(|d| d.message)?;
    let compile = |opt| {
        (if opt {
            compile_source_beat_v1_opt
        } else {
            compile_source_beat_v1
        })(&ast, None)
        .map_err(|d| d.message)
    };
    let mut builds = [
        compile(false)?,
        compile(true)?,
        compile(true)?,
        compile(false)?,
    ];
    force_three(&mut builds[2])?;
    if builds.each_ref().map(|p| p.chunks.len()) != [3, 2, 3, 3]
        || builds[1].whole_ops != builds[2].whole_ops
        || builds[0].program_digest != builds[3].program_digest
    {
        return Err("four builds do not isolate the intended changes".into());
    }
    let input = crate::run_v1::orbit_inputs();
    if let Some(dir) = emit_dir {
        crate::v1_tests::pin_step8b(&builds[0], &builds[1])?;
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    }
    let mut runners = Vec::new();
    for (i, p) in builds.iter().enumerate() {
        for (j, c) in p.chunks.iter().enumerate() {
            // from_emitted compares the validator's SHA-256 and the emitter's.
            let digest = c
                .emitted
                .sha256()
                .words
                .iter()
                .map(|x| format!("{x:08x}"))
                .collect::<String>();
            if let Some(dir) = emit_dir.filter(|_| i < 2) {
                let path = dir.join(format!("V{i}_c{j}.bin"));
                let mut file = std::fs::File::create_new(&path)
                    .map_err(|e| format!("{}: {e}", path.display()))?;
                file.write_all(c.emitted.as_bytes())
                    .and_then(|_| file.sync_all())
                    .map_err(|e| e.to_string())?;
                let bytes = std::fs::read(&path).map_err(|e| e.to_string())?;
                if bytes != c.emitted.as_bytes()
                    || sha256::sha256_bytes(&bytes).words != c.emitted.sha256().words
                {
                    return Err(format!("{}: Step 8B readback mismatch", path.display()));
                }
                println!("Verified {} SHA-256 {digest}", path.display());
            }
            println!(
                "V{i} {:?} {} B {} instructions SHA-256 {digest}",
                c.range,
                c.emitted.len(),
                c.emitted.insn_count()
            );
        }
        runners.push(Runner::new(&ast, p)?);
    }
    let (cpu, class) = crate::win_exec::pin_benchmark()?;
    println!("Windows host call/ret, logical CPU {cpu}, efficiency class {class}, {ROWS} rows, {TRIALS} rotations x {CALLS} calls");
    let expected = runners[0]
        .attempt(&publisher(input, ROWS, 4, -7)?, false)?
        .1;
    for i in 0..4 {
        attempts(&mut runners[i], &input, &expected, 16)?;
        runners[i].time_raw_orbit(&input, &expected, 1)?;
        runners[i].time_raw_orbit(&input, &expected, CALLS)?;
    }
    let mut samples = [[0u128; 7]; TRIALS];
    for (t, row) in samples.iter_mut().enumerate() {
        for j in 0..4 {
            let i = (t + j) % 4;
            row[i] = runners[i].time_raw_orbit(&input, &expected, CALLS)?;
        }
        for j in 0..3 {
            let slot = (t + j) % 3;
            let i = ATTEMPT_BUILDS[slot];
            row[slot + 4] = attempts(&mut runners[i], &input, &expected, ATTEMPTS)?;
        }
    }
    let mut med = [0.; 7];
    for (i, name) in [
        "V0",
        "V1",
        "V2",
        "V3",
        "attempt V0",
        "attempt V1",
        "attempt V3",
    ]
    .iter()
    .enumerate()
    {
        let reps = if i < 4 { CALLS } else { ATTEMPTS };
        med[i] = report(
            name,
            samples.iter().map(|r| r[i] as f64 / reps as f64).collect(),
        );
    }
    for (i, j, name) in [
        (2, 1, "V2-V1 split"),
        (0, 2, "V0-V2 rewrite"),
        (3, 0, "V3-V0 noise"),
        (0, 1, "V0-V1 total"),
    ] {
        report(
            name,
            samples
                .iter()
                .map(|r| (r[i] as f64 - r[j] as f64) / CALLS as f64)
                .collect(),
        );
    }
    report(
        "attempt V3-V0 noise",
        samples
            .iter()
            .map(|r| (r[6] as f64 - r[4] as f64) / ATTEMPTS as f64)
            .collect(),
    );
    println!(
        "Raw / attempt median ratio V0 {:.4}% V1 {:.4}%",
        100. * med[0] / med[4],
        100. * med[1] / med[5]
    );
    if let Some(path) = csv {
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|e| format!("cannot create {path}: {e}"))?;
        writeln!(
            file,
            "trial,first_raw,first_attempt,calls,attempts,v0_ns,v1_ns,v2_ns,v3_ns,attempt0_ns,attempt1_ns,attempt3_ns"
        )
        .map_err(|e| e.to_string())?;
        for (t, r) in samples.iter().enumerate() {
            writeln!(
                file,
                "{t},{},{},{CALLS},{ATTEMPTS},{},{},{},{},{},{},{}",
                t % 4,
                ATTEMPT_BUILDS[t % 3],
                r[0],
                r[1],
                r[2],
                r[3],
                r[4],
                r[5],
                r[6]
            )
            .map_err(|e| e.to_string())?;
        }
        file.sync_all().map_err(|e| e.to_string())?;
        println!("Saved raw totals to {path}");
    }
    Ok(())
}
