use super::{compile, syntax, workloads, Compiled, Result, SpecTypeOracle, ENGINE, TIMELINE};
use std::{hint::black_box, time::Instant};

fn reject(source: &str, reason: &str) -> Result<()> {
    let ast = syntax::parse(source)?;
    let error = SpecTypeOracle::check(&ast)
        .err()
        .ok_or_else(|| format!("oracle accepted {source}"))?;
    if !error.contains(reason) || compile(source).is_ok() {
        return Err(format!("expected {reason}, got {error}: {source}"));
    }
    Ok(())
}
// The first leaf is identical on both paths. The second contains the
// validator-admitted branch control from 2A. A check of leaf zero alone
// or a scan of a different byte stream must not satisfy the packed gate.
fn packed_controls() -> Result<()> {
    use block_emit_v2_ops::{branch_control, emit_v2};
    use block_ir_v2::OpV2;
    let op = OpV2::Gather {
        dst: 2,
        table: 1,
        idx: 0,
    };
    let good = || emit_v2(op, 3, 4, None).ok_or("failed to emit gather control");
    let clean = [good()?, good()?];
    let other = [good()?, branch_control().ok_or("missing branch control")?];
    let join = |leaves: &[super::Chunk; 2]| {
        let mut data = leaves[0]
            .as_bytes()
            .strip_suffix(&[15, 11])
            .unwrap()
            .to_vec();
        data.extend_from_slice(leaves[1].as_bytes());
        data
    };
    let bytes = join(&clean);
    let bad = join(&other);
    let (report, windows) = super::check_image(&bytes, &clean, &[op, op])?;
    if windows != 2
        || report.uses_avx2
        || validator::validate_block(&bad, 512).is_err()
        || super::check_image(&bad, &other, &[op, op]).err().as_deref()
            != Some("S1 rejected indexed operation")
        || super::check_image(&bad, &clean, &[op, op]).err().as_deref()
            != Some("packed leaf differs from S1 input")
    {
        return Err("packed S1 negative control failed".into());
    }
    workloads::exercise(
        "v2 Pair once { ro idx i64 12; ro table i64 6; out dst i64 13;
        chunk { dst = gather table idx; dst = gather table idx; } }",
    )?;
    println!("[PASS] Packed S1: two clean windows, branch in second window and substituted bytes rejected");
    Ok(())
}

pub(super) fn controls() -> Result<()> {
    packed_controls()?;
    workloads::disagreement_controls()?;
    let mut negatives = 0;
    for (ro, out, rw, reason) in [
        (9, 1, 1, "8 RO"),
        (0, 9, 9, "8 OUT"),
        (0, 4, 13, "12 RW"),
        (8, 8, 9, "1..16"),
    ] {
        let mut src = String::from("v2 Limit once { ");
        for i in 0..ro + rw {
            let mode = if i < ro {
                "ro"
            } else if i < ro + out {
                "out"
            } else {
                "scratch"
            };
            src += &format!("{mode} r{i} i64 1; ");
        }
        src += "chunk { ";
        for i in ro..ro + out {
            src += &format!("r{i} = iota; ");
        }
        src += "} }";
        reject(&src, reason)?;
        negatives += 1;
    }
    for (args, msg) in [
        ("x v d", "previous alias"),
        ("d v p", "destination alias"),
        ("x d p", "destination alias"),
        ("x v x", "previous alias"),
        ("x v v", "previous alias"),
    ] {
        let src=format!("v2 Aliased once {{ out d i64 2; out p i64 2; scratch x i64 2; scratch v i64 2;
            chunk {{ d = const 0; p = const 0; x = iota; v = const 1; d = scatter_fetch_add {args}; }} }}");
        reject(&src, msg)?;
        negatives += 1;
    }
    for (body, reason) in [
        ("ro x i64 1; chunk { x = iota; }", "write to RO"),
        ("out d i64 4097; chunk { d = iota; }", "capacity"),
        (
            "ro x i64 1; out x i64 1; chunk { x = iota; }",
            "duplicate region",
        ),
        ("out d i64 1; chunk { d = copy ghost; }", "unknown region"),
        ("out d i64 1; chunk { d = << d 64; }", "read before write"),
        ("out d i64 1; chunk { d = iota; d = << d 64; }", "shift"),
        ("out d i64 1; chunk { d = iota; d = >> d -1; }", "shift"),
        ("out d i64 1; chunk { d = iota; d = >>> d 256; }", "shift"),
        (
            "out d i64 1; chunk { d = iota; d = gather d d; }",
            "gather alias",
        ),
        (
            "out d i64 1; chunk { d = iota; d = compact d d %0; }",
            "compact alias",
        ),
        (
            "out d i64 1; chunk { d = iota; %32 = reduce add d; }",
            "invalid scalar",
        ),
        (
            "out d i64 1; chunk { d = iota; } export %1;",
            "undefined scalar",
        ),
        (
            "out d i64 1; chunk { d = iota; d = scan bad d; }",
            "unknown reduction",
        ),
        ("out d i64 1; chunk { d = iota; d = qmul d 1; }", "qmul"),
        ("out d i64 1; chunk { }", "nonempty"),
    ] {
        reject(&format!("v2 Invalid once {{ {body} }}"), reason)?;
        negatives += 1;
    }
    for (src, why) in [
        (ENGINE.replacen(" from px_out", "", 1), "missing feedback"),
        (
            ENGINE.replacen("from py_out", "from px_out", 1),
            "duplicate feedback",
        ),
        (
            ENGINE.replacen("px_out q16 4096", "px_out q16 4095", 1),
            "incompatible feedback",
        ),
        (
            ENGINE.replacen("from px_out", "from draw_list", 1),
            "incompatible feedback",
        ),
        (
            ENGINE.replacen("from hp_out", "from cell_id", 1),
            "incompatible feedback",
        ),
        (
            ENGINE.replacen("hp_out = sub hp_out 1", "hp_out = compact hp hp %1", 1),
            "feedback cannot shrink",
        ),
        (
            format!(
                "v2 Nine once {{ out d i64 1; {} }}",
                "chunk { d = iota; } ".repeat(9)
            ),
            "1..8",
        ),
    ] {
        reject(&src, why)?;
        negatives += 1;
    }
    let big = format!(
        "v2 Huge once {{ out d i64 1; chunk {{ {} }} }}",
        "d = iota; ".repeat(24)
    );
    if !compile(&big)
        .err()
        .is_some_and(|e| e.contains("exceeds 512"))
    {
        return Err("oversized slot was admitted".into());
    }
    let mut positives = 0;
    for op in ["add", "mul", "min", "max", "and", "or", "xor"] {
        workloads::exercise(&format!(
            "v2 Mixed once {{
            ro idx i64 12; ro x i64 7; out d i64 5; out prefix i64 17; out old i64 14;
            chunk {{ d = const 31; d = scatter_combine {op} idx x; prefix = scan {op} x; }}
            chunk {{ d = scatter_fetch_add idx x old; %31 = reduce {op} prefix; }}
            export %31; }}"
        ))?;
        positives += 1;
    }
    for shift in [0, 1, 16, 63] {
        workloads::exercise(&format!(
            "v2 Signed once {{
            ro x i64 12; out a i64 12; out b i64 12; out d i64 12; out f i64 12;
            chunk {{ a = << x {shift}; b = >> x {shift}; d = >>> x {shift}; f = lt b d; }}
            chunk {{ a = select f d a; b = neg x; %15 = reduce xor a; }} export %15; }}"
        ))?;
        positives += 1;
    }
    workloads::exercise(
        "v2 Zero once {ro x i64 0; ro idx i64 7; out dst i64 0; out prev i64 9; out y i64 12;
        chunk {dst = const 0; dst = scatter_fetch_add idx idx prev; y = gather dst idx; } }",
    )?;
    workloads::exercise("v2 Eight once {ro x i64 4096; out y i64 4096;
        chunk {y = copy x;} chunk {y = abs y;} chunk {y = sub y 13;} chunk {y = max y 0;}
        chunk {y = neg y;} chunk {y = add y 9;} chunk {y = not y;} chunk {%0 = reduce mul y;} export %0;}")?;
    positives += 2;
    // Every source-level operator, including dynamic-prefix reuse, has a
    // differential witness independent of the single-leaf IR tests.
    for name in [
        "add", "sub", "mul", "min", "max", "div", "rem", "divu", "remu", "and", "or", "xor", "eq",
        "ne", "lt", "le", "ltu",
    ] {
        workloads::exercise(&format!(
            "v2 Binary once {{ro a i64 12; ro b i64 10; out d i64 13;
            out e i64 12; chunk {{d = {name} a b; e = {name} a -1;}} }}"
        ))?;
        positives += 1;
    }
    for name in ["abs", "neg", "not", "lognot", "popcnt", "bitrev32"] {
        workloads::exercise(&format!(
            "v2 Unary once {{ro x i64 12; out d i64 15; chunk {{ d = {name} x; }} }}"
        ))?;
        positives += 1;
    }
    workloads::exercise(
        "v2 Prefix once {ro x i64 12; ro p i64 5; out a i64 8; out d i64 15;
        chunk {a = compact x p %1;} chunk {d = copy a; %2 = reduce mul a;} export %1;}",
    )?;
    positives += 1;
    println!("[PASS] SpecTypeOracle rejected {negatives} invalid sources (5 fetch pairs, limits, permissions, shifts, feedback and registers), oversized slot rejected, {positives} positive 3-way programs");
    Ok(())
}

const LIMIT_NS: u128 = 5_000_000;
fn distribution(mut samples: [u128; 100]) -> [u128; 4] {
    samples.sort_unstable();
    [samples[0], samples[49], samples[98], samples[99]]
}
fn within(times: [u128; 4]) -> bool {
    times[2] < LIMIT_NS
}
fn same(a: &Compiled<'_>, b: &Compiled<'_>) -> bool {
    a.digest == b.digest
        && a.ops == b.ops
        && a.images.len() == b.images.len()
        && a.images
            .iter()
            .zip(&b.images)
            .all(|(x, y)| x.report == y.report && x.bytes == y.bytes && x.end == y.end)
}
pub(super) fn timings(ce: &Compiled<'_>, fc: &Compiled<'_>) -> Result<()> {
    // Nearest rank. One slow sample affects max only, two affect p99.
    let mut boundary = [LIMIT_NS - 1; 100];
    boundary[0] = LIMIT_NS + 1;
    if !within(distribution(boundary)) {
        return Err("p99 rank control failed".into());
    }
    boundary[1] = LIMIT_NS;
    if within(distribution(boundary)) {
        return Err("p99 equality control failed".into());
    }
    let cases = [(ENGINE, ce), (TIMELINE, fc)];
    let mut times = [[0u128; 100]; 2];
    for i in 0..104 {
        for j in [i % 2, 1 - i % 2] {
            let (source, baseline) = cases[j];
            let start = Instant::now();
            let output = black_box(compile(black_box(source))?);
            let ns = start.elapsed().as_nanos();
            if !same(&output, baseline) {
                return Err(format!("{} warm output changed", baseline.program.name));
            }
            if i >= 4 {
                times[j][i - 4] = ns;
            }
        }
    }
    let mut failed = Vec::new();
    for (i, (_, baseline)) in cases.iter().enumerate() {
        let name = baseline.program.name;
        let stats = distribution(times[i]);
        println!("[V2 samples] {name} ns={:?}", times[i]);
        let [lo, p50, p99, hi] = stats.map(|ns| ns as f64 / 1000.);
        println!("[V2 latency] {name} warm=4 n=100 min={lo:.3} us p50={p50:.3} us p99={p99:.3} us max={hi:.3} us (nearest rank, strict p99 < 5000 us)");
        if !within(stats) {
            failed.push(name);
        }
    }
    if !failed.is_empty() {
        return Err(format!("V2 p99 >= 5 ms: {failed:?}"));
    }
    println!("[PASS] V2 compile gate, alternating order, byte-identical results, threshold control rejected");
    Ok(())
}
