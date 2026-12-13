//! Experimental host replay and latency measurements. No kernel entry points.
use crate::lower_v1::{
    compile_source_beat_v1, compile_source_beat_v1_opt, compile_with_cache, contract_for, regions,
    CompiledSourceBeatV1 as Program,
};
use crate::rewrite_v1::RewriteCacheSet;
use crate::v1_tests::{controls, generated, splitmix};
use block_ir_v1::{BinOpV1 as B, OpV1 as Op, MAX_REGIONS};
use block_rewrite_v1::{check_rewrite_v1, RwContract, RwErr, RwHint};
use block_rewrite_v2::{check_rewrite_v2, RwErrV2, RwMasks};
use std::hint::black_box;
use std::io::Write;
use std::time::Instant;

const SOURCE: &str = include_str!("../examples/sourcebeat_canonical.block");
const ORBIT: &str = include_str!("../examples/blackhole_q16_count.block");
const WARMUPS: usize = 50;
const K: usize = 1000;
const SEED: u64 = 0x9b03_2026_1209_abba;

// N7 changes the length of a single column. This information disappears
// when projecting the masks. Check the theorem's layout premise first.
fn masks(c: &RwContract) -> Option<RwMasks> {
    if c.nrows > c.mem_len / MAX_REGIONS
        || c.regions
            .iter()
            .enumerate()
            .any(|(r, d)| d.len != c.nrows || d.offset != r * c.nrows)
    {
        return None;
    }
    Some(RwMasks {
        ro_input_mask: c.ro_input_mask,
        obs_mask: c.obs_mask,
        has_obs_reg: c.has_obs_reg,
        obs_reg: c.obs_reg,
    })
}

pub fn online(p: &[Op], q: &[Op], c: &RwContract) -> bool {
    masks(c).is_some_and(|m| check_rewrite_v2(p, q, &m).is_ok())
}

fn shape(c: &RwContract, n: usize) -> RwContract {
    RwContract {
        nrows: n,
        mem_len: MAX_REGIONS * n,
        regions: regions(n),
        ..*c
    }
}

// Keep the original v1 diagnostic tests intact. Check every row count even
// for a rejected rewrite. Never let a failed comparison become a cache miss.
pub fn compare(
    label: &str,
    p: &[Op],
    q: &[Op],
    hints: &[RwHint],
    c: &RwContract,
) -> Result<(), RwErr> {
    let original = check_rewrite_v1(p, q, hints, c);
    let accepted = online(p, q, c);
    assert_eq!(
        accepted,
        original.is_ok(),
        "{label} v2 disagrees at {} rows",
        c.nrows
    );
    let uniform_verdict = if masks(c).is_none() {
        assert!(original == Err(RwErr::BadContract) && label == "N7");
        let twin = online(p, q, &shape(c, c.nrows));
        assert!(twin, "N7 uniform positive twin");
        twin
    } else {
        accepted
    };
    for n in 0..=8 {
        let old = check_rewrite_v1(p, q, hints, &shape(c, n));
        assert_eq!(
            uniform_verdict,
            old.is_ok(),
            "{label} v2 disagrees with v1 at {n} rows"
        );
    }
    original
}

// Project each low-level IR fixture onto uniform regions as a separate
// identity test. Its original execution test may use a nonuniform arena.
pub fn identity(label: &str, prog: &[Op], ro: u16, export: Option<u8>) {
    let mut c = contract_for(&[], ro, export.is_some(), 8);
    c.obs_mask = u16::MAX;
    if let Some(reg) = export {
        c.obs_reg = reg;
    }
    let _ = compare(label, prog, prog, &[], &c);
}

fn pair(src: &str) -> Result<(Program, Program), String> {
    let ast = crate::parser::parse(src).map_err(|d| d.message)?;
    let p = compile_source_beat_v1(&ast, None).map_err(|d| d.message)?;
    let q = compile_source_beat_v1_opt(&ast, None).map_err(|d| d.message)?;
    Ok((p, q))
}

fn contract(p: &Program) -> RwContract {
    contract_for(&p.cols, p.ro_input_mask, p.scalar_export.is_some(), 8)
}

fn literal(op: B, val: i64, left: bool) -> [Op; 3] {
    let (a, b) = if left { (1, 0) } else { (0, 1) };
    [
        Op::SetConst { dst: 0, val },
        Op::Fill { dst: 1, val_reg: 0 },
        Op::MapBin { dst: 2, a, b, op },
    ]
}

pub fn verify() -> Result<(), String> {
    if !block_q16_v2::q16_v2_witness()
        || block_rewrite_v2::witness_copy_add_v2().is_err()
        || block_rewrite_v2::witness_q16_pow2_to_sar().is_err()
        || !matches!(
            block_rewrite_v2::witness_q16_negpow2_rejects(),
            Err(RwErrV2::ObsRegionMismatch(2))
        )
    {
        return Err("Rung 2/3 witness failure".into());
    }
    for (name, src) in [("SourceBeat", SOURCE), ("Black-Hole", ORBIT)] {
        let (p, q) = pair(src)?;
        compare(name, &p.whole_ops, &q.whole_ops, &[], &contract(&p))
            .map_err(|_| format!("{name} rejected"))?;
    }
    // New syntax is intentionally outside the v1 sublanguage.
    let m = RwMasks {
        ro_input_mask: 1,
        obs_mask: 4,
        has_obs_reg: false,
        obs_reg: 0,
    };
    for s in 0..16 {
        let shift = literal(B::ShrS, 16 - s, false);
        let wrong = literal(B::ShrS, 15 - s, false);
        // When the input is itself a known power either operand is a
        // candidate. Both choices must still reach the same value number.
        for x in [0, 65536].into_iter().chain((0..16).map(|i| 1i64 << i)) {
            let prefix = [
                Op::SetConst { dst: 0, val: x },
                Op::Fill { dst: 0, val_reg: 0 },
            ];
            let shifted = [prefix.as_slice(), &shift].concat();
            for left in [false, true] {
                let mul = [prefix.as_slice(), &literal(B::Q16MulWide, 1i64 << s, left)].concat();
                if check_rewrite_v2(
                    &mul,
                    &shifted,
                    &RwMasks {
                        ro_input_mask: 0,
                        ..m
                    },
                )
                .is_err()
                {
                    return Err(format!("T_sar literal overlap x={x} s={s} left={left}"));
                }
            }
        }
        for left in [false, true] {
            let p = literal(B::Q16MulWide, 1i64 << s, left);
            if check_rewrite_v2(&p, &shift, &m).is_err()
                || check_rewrite_v2(&shift, &p, &m).is_err()
                || check_rewrite_v2(&p, &wrong, &m).is_ok()
            {
                return Err(format!("T_sar mismatch s={s} left={left}"));
            }
            for val in [-(1i64 << s), i64::MIN, 0, 3, 65536, 131072] {
                let bad = literal(B::Q16MulWide, val, left);
                if !matches!(
                    check_rewrite_v2(&bad, &shift, &m),
                    Err(RwErrV2::ObsRegionMismatch(2))
                ) {
                    return Err(format!("T_sar guard val={val} s={s} left={left}"));
                }
            }
        }
    }
    println!("  [PASS] Rung 3: legacy rewrites vs v1 at n=0..8, N7 layout guard + uniform twin, all 16 T_sar powers in both orders and directions, 576 literal overlaps, negative and off-by-one controls.");
    Ok(())
}

struct Case {
    name: String,
    p: Vec<Op>,
    q: Vec<Op>,
    c: RwContract,
    expect: bool,
}

impl Case {
    fn positive(name: String, p: Program, q: Program) -> Self {
        let c = contract(&p);
        Self {
            name,
            p: p.whole_ops,
            q: q.whole_ops,
            c,
            expect: true,
        }
    }

    fn nine_match_expected(&self) -> bool {
        let mut ok = true;
        for n in 0..=8 {
            let mut c = shape(&self.c, n);
            // Preserve the N7 malformed length at every size, including zero.
            if self.name == "N7" {
                c.regions[1].len = n + 1;
            }
            let r = check_rewrite_v1(black_box(&self.p), black_box(&self.q), &[], black_box(&c));
            ok &= black_box(r).is_ok() == self.expect;
        }
        ok
    }
}

fn corpus() -> Result<Vec<Case>, String> {
    let (s, t) = pair(SOURCE)?;
    let (p, q) = pair(ORBIT)?;
    crate::v1_tests::pin_step8b(&p, &q)?;
    let mut negatives = Vec::new();
    controls(&p, &q, |label, a, b, c| {
        let name = label.to_string();
        negatives.push(Case {
            name,
            p: a.to_vec(),
            q: b.to_vec(),
            c: RwContract { ..*c },
            expect: false,
        });
    })?;
    if negatives
        .iter()
        .filter(|x| x.name.starts_with("deletion-"))
        .count()
        != 41
        || !(1..=8).all(|n| negatives.iter().any(|x| x.name == format!("N{n}")))
    {
        return Err("missing v1 controls".into());
    }
    let mut cache = RewriteCacheSet::default();
    let ast = crate::parser::parse(ORBIT).map_err(|d| d.message)?;
    compile_with_cache(&ast, None, Some(&mut cache)).map_err(|d| d.message)?;
    for (name, bad) in [
        ("empty-cache", vec![]),
        ("changed-constant", cache.poison_constant_for_test()?),
    ] {
        negatives.push(Case {
            name: name.into(),
            p: p.whole_ops.clone(),
            q: bad,
            c: contract(&p),
            expect: false,
        });
    }
    let mut cases = vec![
        Case::positive("SourceBeat".into(), s, t),
        Case::positive("Black-Hole".into(), p, q),
    ];
    cases.extend(negatives);
    let mut rng = SEED;
    let mut count = 0;
    for i in 0..256 {
        let (src, _) = generated(i, &mut rng);
        let (a, b) = pair(&src)?;
        if a.whole_ops != b.whole_ops {
            count += 1;
            cases.push(Case::positive(format!("random-{count:02}"), a, b));
            if count == 20 {
                break;
            }
        }
    }
    if count != 20 {
        return Err("fewer than 20 changed random programs".into());
    }
    Ok(cases)
}

struct Stats {
    min: f64,
    median: f64,
    p95: f64,
    max: f64,
}
fn stats(mut ns: Vec<u128>, scale: f64) -> Stats {
    assert_eq!(ns.len(), K);
    ns.sort_unstable();
    let at = |i: usize| ns[i] as f64 / scale;
    Stats {
        min: at(0),
        median: (at(K / 2 - 1) + at(K / 2)) / 2.0,
        p95: at(K * 95 / 100 - 1),
        max: at(K - 1),
    }
}

fn sample(case: &Case, v2: bool) -> Result<u128, String> {
    let start = Instant::now();
    let verdict = if v2 {
        online(black_box(&case.p), black_box(&case.q), black_box(&case.c)) == case.expect
    } else {
        case.nine_match_expected()
    };
    let verdict = black_box(verdict);
    let ns = start.elapsed().as_nanos();
    if !verdict {
        return Err(format!("{} verdict changed (v2={v2})", case.name));
    }
    Ok(ns)
}

fn measure(case: &Case, rng: &mut u64) -> Result<(Stats, Stats), String> {
    for _ in 0..WARMUPS {
        sample(case, false)?;
        sample(case, true)?;
    }
    let mut old = Vec::with_capacity(K);
    let mut new = Vec::with_capacity(K);
    for _ in 0..K / 2 {
        let a = splitmix(rng) & 1 == 1;
        for v2 in [a, !a, !a, a] {
            let ns = sample(case, v2)?;
            if v2 {
                new.push(ns)
            } else {
                old.push(ns)
            }
        }
    }
    Ok((stats(old, 1000.), stats(new, 1000.)))
}

fn compile(src: &str) -> Result<Program, String> {
    let ast = crate::parser::parse(black_box(src)).map_err(|d| d.message)?;
    let mut cache = RewriteCacheSet::online();
    let p = compile_with_cache(&ast, None, Some(&mut cache)).map_err(|d| d.message)?;
    if cache.online_checks != 1 || cache.rejected != 0 || p.chunks.is_empty() {
        return Err(format!(
            "online replay count {} rejected {}",
            cache.online_checks, cache.rejected
        ));
    }
    Ok(p)
}

fn interactive(src: &str) -> Result<Stats, String> {
    let reference = pair(src)?.1;
    let mut samples = Vec::with_capacity(K);
    for i in 0..WARMUPS + K {
        let start = Instant::now();
        let p = black_box(compile(src)?);
        let ns = start.elapsed().as_nanos();
        if p.program_digest != reference.program_digest || p.whole_ops != reference.whole_ops {
            return Err("online compilation changed v1 output".into());
        }
        if i >= WARMUPS {
            samples.push(ns);
        }
    }
    Ok(stats(samples, 1_000_000.))
}

fn record(csv: &mut String, name: &str, path: &str, unit: &str, accepted: bool, s: &Stats) {
    use std::fmt::Write;
    writeln!(
        csv,
        "{name},{path},{accepted},{unit},{WARMUPS},{K},{:.6},{:.6},{:.6},{:.6},{SEED:#x}",
        s.min, s.median, s.p95, s.max
    )
    .unwrap();
    println!(
        "{name} {path} {unit} median {:.6} p95 {:.6} max {:.6}",
        s.median, s.p95, s.max
    );
}

pub fn time_check(args: &[String]) -> Result<(), String> {
    let path = match args {
        [] => None,
        [flag, path] if flag == "--csv" => Some(path),
        _ => return Err("usage: blockc time-check [--csv PATH]".into()),
    };
    let cases = corpus()?;
    let mut csv = String::from("case,path,accepted,unit,warmups,samples,min,median,p95,max,seed\n");
    let mut rng = SEED;
    let mut wins = 0;
    println!("Random ABBA/BAAB seed {SEED:#x}, {WARMUPS} warmups and {K} samples per arm, fresh optimizer per compile.");
    for case in &cases {
        let (v1, v2) = measure(case, &mut rng)?;
        record(&mut csv, &case.name, "v1-x9", "us", case.expect, &v1);
        let arm = if case.name == "N7" {
            "layout-guard"
        } else {
            "v2-x1"
        };
        record(&mut csv, &case.name, arm, "us", case.expect, &v2);
        wins += usize::from(v2.median < v1.median);
    }
    let mut pass = true;
    for (name, src) in [("SourceBeat", SOURCE), ("Black-Hole", ORBIT)] {
        let times = interactive(src).map_err(|e| format!("{name}: {e}"))?;
        record(&mut csv, name, "compile", "ms", true, &times);
        pass &= times.max < 60.;
    }
    if let Some(path) = path {
        let mut file =
            std::fs::File::create_new(path).map_err(|e| format!("cannot create {path}: {e}"))?;
        file.write_all(csv.as_bytes())
            .and_then(|_| file.sync_all())
            .map_err(|e| e.to_string())?;
        println!("Saved {path}");
    }
    println!(
        "Lower online median on {wins}/{} cases including N7 guard",
        cases.len()
    );
    if !pass {
        return Err("AC7: at least one compile reached 60 ms".into());
    }
    println!("PASS AC7: every measured compile under 60 ms");
    Ok(())
}
