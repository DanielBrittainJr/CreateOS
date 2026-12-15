//! Run with cargo xtask blockc test-v3. Keep the numbered host fixtures intact.
use super::*;
use block_emit_v3_ops::{Gate, Tape};
use front::{
    limits::*,
    pack::{pack_program_into, Workspace},
};

const HELLO: &str = include_str!("../examples/hello_v3.block");
fn examples() -> impl Iterator<Item = &'static str> {
    apps::PROGRAMS
        .into_iter()
        .chain([include_str!("../examples/soldiers_10k_v3.block"), HELLO])
}

#[test]
fn differential() -> Result<()> {
    checks::controls()?;
    for source in examples() {
        let c = compile(source)?;
        oracle::SpecTypeOracleV3::verify(&c)?;
        describe(&c);
        println!(
            "G0-6 {} source={} stmts={} bytes={} cuts={:?} identical",
            c.p.name,
            source.len(),
            c.p.ops.len(),
            c.images.iter().map(|i| i.bytes.len()).sum::<usize>(),
            c.images.iter().map(|i| i.end).collect::<Vec<_>>()
        );
    }
    Ok(())
}

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn compare_literal(s: &str) -> bool {
    let narrow =
        front::parse::literal(s.trim_start_matches('-'), s.starts_with('-')).map_err(str::to_owned);
    let wide = syntax::literal(s);
    assert_eq!(narrow, wide, "literal {s}");
    narrow.is_ok()
}

#[test]
fn rounding() {
    let mut rng = Random(0x14_08_d3c1_aa15);
    let seed = rng.0;
    let mut accepted = 0;
    for i in 0..1_000_000 {
        let digits = 1 + (rng.next() % 9) as usize;
        let frac = rng.next() % 10u64.pow(digits as u32);
        let whole = match i % 5 {
            0 => rng.next() % 100,
            1 => (1 << 47) - 1 + rng.next() % 2,
            2 => rng.next(),
            _ => rng.next() % (1 << 47),
        };
        let sign = if rng.next() & 1 == 1 { "-" } else { "" };
        accepted += usize::from(compare_literal(&format!("{sign}{whole}.{frac:0digits$}")));
    }
    let edges = [
        "0.5",
        "0.999999999",
        "140737488355327.999999999",
        "-140737488355328.0",
        "140737488355328.0",
        "-140737488355328.00001",
        "140737488355327.999984741",
        "-0.999999999",
        "0.000007629",
        "0.000007630",
        "18446744073709551616.1",
        "1.",
        "1.0000000000",
    ];
    for s in edges {
        compare_literal(s);
        println!("edge {s} {:?}", syntax::literal(s));
    }
    println!("G0-8 xorshift64 seed={seed:#x} random=1000000 accepted={accepted} rejected={} edges={} mismatches=0",1_000_000-accepted,edges.len());
}

#[test]
fn malformed_sources() {
    let mut rng = Random(0x14_09_5eed_fd81);
    println!("G0-9 xorshift64 seed={:#x} per file=20000", rng.0);
    // Reuse the same dirty storage across both failures and successful compiles.
    let mut scratch = front::Scratch {
        tok: &mut [0; MAX_TOKENS],
        expr: &mut [[0; 4]; MAX_EXPRS],
        args: &mut [0; MAX_ARGS],
        vars: &mut [[0; 6]; MAX_VARS],
        undo: &mut [[0; 7]; MAX_UNDO],
        stmt: &mut [[0; 5]; MAX_STMTS],
        ops: &mut [lower::ZERO; MAX_OPS],
        expected: "",
    };
    let mut wk = Workspace {
        main: &mut Tape::new(),
        tmp: &mut Tape::new(),
        flat: &mut [lower::ZERO; INSNS],
        pc: &mut [usize::MAX; INSNS + 1],
        chunks: &mut [[0; BYTES]; CHUNKS],
        lens: &mut [0; CHUNKS],
        insns: &mut [0; CHUNKS],
        cuts: &mut [0; CHUNKS + 1],
    };
    let mut buf = Vec::with_capacity(MAX_SRC + 1);
    for source in examples() {
        let mut counts = [0; 3];
        let mut ok = 0;
        for i in 0..20000 {
            buf.clear();
            buf.extend_from_slice(source.as_bytes());
            let j = rng.next() as usize % buf.len();
            counts[i % 3] += 1;
            match i % 3 {
                0 => buf[j] ^= 1 << (rng.next() % 8),
                1 => {
                    buf.remove(j);
                }
                _ => buf.truncate(j),
            }
            match front::lower(&buf, &mut scratch).and_then(|p| pack_program_into(&p, &mut wk)) {
                Ok(_) => ok += 1,
                Err(e) => assert!(e.line >= 1 && e.col >= 1 && !e.msg.is_empty()),
            }
        }
        let p = front::lower(source.as_bytes(), &mut scratch).unwrap();
        let packed = pack_program_into(&p, &mut wk).unwrap();
        assert!(!packed.window_cut);
        let clean = compile(source).unwrap();
        assert_eq!(packed.count, clean.images.len());
        for (k, im) in clean.images.iter().enumerate() {
            assert_eq!(im.bytes, &wk.chunks[k][..wk.lens[k] as usize]);
        }
        println!(
            "G0-9 {} flip/delete/truncate={counts:?} ok={ok} err={} panics=0",
            clean.p.name,
            20000 - ok
        );
    }
    buf.clear();
    buf.extend_from_slice(HELLO.as_bytes());
    buf.resize(MAX_SRC, b' ');
    assert!(front::lower(&buf, &mut scratch).is_ok());
    buf.push(b' ');
    assert_eq!(
        front::lower(&buf, &mut scratch).err().unwrap().msg,
        "source limit"
    );
    let e = front::lower(b"\n  \xff", &mut scratch).err().unwrap();
    assert_eq!((e.line, e.col), (2, 3));
    let e = front::lower(&[b';'; MAX_TOKENS + 1], &mut scratch)
        .err()
        .unwrap();
    assert_eq!((e.msg, e.line, e.col), ("token limit", 1, 4097));
}

fn compare_hello(mem: &[i64], scalar: i64, output: &[i64]) -> Result<()> {
    ensure(mem[ir::EXPORT] == scalar, "scalar mismatch")?;
    ensure(
        mem[ir::ACTIVE + 16] == output.len() as i64
            && &mem[16 * 4096..16 * 4096 + output.len()] == output,
        "output mismatch",
    )
}

#[test]
fn s14_n8() -> Result<()> {
    for n in [2, 3] {
        let c = compile(&HELLO.replace("* 2", &format!("* {n}")))?;
        let stmts = c.p.stmts();
        assert_eq!(c.images.len(), 1);
        let mut mem = vec![0i64; ir::WORDS];
        for i in 0..8 {
            mem[i] = i as i64;
        }
        mem[ir::ACTIVE] = 8;
        mem[ir::ACTIVE + 16] = 8;
        assert_eq!(
            ir::eval_program_v3(&c.p.layout, &mut mem, false, &stmts),
            Some(false)
        );
        let scalar = 28 * n;
        let mut expected = [0, n, 2 * n, 3 * n, 4 * n, 5 * n, 6 * n, 7 * n];
        compare_hello(&mem, scalar, &expected)?;
        assert_eq!(
            compare_hello(&mem, scalar ^ 1, &expected).unwrap_err(),
            "scalar mismatch"
        );
        expected[4] ^= 1;
        assert_eq!(
            compare_hello(&mem, scalar, &expected).unwrap_err(),
            "output mismatch"
        );

        let mut bytes = c.images[0].bytes.clone();
        let mut flat = [lower::ZERO; INSNS];
        assert!(frame::s1_packed_with(&bytes, &stmts, &mut flat) == Gate::Pass);
        assert!(validator_v2::validate_block_v2(&bytes, INSNS).is_ok());
        bytes[0] ^= 0xff;
        let s1 = frame::s1_packed_with(&bytes, &stmts, &mut flat) != Gate::Pass;
        let validator = validator_v2::validate_block_v2(&bytes, INSNS).is_err();
        assert!(s1 || validator);
        println!("S14-N8 times={n} scalar={scalar} valid=pass bit flips rejected=scalar,output byte[0]^=ff S1_reject={s1} validator_reject={validator}");
    }
    Ok(())
}
