use super::*;
const LIMIT_NS: u128 = 5_000_000;
pub fn latency() -> Result<()> {
    use std::{hint::black_box, time::Instant};
    let sources = apps::PROGRAMS;
    let baseline = apps::programs()?;
    let mut samples = [[0u128; 100]; 5];
    for i in 0..104 {
        for j in 0..5 {
            let x = (j + i) % 5;
            let start = Instant::now();
            let c = black_box(compile(black_box(sources[x]))?);
            let ns = start.elapsed().as_nanos();
            ensure(c.images == baseline[x].images, "non-deterministic image")?;
            if i >= 4 {
                samples[x][i - 4] = ns;
            }
        }
    }
    let mut ok = true;
    for (x, mut row) in samples.into_iter().enumerate() {
        let name = &baseline[x].p.name;
        println!("[V3 samples] {name} ns={row:?}");
        row.sort_unstable();
        let p99 = row[98];
        ok &= p99 < LIMIT_NS;
        println!("[V3 latency] {name} warm=4 n=100 min={} ns p50={} ns p99={p99} ns max={} ns gate < 5.0 ms",row[0],row[49],row[99]);
        println!("[V3 report-only] {name} p99 < 1.0 ms = {}", p99 < 1_000_000);
    }
    ensure(ok, "latency gate")
}
use oracle::SpecTypeOracleV3 as Oracle;
fn fixture(body: &str) -> String {
    format!("input ix:u32[4]; input small:u8[4]; input wide:i64[4]; input mask:u32[4]; input other:u32[4];
 beat check {{
    let d:u32[4]=fill(0); let e:u32[4]=iota(); let b:u8[4]=fill(0);
    let p:i64[4]=fill(0); let q:q16[4]=fill(0.0); let cond=1;
    {body} export cond;
 }}")
}

fn negative_case(count: &mut usize, source: &str, reason: &str) -> Result<()> {
    match compile(source) {
        Err(e) if e.contains(reason) => {
            *count += 1;
            println!(
                "[V3 negative_case {}] expected_rejection {e} bytes={}",
                *count,
                source.len()
            );
            Ok(())
        }
        Err(e) => Err(format!("expected {reason}, received {e} for {source:.500}")),
        Ok(_) => Err(format!(
            "expected_rejection {reason} accepted {source:.500}"
        )),
    }
}

pub fn controls() -> Result<()> {
    let mut n = 0;
    for (source, reason) in [
        ("beat x { export @; }", "punctuation"),
        ("beat x { export 0 }", "expected ;"),
        ("beat x { export 1;", "export must finish"),
        ("beat x { }", "must export"),
        ("beat x { export 0; } a", "must export"),
        ("beat x { let if=0; export 0; }", "identifier"),
        ("const a=1.2345678911;", "fraction"),
        ("const a=9223372036854775807.5;", "q16 overflow"),
        ("input a:u16[1];", "unknown type"),
        ("input a:u8[4097];", "outside"),
        ("input a:u8[-1];", "outside"),
        ("input a:i64[1]; table a:i64[1];", "duplicate name"),
        ("input a:i64[1]; carry a;", "requires table"),
        ("table a:i64[1]; carry a; carry a;", "duplicate carry"),
        (
            "table a:i64[1]; carry a; beat x { a=fill(1); export 0; }",
            "read-only",
        ),
        ("table a:i64[1]; beat x { export 0; }", "missing successor"),
        ("output a:u8[1]; beat x { export 1; }", "missing successor"),
        ("output a:u8[1]; beat x { export len(a); }", "uninitialized"),
        (
            "output a:u8[1]; beat x { let t=1; repeat up to 1 while(t){a=fill(0);} export t; }",
            "conditional initialization",
        ),
    ] {
        negative_case(&mut n, source, reason)?;
    }
    for (body, reason) in [
        ("let x=x;", "uninitialized"),
        ("let x=y;", "unknown value"),
        ("let d=3;", "duplicate name"),
        ("z=1;", "undeclared"),
        ("let a:i64[4]=a;", "uninitialized"),
        ("let z=ix;", "expected scalar"),
        ("ix=fill(1);", "read-only"),
        ("ix[0]=1;", "read-only"),
        ("d=small;", "width mismatch"),
        ("b=wide;", "width mismatch"),
        ("q=wide;", "width mismatch"),
        ("p=q;", "width mismatch"),
        ("b=fill(256);", "literal out"),
        ("d=fill(-1);", "literal out"),
        ("d=fill(ix);", "fill scalar"),
        ("b=iota();", "iota type"),
        ("d=ix+small;", "width mismatch"),
        ("q=q/2.0;", "operator"),
        ("p=i64(q);", "fixed cast"),
        ("p=q16_mul(ix,ix);", "q16_mul i64 column"),
        ("p=q16_mul(wide,ix);", "width mismatch"),
        ("d=ix<<64;", "shift"),
        ("let t=ix[small[1]];", "index width"),
        ("d[small[1]]=1;", "index width"),
        ("let t=reduce_bad(d);", "reduction"),
        ("d=gather(ix,small);", "gather index"),
        ("d=gather(ix,d);", "alias"),
        ("d=gather(d,ix);", "alias"),
        ("d=compact(d,mask);", "alias"),
        ("d=compact(ix,d);", "alias"),
        (
            "d=compact(ix,small+1); e=compact(ix,small+2); sort_by(d,e);",
            "live length",
        ),
        (
            "d=compact(ix,mask); e=compact(ix,other); sort_by(d,e);",
            "live length",
        ),
        ("d=compact(ix,mask); sort_by(d,e);", "live length"),
        (
            "d=compact(ix,e); e=e+1; p=compact(wide,e); sort_by(d,p);",
            "live length",
        ),
        ("let z:u32[3]=iota(); sort_by(z,e);", "live length"),
        ("let z:u32[3]=iota(); sort_by(d,e,z);", "live length"),
        ("let z:u32[3]=iota(); d=z;", "copy length"),
        ("let z:u32[3]=iota(); d=compact(ix,z);", "compact length"),
        ("sort_by(d,d);", "alias"),
        ("sort_by(d,e,d);", "alias"),
        ("sort_by(ix,d);", "alias"),
        ("sort_by(d,b);", "sort widths"),
        ("sort_by(b,e);", "sort widths"),
        ("sort_by(q,p);", "sort widths"),
        ("scatter_add(d,small,1);", "scatter index"),
        ("scatter_add(d,d,1);", "alias"),
        ("scatter_add(d,ix,d);", "alias"),
        ("scatter_add(ix,e,1);", "permission"),
        ("scatter_add(d,ix,wide);", "width mismatch"),
        ("scatter_fetch_add(d,small,1,p);", "scatter index"),
        ("scatter_fetch_add(d,ix,1,b);", "fetch widths"),
        ("scatter_fetch_add(d,ix,1,e);", "fetch widths"),
        ("scatter_fetch_add(d,ix,1,q);", "fetch widths"),
        ("scatter_fetch_add(b,ix,1,p);", "fetch widths"),
        ("scatter_fetch_add(p,ix,1,p);", "alias"),
        ("scatter_fetch_add(d,p,1,p);", "alias"),
        ("scatter_fetch_add(d,ix,1,wide);", "permission"),
        (
            "let z:i64[3]=iota(); scatter_fetch_add(d,ix,1,z);",
            "fetch widths",
        ),
        ("repeat up to 0 while(cond){cond=0;}", "zero fuel"),
        ("repeat up to 4097 while(cond){cond=0;}", "outside"),
        ("repeat up to 1 while(ix){cond=0;}", "condition register"),
        (
            "let t=small[0]; repeat up to 1 while(t){t=0;}",
            "condition register",
        ),
        ("repeat up to 1 while(cond){}", "empty repeat"),
        (
            "repeat up to 1 while(cond){repeat up to 1 while(cond){cond=0;}}",
            "nested repeat",
        ),
        (
            "repeat up to 1 while(cond){sort_by(d,e);}",
            "sort widths or nesting",
        ),
        (
            "repeat up to 1 while(cond){d=compact(ix,mask);}",
            "shape change",
        ),
        ("repeat up to 1 while(cond){export cond;}", "nested export"),
        (
            "for each x in ix { for each y in other { d=ix; } }",
            "nested vector",
        ),
        ("export 0;", "export must finish"),
    ] {
        negative_case(&mut n, &fixture(body), reason)?;
    }
    let decl = |kind: &str, n: usize| {
        (0..n)
            .map(|j| format!("{kind} c{kind}{j}:u32[1];"))
            .collect::<String>()
    };
    for (defs, err) in [
        (decl("input", 17), "RO region limit"),
        (decl("output", 17), "RW region limit"),
        (decl("input", 16) + &decl("output", 17), "RW region limit"),
        (
            decl("table", 16)
                + &(0..16)
                    .map(|j| format!("carry ctable{j};"))
                    .collect::<String>()
                + &decl("output", 1),
            "snapshot limit",
        ),
    ] {
        negative_case(&mut n, &(defs + "beat x { export 0; }"), err)?;
    }
    negative_case(
        &mut n,
        &fixture(&(0..32).map(|i| format!("let r{i}=1;")).collect::<String>()),
        "scalar register limit",
    )?;
    // One indivisible loop cannot use a second chunk. The straight sequence
    // can split at every statement, but still needs more than eight chunks.
    negative_case(
        &mut n,
        &fixture(&format!(
            "repeat up to 1 while(cond){{{}}}",
            "cond=cond+1;".repeat(200)
        )),
        "chunk budget",
    )?;
    negative_case(&mut n, &fixture(&"d=d+1;".repeat(400)), "chunk budget")?;
    ensure(n >= 45, "negative coverage")?;
    let mut positive = 0;
    for body in [
        "",
        "sort_by(d,e,b);",
        "d=compact(ix,mask); e=compact(ix,mask); sort_by(d,e);",
        "repeat up to 4096 while(cond){cond=0;}",
        "p=gather(wide,ix); scatter_fetch_add(d,ix,1,p);",
        "b=fill(255); d=u32(b);",
        "q=q*1.5;",
        "let low=ix[1] & 255; d=fill(low);",
        "for each x in ix {d=if (mask){ix}else{other};}",
        &"{let z:u8[4]=fill(0);}".repeat(18),
    ] {
        let c = compile(&fixture(body))?;
        Oracle::verify(&c)?;
        positive += 1;
    }
    let independent = oracle_controls(&compile(&fixture(""))?)?;
    println!("[V3 controls] positive_case={positive} negative_case={n} expected_rejection={n} SpecTypeOracleV3 independent_rejections={independent} PASS");
    Ok(())
}

// Physical IR cases bypass the parser, lowering and emitter entirely. Force
// rejection at the type/effect stage before any byte-level mismatch can help.
fn oracle_controls(base: &Compiled) -> Result<usize> {
    use Op::*;
    use Source::*;
    let mut n = 0;
    let mut reject = |p: &Program| -> Result<()> {
        match Oracle::check(p) {
            Ok(()) => Err(format!("accepted invalid IR #{}", n + 1)),
            Err(e) => {
                n += 1;
                println!("[SpecTypeOracleV3 {n}] expected_rejection {e}");
                Ok(())
            }
        }
    };
    let with = |nodes: Vec<Node>| {
        let mut p = base.p.clone();
        let end = p.ops.pop().unwrap();
        p.ops.extend(nodes);
        p.ops.push(end);
        p
    };
    let sort = |key, tag, payload| Node::Sort(ir::SortBy { key, tag, payload });
    let compact = |dst, mask| {
        Node::One(Compact {
            dst,
            src: 0,
            mask,
            dst_len_reg: 1,
        })
    };
    for op in [
        Copy { dst: 0, src: 16 },
        Copy { dst: 16, src: 1 },
        Copy { dst: 16, src: 2 },
        Copy { dst: 19, src: 20 },
        Iota { dst: 18 },
        Iota { dst: 31 },
        Iota { dst: 32 },
        Fill {
            dst: 18,
            val: Imm(256),
        },
        Fill {
            dst: 16,
            val: Imm(-1),
        },
        Fill {
            dst: 16,
            val: Reg(3),
        },
        Fill {
            dst: 18,
            val: Col(1),
        },
        Const { dst: 32, val: 1 },
        Move { dst: 2, src: 31 },
        ScalarStore {
            region: 0,
            idx_reg: 0,
            val_reg: 0,
        },
        ScalarLoad {
            dst: 1,
            region: 29,
            idx_reg: 0,
        },
        ScalarLoad {
            dst: 1,
            region: 0,
            idx_reg: 5,
        },
        SetBinImm {
            dst: 1,
            a: 0,
            op: Bin::Shl,
            imm: 64,
        },
        Gather {
            dst: 16,
            table: 0,
            idx: 1,
        },
        Gather {
            dst: 16,
            table: 16,
            idx: 0,
        },
        Gather {
            dst: 16,
            table: 0,
            idx: 16,
        },
        ScatterAddImm {
            dst: 16,
            idx: 1,
            imm: 1,
        },
        ScatterAddImm {
            dst: 16,
            idx: 16,
            imm: 1,
        },
        Scatter {
            dst: 16,
            idx: 0,
            val: Col(16),
        },
        Scatter {
            dst: 16,
            idx: 0,
            val: Col(2),
        },
        Compact {
            dst: 16,
            src: 16,
            mask: 3,
            dst_len_reg: 1,
        },
        Compact {
            dst: 16,
            src: 0,
            mask: 16,
            dst_len_reg: 1,
        },
        Select {
            dst: 16,
            cond: 3,
            t: 17,
            f: 18,
        },
    ] {
        reject(&with(vec![Node::One(op)]))?;
    }
    for (dst, idx, prev_dst) in [
        (18, 0, 19),
        (16, 0, 18),
        (16, 0, 17),
        (16, 0, 20),
        (19, 0, 19),
        (16, 19, 19),
        (16, 1, 19),
        (16, 0, 2),
    ] {
        reject(&with(vec![Node::One(ScatterFetchAddImm {
            dst,
            idx,
            imm: 1,
            prev_dst,
        })]))?;
    }
    for (k, t, p) in [
        (16, 16, None),
        (18, 17, None),
        (16, 18, None),
        (16, 20, None),
        (0, 16, None),
        (16, 17, Some(17)),
        (16, 17, Some(2)),
    ] {
        reject(&with(vec![sort(k, t, p)]))?;
    }
    reject(&with(vec![compact(16, 3), sort(16, 17, None)]))?;
    reject(&with(vec![
        compact(16, 3),
        compact(17, 4),
        sort(16, 17, None),
    ]))?;
    reject(&with(vec![
        compact(16, 17),
        Node::One(Iota { dst: 17 }),
        compact(17, 3),
        sort(16, 17, None),
    ]))?;
    for (c, f, b) in [
        (0, 0, vec![Iota { dst: 16 }]),
        (0, 4097, vec![Iota { dst: 16 }]),
        (3, 1, vec![Iota { dst: 16 }]),
        (0, 1, vec![]),
        (0, 2, vec![ExportScalar { src: 0 }]),
    ] {
        reject(&with(vec![Node::Repeat(c, f, b)]))?;
    }
    let mut p = base.p.clone();
    p.ops.pop();
    reject(&p)?;
    for change in 0..10 {
        let mut p = base.p.clone();
        match change {
            0 => p.layout.ro |= 1 << 16,
            1 => p.layout.rw |= 1,
            2 => p.layout.cap[0] = 4097,
            3 => p.types[16] = Byte,
            4 => p.outputs = 17,
            5 => p.tables = vec![(0, None)],
            6 => {
                p.tables.push((0, None));
                p.carry = vec![0, 0];
            }
            7 => {
                p.outputs = 2;
                p.tables = vec![(0, Some(16)), (3, Some(16))];
            }
            8 => {
                p.outputs = 1;
                p.tables = vec![(1, Some(16))];
            }
            _ => p.names[0].clear(),
        }
        reject(&p)?;
    }
    for i in 0..6 {
        let mut c = base.clone();
        match i {
            0 => c.images = vec![c.images[0].clone(); 9],
            1 => c.images[0].count = 513,
            2 => c.images[0].bytes.resize(4097, 0),
            3 => c.images[0].end = 0,
            4 => c.images.clear(),
            _ => c.images[0].bytes[0] ^= 1,
        }
        let reason = Oracle::verify(&c)
            .err()
            .ok_or_else(|| format!("accepted invalid chunk {i}"))?;
        println!("[SpecTypeOracleV3 image {i}] expected_rejection {reason}");
        n += 1;
    }
    Ok(n)
}
