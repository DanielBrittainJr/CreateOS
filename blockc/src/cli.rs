//! Phase 1 Block Language v0 CLI subcommands:
//!   `blockc check <file.block> [--strict-ports] [--strict-pre] [--dedup-reads]`
//!   `blockc dump <file.block> [--dedup-reads]`
//!   `blockc compile <file.block> [--no-opt] [--no-fuse] [--dedup-reads]`
//!   `blockc run <file.block> [--beat NAME] [--rows N] [--beats B] [--seed S] [--no-opt] [--no-fuse] [--dedup-reads]`

use std::fs;
use std::io::Read;

use block_emit::{emit_block_x86, optimize_block_x86};
use block_ir::{interp_block, MAX_COLS, MAX_ROWS};

use crate::lower::{
    compile_beat, compile_beat_with_observers, compute_live_intervals, format_col_mask,
    lower_program, print_permission_card, LowerOptions, LoweredProgram,
};
use crate::lexer::MAX_SOURCE_BYTES;
use crate::parser::parse;
use crate::resolve::{resolve_program, CheckOptions};
use crate::{fmt_node, format_hex, ExecBlock, GuardedTable};

struct CliFlags {
    path: String,
    strict_ports: bool,
    strict_pre: bool,
    dedup_reads: bool,
    enable_opt: bool,
    enable_fuse: bool,
    rows: usize,
    beats: usize,
    beat: Option<String>,
    seed: u64,
    inits: Vec<(String, Vec<String>)>,
    out_path: Option<String>,
}

fn parse_cli_flags(sub: &str, args: &[String]) -> Result<CliFlags, String> {
    let mut path: Option<String> = None;
    let mut strict_ports = false;
    let mut strict_pre = false;
    let mut dedup_reads = false;
    let mut enable_opt = sub != "run-v1";
    let mut opt_seen = false;
    let mut enable_fuse = true;
    let mut rows = 8usize;
    let mut beats = 1usize;
    let mut beat: Option<String> = None;
    let mut seed = 0x1234_5678_9ABC_DEF0u64;
    let mut inits: Vec<(String, Vec<String>)> = Vec::new();
    let mut out_path: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--strict-ports" | "--strict-pre" | "--dedup-reads" | "--no-fuse" | "--out"
                if sub == "run-v1" => return Err(format!("unsupported run-v1 flag `{}`", args[i])),
            "--strict-ports" => strict_ports = true,
            "--strict-pre" => strict_pre = true,
            "--dedup-reads" => dedup_reads = true,
            "--opt" | "--no-opt" if sub == "run-v1" => {
                if opt_seen { return Err("choose --opt or --no-opt once".into()); }
                enable_opt = args[i] == "--opt";
                opt_seen = true;
            }
            "--no-opt" => enable_opt = false,
            "--no-fuse" => enable_fuse = false,
            "--rows" => {
                i += 1;
                let s = args.get(i).ok_or("--rows requires an integer 0..=64")?;
                rows = s.parse::<usize>().map_err(|_| format!("invalid --rows `{s}`"))?;
                if rows > MAX_ROWS {
                    return Err(format!("--rows {rows} exceeds MAX_ROWS ({MAX_ROWS})"));
                }
            }
            "--beats" => {
                i += 1;
                let s = args.get(i).ok_or("--beats requires an integer 1..=1000000")?;
                beats = s.parse::<usize>().map_err(|_| format!("invalid --beats `{s}`"))?;
                if beats == 0 || beats > 1_000_000 {
                    return Err("--beats must be within 1..=1000000".into());
                }
            }
            "--beat" => {
                i += 1;
                let s = args.get(i).ok_or("--beat requires a beat name")?;
                beat = Some(s.clone());
            }
            "--seed" => {
                i += 1;
                let s = args.get(i).ok_or("--seed requires a u64")?;
                seed = if let Some(hex) = s.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex --seed `{s}`"))?
                } else {
                    s.parse::<u64>().map_err(|_| format!("invalid --seed `{s}`"))?
                };
            }
            "--init" => {
                i += 1;
                let s = args.get(i).ok_or("--init requires `col=v0,v1,...`")?;
                let (col, rest) = s
                    .split_once('=')
                    .ok_or_else(|| format!("invalid --init `{s}` (expected `col=v0,v1,...`)"))?;
                let vals: Vec<String> = rest
                    .split(',')
                    .map(|v| v.trim().to_string())
                    .filter(|v| !v.is_empty())
                    .collect();
                inits.push((col.trim().to_string(), vals));
            }
            "--out" => {
                i += 1;
                let s = args.get(i).ok_or("--out requires a file path")?;
                out_path = Some(s.clone());
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown flag `{other}` for `blockc {sub}`"));
            }
            file => {
                if path.is_some() {
                    return Err(format!("unexpected extra argument `{file}` for `blockc {sub}`"));
                }
                path = Some(file.to_string());
            }
        }
        i += 1;
    }

    let path = path.ok_or_else(|| format!("usage: blockc {sub} <file.block> [flags]"))?;
    Ok(CliFlags {
        path,
        strict_ports,
        strict_pre,
        dedup_reads,
        enable_opt,
        enable_fuse,
        rows,
        beats,
        beat,
        seed,
        inits,
        out_path,
    })
}

fn parse_q16_cli_value(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    let (neg, body) = if let Some(rest) = s.strip_prefix('-') {
        (true, rest)
    } else if let Some(rest) = s.strip_prefix('+') {
        (false, rest)
    } else {
        (false, s)
    };
    let (int_str, frac_str) = match body.split_once('.') {
        Some((a, b)) => (a, b),
        None => (body, ""),
    };
    let int_part: u128 = int_str
        .replace('_', "")
        .parse::<u128>()
        .map_err(|_| format!("invalid q16 value `{raw}`"))?;
    let mut frac_num: u128 = 0;
    let mut frac_digits: u32 = 0;
    for ch in frac_str.chars() {
        if ch == '_' {
            continue;
        }
        let d = ch
            .to_digit(10)
            .ok_or_else(|| format!("invalid q16 fraction in `{raw}`"))?;
        if frac_digits < 18 {
            frac_num = frac_num * 10 + (d as u128);
            frac_digits += 1;
        }
    }
    let denom = 10u128.pow(frac_digits);
    let total = int_part.checked_mul(65536)
        .and_then(|v| v.checked_add((frac_num * 65536 + denom / 2) / denom))
        .ok_or_else(|| format!("q16 value `{raw}` overflows signed 64-bit range"))?;
    if total > (i64::MAX as u128) + neg as u128 {
        return Err(format!("q16 value `{raw}` overflows signed 64-bit range"));
    }
    let bits = total as u64;
    Ok(if neg { 0u64.wrapping_sub(bits) } else { bits })
}

fn parse_init(cty: crate::ast::ColType, col_name: &str, raw: &str) -> Result<u64, String> {
    Ok(match cty {
        crate::ast::ColType::Q16 => parse_q16_cli_value(raw)?,
        crate::ast::ColType::I64 => raw
            .parse::<i64>()
            .map(|v| v as u64)
            .map_err(|_| format!("invalid i64 value `{raw}` for column `{col_name}`"))?,
        crate::ast::ColType::U64 => {
            if let Some(hex) = raw.strip_prefix("0x") {
                u64::from_str_radix(hex, 16)
                    .map_err(|_| format!("invalid hex u64 `{raw}` for `{col_name}`"))?
            } else {
                raw.parse::<u64>()
                    .map_err(|_| format!("invalid u64 value `{raw}` for `{col_name}`"))?
            }
        }
    })
}

fn init_guarded_table(flags: &CliFlags, lowered: &LoweredProgram) -> Result<GuardedTable, String> {
    if flags.inits.is_empty() {
        return Ok(GuardedTable::new_seeded(flags.seed));
    }
    let mut hw = GuardedTable::new_zeroed();
    for (col_name, vals) in &flags.inits {
        let Some(&cid) = lowered.schema.name_to_col.get(col_name) else {
            return Err(format!(
                "--init references unknown column `{col_name}` in `{}`",
                lowered.schema.name
            ));
        };
        let cty = lowered.schema.col_types[cid as usize];
        for (r, raw) in vals.iter().enumerate() {
            if r >= MAX_ROWS {
                return Err(format!("--init `{col_name}` exceeds MAX_ROWS ({MAX_ROWS})"));
            }
            let bits = parse_init(cty, col_name, raw)?;
            hw.cols[cid as usize][r] = bits;
        }
    }
    Ok(hw)
}

/// Read at most `MAX_SOURCE_BYTES + 1` bytes from disk before UTF-8 validation and lexing.
pub fn read_source_bounded(path: &str) -> Result<String, String> {
    let file = fs::File::open(path).map_err(|e| format!("failed to read `{path}`: {e}"))?;
    let mut buf = Vec::new();
    file.take((MAX_SOURCE_BYTES + 1) as u64)
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed to read `{path}`: {e}"))?;
    if buf.len() > MAX_SOURCE_BYTES {
        return Err(format!(
            "source file `{path}` exceeds MAX_SOURCE_BYTES ({MAX_SOURCE_BYTES} bytes)"
        ));
    }
    String::from_utf8(buf).map_err(|e| format!("source file `{path}` is not valid UTF-8: {e}"))
}

fn load_and_lower(flags: &CliFlags) -> Result<(String, crate::ast::ProgramAst, LoweredProgram), String> {
    let src = read_source_bounded(&flags.path)?;
    let ast = parse(&src).map_err(|d| d.render(&flags.path, &src))?;
    let resolved = resolve_program(
        &ast,
        CheckOptions {
            strict_ports: flags.strict_ports,
            strict_pre: flags.strict_pre,
        },
    )
    .map_err(|d| d.render(&flags.path, &src))?;
    let lowered = lower_program(
        &resolved,
        LowerOptions {
            dedup_reads: flags.dedup_reads,
            prune_unused_lets: true,
        },
    )
    .map_err(|d| d.render(&flags.path, &src))?;
    for w in &lowered.warnings {
        eprintln!("{}", w.render(&flags.path, &src));
    }
    Ok((src, ast, lowered))
}

fn select_beat<'a>(
    lowered: &'a LoweredProgram,
    flags: &CliFlags,
) -> Result<(usize, &'a crate::resolve::ResolvedBeat), String> {
    match &flags.beat {
        Some(name) => lowered
            .beats
            .iter()
            .enumerate()
            .find(|(_, b)| b.name == *name)
            .ok_or_else(|| {
                let avail: Vec<&str> = lowered.beats.iter().map(|b| b.name.as_str()).collect();
                format!(
                    "unknown --beat `{name}` in `{}` (available: {})",
                    flags.path,
                    avail.join(", ")
                )
            }),
        None => {
            if lowered.beats.len() > 1 {
                let avail: Vec<&str> = lowered.beats.iter().map(|b| b.name.as_str()).collect();
                return Err(format!(
                    "`{}` defines multiple beats ({}); specify --beat <name>",
                    flags.path,
                    avail.join(", ")
                ));
            }
            Ok((0, &lowered.beats[0]))
        }
    }
}

pub fn cmd_check(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("check", args)?;
    let (_, _, lowered) = load_and_lower(&flags)?;
    println!("OK: `{}` passed lexical, syntactic, effect, capability, and Gate 8 checks.", flags.path);
    print_permission_card(&lowered);
    Ok(())
}

pub fn cmd_dump(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("dump", args)?;
    let (_, ast, lowered) = load_and_lower(&flags)?;
    println!("=== Canonical Parenthesized AST (`{}`) ===", flags.path);
    print!("{}", ast.dump());
    println!("\n=== Canonical Verified BlockIr & Live Intervals ===");
    for lb in &lowered.blocks {
        let ir = &lb.ir;
        let eb = emit_block_x86(ir);
        let intervals = compute_live_intervals(ir);
        println!(
            "  block `{}`: nodes={}/{} read_mask={:#04x} ({}) write_col={} domain={} cap={:#04x} x86={}B/{} insns digest={:#018x}",
            lb.name,
            ir.node_count(),
            lb.budget,
            ir.read_mask(),
            format_col_mask(&lowered.schema, ir.read_mask()),
            ir.write_col(),
            ir.domain_id(),
            ir.cap_mask(),
            eb.len(),
            eb.insn_count(),
            eb.digest()
        );
        for i in 0..ir.node_count() {
            if let Some(n) = ir.node_at(i) {
                let (def, last_use) = intervals[i];
                println!("    %{i:02} = {:<24} live=[{def}, {last_use}]", fmt_node(n));
            }
        }
    }
    println!();
    print_permission_card(&lowered);
    Ok(())
}

pub fn cmd_compile(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("compile", args)?;
    let (_, _, lowered) = load_and_lower(&flags)?;
    print_permission_card(&lowered);

    if lowered.beats.is_empty() {
        println!("\n=== Compiled Standalone Blocks (x86-64 Verified) ===");
        for lb in &lowered.blocks {
            let (ir, eb) = if flags.enable_opt {
                optimize_block_x86(&lb.ir)
            } else {
                (lb.ir, emit_block_x86(&lb.ir))
            };
            println!(
                "  [{}] nodes={} -> {}B, {} insns, digest={:#018x}",
                lb.name,
                ir.node_count(),
                eb.len(),
                eb.insn_count(),
                eb.digest()
            );
            println!("    hex: {}", format_hex(eb.as_bytes()));
        }
    } else {
        for bt in &lowered.beats {
            println!("\n=== Compiled Beat `{}` (opt={} fuse={}) ===", bt.name, flags.enable_opt, flags.enable_fuse);
            let steps = compile_beat(&lowered, bt, flags.enable_opt, flags.enable_fuse)?;
            for (si, st) in steps.iter().enumerate() {
                println!(
                    "  step {si} [{}] fused={} nodes={} write_col={} -> {}B, {} insns, digest={:#018x}",
                    st.label,
                    st.was_fused,
                    st.ir.node_count(),
                    st.ir.write_col(),
                    st.emitted.len(),
                    st.emitted.insn_count(),
                    st.emitted.digest()
                );
            }
        }
    }
    Ok(())
}

pub fn cmd_run_v1(args: &[String]) -> Result<(), String> {
    use crate::run_v1::{active, locked, publisher, Runner};
    use beat_pub::{MAX_PUB_COLS, MAX_PUB_ROWS};
    let flags = parse_cli_flags("run-v1", args)?;
    if flags.rows > MAX_PUB_ROWS {
        return Err(format!("run-v1 accepts 0..={MAX_PUB_ROWS} rows per published beat"));
    }
    let src = read_source_bounded(&flags.path)?;
    let ast = parse(&src).map_err(|d| d.render(&flags.path, &src))?;
    let compile = if flags.enable_opt { crate::lower_v1::compile_source_beat_v1_opt }
        else { crate::lower_v1::compile_source_beat_v1 };
    let p = compile(&ast, flags.beat.as_deref())
        .map_err(|d| d.render(&flags.path, &src))?;
    let mut cols = [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
    if flags.inits.is_empty() {
        let mut x = flags.seed ^ 0x9e37_79b9_7f4a_7c15;
        for col in &mut cols[..p.cols.len()] {
            for v in &mut col[..flags.rows] {
                x ^= x >> 12;
                x ^= x << 25;
                x ^= x >> 27;
                *v = x.wrapping_mul(0x2545_f491_4f6c_dd1d) as i64;
            }
        }
    }
    for (name, vals) in &flags.inits {
        let i = p
            .cols
            .iter()
            .position(|c| c.name == *name)
            .ok_or_else(|| format!("unknown --init column `{name}`"))?;
        if vals.len() > flags.rows {
            return Err(format!("--init {name} exceeds --rows"));
        }
        for (r, raw) in vals.iter().enumerate() {
            cols[i][r] = parse_init(p.cols[i].ty, name, raw)? as i64;
        }
    }
    let host = publisher(cols, flags.rows, p.cols.len(), 0)?;
    let mut runner = Runner::new(&ast, &p)?;
    println!(
        "{} | {} | {} rows | {} ops | {} chunks | SHA-256 {}",
        p.name,
        crate::lower_v1::Q16_MODE,
        flags.rows,
        p.whole_ops.len(),
        p.chunks.len(),
        format_hex(&p.program_digest).replace(' ', "")
    );
    println!(
        "IR certificate at {MAX_PUB_ROWS} rows | work bound {} | model parallel span {}",
        p.work_bound, p.model_parallel_span
    );
    for (i, chunk) in p.chunks.iter().enumerate() {
        println!(
            "  chunk {} | ops {:?} | {} bytes | {} instructions | scalar {}",
            i + 1,
            chunk.range,
            chunk.emitted.len(),
            chunk.emitted.insn_count(),
            chunk.emitted.has_scalar_export()
        );
        println!("    SHA-256 {}", chunk.emitted.sha256().words.iter().map(|w| format!("{w:08x}")).collect::<String>());
    }
    let mut retired = active(&host)?.slot;
    for _ in 0..flags.beats {
        let (_, snapshot) = runner.attempt(&host, false)?;
        locked(&host, |s| s.recycle_retired_slot(retired).map_err(|_| "slot recycle failed".into()))?;
        retired = snapshot.slot;
        println!("beat {} | cursor {} | AST = IR v1 = live x86-64", snapshot.version, snapshot.cursor);
        for (i, c) in p.cols.iter().enumerate() {
            let values = &snapshot.cols[i][..snapshot.nrows];
            match c.ty {
                crate::ast::ColType::U64 => {
                    println!("  {} = {:?}", c.name, values.iter().map(|&x| x as u64).collect::<Vec<_>>())
                }
                crate::ast::ColType::Q16 => println!("  {} (Q16 raw) = {values:?}", c.name),
                crate::ast::ColType::I64 => println!("  {} = {values:?}", c.name),
            }
        }
        if let Some(name) = &p.scalar_export {
            println!("  export {name} = {}", snapshot.scalar_export);
        }
    }
    Ok(())
}

pub fn cmd_run(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("run", args)?;
    println!("q16=narrow-v0");
    let (_, _, lowered) = load_and_lower(&flags)?;
    print_permission_card(&lowered);

    let mut hw = init_guarded_table(&flags, &lowered)?;
    let mut ref_ts = hw.to_verified_table(flags.rows);

    if lowered.blocks.is_empty() {
        return Err(format!(
            "`{}` declares no blocks to execute",
            flags.path
        ));
    }

    let mut eliminated_mask = 0u8;

    if lowered.beats.is_empty() {
        if let Some(ref bname) = flags.beat {
            return Err(format!(
                "--beat `{bname}` requested, but `{}` declares no beats",
                flags.path
            ));
        }
        let mut execs = Vec::new();
        for lb in &lowered.blocks {
            let (_opt_ir, eb) = if flags.enable_opt {
                optimize_block_x86(&lb.ir)
            } else {
                (lb.ir, emit_block_x86(&lb.ir))
            };
            // Reference interpreter ALWAYS executes raw `lb.ir` so optimization is verified too.
            execs.push((lb.ir, ExecBlock::from_emitted(&eb)?));
        }
        for beat_idx in 0..flags.beats {
            for (raw_ir, ex) in &execs {
                let _ = interp_block(raw_ir, &mut ref_ts);
                ex.call(&mut hw.cols, flags.rows);
                hw.check_guards()?;
            }
            // Verify bit-for-bit match against verified interpreter on all columns after every beat
            for c in 0..MAX_COLS {
                for r in 0..MAX_ROWS {
                    if hw.cols[c][r] != ref_ts.get(c, r).unwrap() {
                        return Err(format!(
                            "silicon mismatch at beat={} col={c} row={r}",
                            beat_idx + 1
                        ));
                    }
                }
            }
        }
    } else {
        let (bt_idx, bt) = select_beat(&lowered, &flags)?;
        let raw_steps: Vec<_> = lowered.steps_for_beat(bt_idx).iter().map(|s| s.ir).collect();
        let compiled = compile_beat(&lowered, bt, flags.enable_opt, flags.enable_fuse)?;
        let mut execs = Vec::new();
        for st in &compiled {
            if let Some(ec) = st.eliminated_write_col {
                eliminated_mask |= 1u8 << ec;
            }
            execs.push(ExecBlock::from_emitted(&st.emitted)?);
        }

        // Verify bit-for-bit observational equivalence on all observable AND non-eliminated columns
        // after EVERY beat (never only at the end).
        let obs = bt.exported_mask | bt.effective_pre_mask;
        for beat_num in 0..flags.beats {
            for ir in &raw_steps {
                let _ = interp_block(ir, &mut ref_ts);
            }
            for ex in &execs {
                ex.call(&mut hw.cols, flags.rows);
                hw.check_guards()?;
            }
            for c in 0..MAX_COLS {
                let bit = 1u8 << (c as u8);
                let must_match = (obs & bit) != 0 || (eliminated_mask & bit) == 0;
                if must_match {
                    for r in 0..MAX_ROWS {
                        let got = hw.cols[c][r];
                        let exp = ref_ts.get(c, r).unwrap();
                        if got != exp {
                            return Err(format!(
                                "beat `{}` observable mismatch at beat={} col={c} row={r}: hw={got:#018x} ref={exp:#018x}",
                                bt.name,
                                beat_num + 1
                            ));
                        }
                    }
                }
            }
        }
    }

    println!(
        "\n=== Executed `{}` on Live x86-64 Silicon (rows={}, beats={}, bit-exact vs verified interpreter) ===",
        flags.path, flags.rows, flags.beats
    );
    let show_rows = flags.rows.min(4);
    for c in 0..MAX_COLS {
        if lowered.schema.is_shadow_slot(c) {
            continue;
        }
        if let Some(name) = &lowered.schema.col_names[c] {
            let bit = 1u8 << (c as u8);
            if (eliminated_mask & bit) != 0 {
                println!("  col{c} ({name}): [eliminated by verified fusion]");
                continue;
            }
            let tag = if (lowered.schema.exported_mask & bit) != 0 {
                " [export]"
            } else {
                ""
            };
            let cty = lowered.schema.col_types[c];
            let vals: Vec<String> = (0..show_rows)
                .map(|r| {
                    let v = hw.cols[c][r];
                    match cty {
                        crate::ast::ColType::Q16 => {
                            format!("{:.4} ({v:#018x})", (v as i64) as f64 / 65536.0)
                        }
                        crate::ast::ColType::I64 => format!("{} ({v:#018x})", v as i64),
                        crate::ast::ColType::U64 => format!("{v:#018x}"),
                    }
                })
                .collect();
            println!("  col{c} ({name}{tag}): [{}]", vals.join(", "));
        }
    }
    Ok(())
}


/// Execute a `.block` program on live x86-64 silicon and record beat-by-beat JSON trajectory
/// for every exported (or logical) column, verified bit-exact against `block_ir::interp_block`.
pub fn cmd_trace(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("trace", args)?;
    let (_, _, lowered) = load_and_lower(&flags)?;
    if lowered.blocks.is_empty() {
        return Err(format!("`{}` declares no blocks to execute", flags.path));
    }

    let mut hw = init_guarded_table(&flags, &lowered)?;
    let mut ref_ts = hw.to_verified_table(flags.rows);

    let mut cols_to_record: Vec<(usize, String, crate::ast::ColType)> = Vec::new();
    let mut recorded_mask = 0u8;
    for c in 0..MAX_COLS {
        if lowered.schema.is_shadow_slot(c) {
            continue;
        }
        if let Some(name) = &lowered.schema.col_names[c] {
            let bit = 1u8 << (c as u8);
            if lowered.schema.exported_mask == 0 || (lowered.schema.exported_mask & bit) != 0 {
                cols_to_record.push((c, name.clone(), lowered.schema.col_types[c]));
                recorded_mask |= bit;
            }
        }
    }

    let mut frames: Vec<Vec<Vec<u64>>> = Vec::with_capacity(flags.beats + 1);
    let snapshot = |table: &GuardedTable, cols: &[(usize, String, crate::ast::ColType)], nrows: usize| {
        cols.iter()
            .map(|(c, _, _)| (0..nrows).map(|r| table.cols[*c][r]).collect::<Vec<u64>>())
            .collect::<Vec<Vec<u64>>>()
    };
    frames.push(snapshot(&hw, &cols_to_record, flags.rows));

    let mut eliminated_mask = 0u8;
    let mut total_bytes = 0usize;
    let mut total_insns = 0usize;

    if lowered.beats.is_empty() {
        if let Some(ref bname) = flags.beat {
            return Err(format!(
                "--beat `{bname}` requested, but `{}` declares no beats",
                flags.path
            ));
        }
        let mut execs = Vec::new();
        for lb in &lowered.blocks {
            let (_opt_ir, eb) = if flags.enable_opt {
                optimize_block_x86(&lb.ir)
            } else {
                (lb.ir, emit_block_x86(&lb.ir))
            };
            total_bytes += eb.len();
            total_insns += eb.insn_count();
            execs.push((lb.ir, ExecBlock::from_emitted(&eb)?));
        }
        for beat_num in 0..flags.beats {
            for (raw_ir, ex) in &execs {
                let _ = interp_block(raw_ir, &mut ref_ts);
                ex.call(&mut hw.cols, flags.rows);
                hw.check_guards()?;
            }
            for c in 0..MAX_COLS {
                for r in 0..MAX_ROWS {
                    if hw.cols[c][r] != ref_ts.get(c, r).unwrap() {
                        return Err(format!(
                            "trace silicon mismatch at beat={} col={c} row={r}",
                            beat_num + 1
                        ));
                    }
                }
            }
            frames.push(snapshot(&hw, &cols_to_record, flags.rows));
        }
    } else {
        let (bt_idx, bt) = select_beat(&lowered, &flags)?;
        let raw_steps: Vec<_> = lowered.steps_for_beat(bt_idx).iter().map(|s| s.ir).collect();
        // Pass all recorded trace columns as explicit observers so verified fusion never
        // eliminates a column that `cmd_trace` outputs into the JSON trajectory.
        let compiled = compile_beat_with_observers(
            &lowered,
            bt,
            recorded_mask,
            flags.enable_opt,
            flags.enable_fuse,
        )?;
        let mut execs = Vec::new();
        for st in &compiled {
            if let Some(ec) = st.eliminated_write_col {
                eliminated_mask |= 1u8 << ec;
            }
            total_bytes += st.emitted.len();
            total_insns += st.emitted.insn_count();
            execs.push(ExecBlock::from_emitted(&st.emitted)?);
        }
        let obs = bt.exported_mask | bt.effective_pre_mask | recorded_mask;
        for beat_num in 0..flags.beats {
            for ir in &raw_steps {
                let _ = interp_block(ir, &mut ref_ts);
            }
            for ex in &execs {
                ex.call(&mut hw.cols, flags.rows);
                hw.check_guards()?;
            }
            for c in 0..MAX_COLS {
                let bit = 1u8 << (c as u8);
                if (obs & bit) != 0 || (eliminated_mask & bit) == 0 {
                    for r in 0..MAX_ROWS {
                        if hw.cols[c][r] != ref_ts.get(c, r).unwrap() {
                            return Err(format!(
                                "trace silicon mismatch at beat={} col={c} row={r}",
                                beat_num + 1
                            ));
                        }
                    }
                }
            }
            frames.push(snapshot(&hw, &cols_to_record, flags.rows));
        }
    }

    let mut json = String::new();
    json.push_str("{\n");
    json.push_str(&format!("  \"table\": \"{}\",\n", lowered.schema.name));
    json.push_str(&format!("  \"rows\": {},\n", flags.rows));
    json.push_str(&format!("  \"beats\": {},\n", flags.beats));
    json.push_str(&format!("  \"x86_bytes\": {},\n", total_bytes));
    json.push_str(&format!("  \"x86_insns\": {},\n", total_insns));
    json.push_str("  \"columns\": [");
    for (i, (_, name, cty)) in cols_to_record.iter().enumerate() {
        if i > 0 {
            json.push_str(", ");
        }
        json.push_str(&format!("{{\"name\": \"{name}\", \"type\": \"{}\"}}", cty.as_str()));
    }
    json.push_str("],\n  \"frames\": [\n");
    for (fi, frame) in frames.iter().enumerate() {
        if fi > 0 {
            json.push_str(",\n");
        }
        json.push_str("    {");
        for (ci, (_, name, cty)) in cols_to_record.iter().enumerate() {
            if ci > 0 {
                json.push_str(", ");
            }
            json.push_str(&format!("\"{name}\": ["));
            for (ri, &raw) in frame[ci].iter().enumerate() {
                if ri > 0 {
                    json.push_str(", ");
                }
                match cty {
                    crate::ast::ColType::Q16 => {
                        json.push_str(&format!("{:.6}", (raw as i64) as f64 / 65536.0));
                    }
                    crate::ast::ColType::I64 => json.push_str(&format!("{}", raw as i64)),
                    crate::ast::ColType::U64 => json.push_str(&format!("{raw}")),
                }
            }
            json.push(']');
        }
        json.push('}');
    }
    json.push_str("\n  ]\n}\n");

    if let Some(out) = &flags.out_path {
        fs::write(out, &json).map_err(|e| format!("failed to write `{out}`: {e}"))?;
        println!(
            "Wrote verified x86-64 silicon trace ({} rows, {} beats, {}B/{} insns) to `{out}`",
            flags.rows, flags.beats, total_bytes, total_insns
        );
    } else {
        print!("{json}");
    }
    Ok(())
}

/// Glass-Floor 4-Layer Inspector: shows Surface Code/AST -> Math/Verified Block IR ->
/// Verified x86-64 Machine Bytes -> Live Silicon Column State in one unified view.
pub fn cmd_glass(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("glass", args)?;
    let (src, ast, lowered) = load_and_lower(&flags)?;
    let selected_beat = if lowered.beats.is_empty() {
        if let Some(ref bname) = flags.beat {
            return Err(format!(
                "--beat `{bname}` requested, but `{}` declares no beats",
                flags.path
            ));
        }
        None
    } else {
        Some(select_beat(&lowered, &flags)?)
    };

    println!("========================================================================");
    println!("  CREATEOS GLASS-FLOOR INSPECTOR — `{}`", flags.path);
    println!("========================================================================");

    println!("
[LAYER 1 / 4] Surface Block Language Source");
    println!("------------------------------------------------------------------------");
    for (ln, line) in src.lines().enumerate() {
        println!("  {:>3} | {line}", ln + 1);
    }

    println!("
[LAYER 2 / 4] Math / Verified Block IR & Permission Proof");
    println!("------------------------------------------------------------------------");
    print_permission_card(&lowered);
    let steps_to_show: Vec<&crate::lower::LoweredBlock> = match selected_beat {
        Some((bt_idx, _)) => lowered.steps_for_beat(bt_idx).iter().collect(),
        None => lowered.blocks.iter().collect(),
    };

    for lb in &steps_to_show {
        let ir = &lb.ir;
        let intervals = compute_live_intervals(ir);
        println!(
            "
  step `{}`: nodes={}/{} reads={} -> write={} cap={:#04x}",
            lb.name,
            ir.node_count(),
            lb.budget,
            format_col_mask(&lowered.schema, ir.read_mask()),
            format_col_mask(&lowered.schema, 1u8 << ir.write_col()),
            ir.cap_mask(),
        );
        for i in 0..ir.node_count() {
            if let Some(n) = ir.node_at(i) {
                let (def, last_use) = intervals[i];
                println!("    %{i:02} = {:<24} live=[{def}, {last_use}]", fmt_node(n));
            }
        }
    }

    println!("
[LAYER 3 / 4] Verified x86-64 Machine Code (Validator-Proved Bytes)");
    println!("------------------------------------------------------------------------");
    if lowered.beats.is_empty() {
        for lb in &lowered.blocks {
            let (_ir, eb) = if flags.enable_opt {
                optimize_block_x86(&lb.ir)
            } else {
                (lb.ir, emit_block_x86(&lb.ir))
            };
            println!(
                "  [{}] {}B, {} insns, digest={:#018x}",
                lb.name,
                eb.len(),
                eb.insn_count(),
                eb.digest()
            );
            println!("    bytes: {}", format_hex(eb.as_bytes()));
        }
    } else {
        let (_, bt) = selected_beat.expect("beat selected when non-empty");
        let compiled = compile_beat(&lowered, bt, flags.enable_opt, flags.enable_fuse)?;
        for (si, st) in compiled.iter().enumerate() {
            println!(
                "  step {si} [{}] fused={} -> {}B, {} insns, digest={:#018x}",
                st.label,
                st.was_fused,
                st.emitted.len(),
                st.emitted.insn_count(),
                st.emitted.digest()
            );
            println!("    bytes: {}", format_hex(st.emitted.as_bytes()));
        }
    }

    println!("
[LAYER 4 / 4] Live x86-64 Silicon Execution & Memory Columns");
    println!("------------------------------------------------------------------------");
    let _ = ast;
    cmd_run(args)?;
    Ok(())
}
