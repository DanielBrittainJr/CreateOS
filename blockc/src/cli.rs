//! Phase 1 Block Language v0 CLI subcommands:
//!   `blockc check <file.block> [--strict-ports] [--strict-pre] [--dedup-reads]`
//!   `blockc dump <file.block> [--dedup-reads]`
//!   `blockc compile <file.block> [--no-opt] [--no-fuse] [--dedup-reads]`
//!   `blockc run <file.block> [--rows N] [--beats B] [--seed S] [--no-opt] [--no-fuse] [--dedup-reads]`

use std::fs;

use block_emit::emit_block_x86;
use block_ir::{interp_block, optimize_block, MAX_COLS, MAX_ROWS};

use crate::lower::{
    compile_beat, compute_live_intervals, format_col_mask, lower_program, print_permission_card,
    LowerOptions, LoweredProgram,
};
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
    seed: u64,
}

fn parse_cli_flags(sub: &str, args: &[String]) -> Result<CliFlags, String> {
    let mut path: Option<String> = None;
    let mut strict_ports = false;
    let mut strict_pre = false;
    let mut dedup_reads = false;
    let mut enable_opt = true;
    let mut enable_fuse = true;
    let mut rows = 8usize;
    let mut beats = 1usize;
    let mut seed = 0x1234_5678_9ABC_DEF0u64;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--strict-ports" => strict_ports = true,
            "--strict-pre" => strict_pre = true,
            "--dedup-reads" => dedup_reads = true,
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
                let s = args.get(i).ok_or("--beats requires an integer >= 1")?;
                beats = s.parse::<usize>().map_err(|_| format!("invalid --beats `{s}`"))?;
                if beats == 0 {
                    return Err("--beats must be >= 1".into());
                }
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
        seed,
    })
}

fn load_and_lower(flags: &CliFlags) -> Result<(String, crate::ast::ProgramAst, LoweredProgram), String> {
    let src = fs::read_to_string(&flags.path)
        .map_err(|e| format!("failed to read `{}`: {e}", flags.path))?;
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
            let ir = if flags.enable_opt {
                optimize_block(&lb.ir)
            } else {
                lb.ir
            };
            let eb = emit_block_x86(&ir);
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

pub fn cmd_run(args: &[String]) -> Result<(), String> {
    let flags = parse_cli_flags("run", args)?;
    let (_, _, lowered) = load_and_lower(&flags)?;
    print_permission_card(&lowered);

    let mut hw = GuardedTable::new_seeded(flags.seed);
    let mut ref_ts = hw.to_verified_table(flags.rows);

    if lowered.beats.is_empty() {
        let mut execs = Vec::new();
        for lb in &lowered.blocks {
            let ir = if flags.enable_opt {
                optimize_block(&lb.ir)
            } else {
                lb.ir
            };
            let eb = emit_block_x86(&ir);
            execs.push((ir, ExecBlock::from_emitted(&eb)?));
        }
        for _ in 0..flags.beats {
            for (ir, ex) in &execs {
                let _ = interp_block(ir, &mut ref_ts);
                ex.call(&mut hw.cols, flags.rows);
                hw.check_guards()?;
            }
        }
        // Verify bit-for-bit match against verified interpreter on all columns
        for c in 0..MAX_COLS {
            for r in 0..MAX_ROWS {
                if hw.cols[c][r] != ref_ts.get(c, r).unwrap() {
                    return Err(format!("silicon mismatch at col={c} row={r}"));
                }
            }
        }
    } else {
        let bt = &lowered.beats[0];
        let raw_steps: Vec<_> = bt.step_block_indices.iter().map(|&i| lowered.blocks[i].ir).collect();
        let compiled = compile_beat(&lowered, bt, flags.enable_opt, flags.enable_fuse)?;
        let mut execs = Vec::new();
        for st in &compiled {
            execs.push(ExecBlock::from_emitted(&st.emitted)?);
        }

        for _ in 0..flags.beats {
            for ir in &raw_steps {
                let _ = interp_block(ir, &mut ref_ts);
            }
            for ex in &execs {
                ex.call(&mut hw.cols, flags.rows);
                hw.check_guards()?;
            }
        }

        // Verify bit-for-bit observational equivalence on all observable columns
        let obs = bt.exported_mask | bt.effective_pre_mask;
        for c in 0..MAX_COLS {
            let is_obs = obs == 0 || ((obs >> (c as u8)) & 1) != 0;
            if is_obs {
                for r in 0..MAX_ROWS {
                    let got = hw.cols[c][r];
                    let exp = ref_ts.get(c, r).unwrap();
                    if got != exp {
                        return Err(format!(
                            "beat `{}` observable mismatch at col={c} row={r}: hw={got:#018x} ref={exp:#018x}",
                            bt.name
                        ));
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
        if let Some(name) = &lowered.schema.col_names[c] {
            let tag = if ((lowered.schema.exported_mask >> (c as u8)) & 1) != 0 {
                " [export]"
            } else {
                ""
            };
            let vals: Vec<String> = (0..show_rows)
                .map(|r| format!("{:#018x}", hw.cols[c][r]))
                .collect();
            println!("  col{c} ({name}{tag}): [{}]", vals.join(", "));
        }
    }
    Ok(())
}
