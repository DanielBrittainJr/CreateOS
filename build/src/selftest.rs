//! CreateOS v2 — Self-Test, N vs 10N Scaling Count Gate & Planted-Fault Controls.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::Receiver;
use std::sync::Arc;
use std::time::Duration;

use cost_gate::{verdict, OVER, UNKNOWN, WITHIN};
use ecs_graph::{decide_one, should_propagate, EcsGraph, GraphErr, JobDecision};
use release_gate::{can_publish, Gate};
use release_gate_v2::DualReleaseGate;

use crate::floors::{floor, validate_table};
use crate::gates::{
    audit_efi_disasm, audit_efi_disasm_str, audit_efi_secret_hygiene_str,
    inspect_callgraph_stack_str, inspect_efi_callgraph_stack, inspect_efi_stack,
    scan_gate8_totality_str, scan_trust_str, verify_micro_asmrefine_str,
};
use crate::json_lock::ToolLock;
use crate::runner::{
    commit_cache_atomic, compile_rustc_with_depfile, compute_recipe_key, is_genuine_smt_rejection,
    is_genuine_smt_rejection_for, prove_verus_crate_ex,
    run_command_with_timeout, try_restore_cache_ex, VerusRunResult,
};
use crate::sha256::{digest_to_key, sha256_bytes, to_hex};
use crate::{ISA_V3_DEPS, OPS_V3_DEPS, CTRL_V3_DEPS, SEM_V3_DEPS, VALIDATOR_V2_DEPS, ISA_V2_DEPS, OPS_V2_DEPS, enforce_cost, run_parallel_batch, Base12Snapshot, ProofSnapshot, GEOM_V2_DEPS, CACHE_V2_DEPS, PUB_V2_DEPS, SYS_V2_DEPS, SYS_THM_V2_DEPS, SESSION_V2_DEPS, RW2_DEPS, SYS_V1_DEPS};

// Reuse the oracle's chunk reader. Only parse literal u8 fixtures from
// the kernel, so the witness never executes kernel source as host Rust.
fn validator_cases(root: &Path) -> Result<String, String> {
    let mut src = include_str!("validator_cases.rs").to_owned();
    src.push_str("\nmod reference {\n");
    src.push_str(include_str!("typed_reference.rs"));
    src.push_str("\n}\n");
    src.push_str(include_str!("typed_cases.rs"));
    src.push_str(include_str!("control_cases.rs"));
    src.push_str(include_str!("control_check.rs"));
    src.push_str("\nconst RESIDENT:&[&[&[u8]]]=&[\n");
    for group in crate::qmp_oracle::typed_images()? {
        src.push_str("&[\n");
        for code in group {src.push_str(&format!("&{code:?},\n"));}
        src.push_str("],\n");
    }
    src.push_str("];\n");
    let wide = crate::qmp_oracle::WIDE_CODE;
    src.push_str(&format!("\nconst WIDE: [u8; {}] = {wide:?};\n", wide.len()));
    src.push_str("const LEGACY: &[(&str,&[u8])] = &[\n");
    for (table,count) in [("SOURCE",1),("ORBIT",3),("OPT",2),("CREATE_ENGINE",6),
                          ("FASTCUT",6),("HOSTILE",2)] {
        for (i, bytes) in crate::qmp_oracle::expected_cache(table,count)?.iter().enumerate() {
            src.push_str(&format!("(\"{table}[{i}]\", &{bytes:?}),\n"));
        }
    }
    for (module, probes) in [
        ("beat_v1", &["WRITE_RO","WRITE_CTX"][..]),
        ("beat_v1l", &["WRITE_RO","WRITE_CTX","GUARD_R","GUARD_W","UD2","WRITE_REGS",
                      "READ_REGS","FUEL","OVERSIZE","SHORTEN","READ_FIVE"][..]),
    ] {
        let file = fs::read_to_string(root.join(format!("kernel/core/src/{module}.rs")))
            .map_err(|e| e.to_string())?;
        for &name in probes {
            let (_, def) = file.split_once(&format!(" {name}: ")).ok_or("missing M42 probe")?;
            let (_, init) = def.split_once(" = ").ok_or("missing M42 initializer")?;
            let (bytes,_) = init.trim_start_matches('&').strip_prefix('[')
                .and_then(|s| s.split_once("];")).ok_or("invalid M42 initializer")?;
            let values = bytes.lines().map(|l| l.split("//").next().unwrap_or("")).collect::<String>();
            let b = values.split(',').map(str::trim).filter(|v| !v.is_empty()).map(|v| {
                if let Some(hex) = v.strip_prefix("0x") { u8::from_str_radix(hex,16) } else { v.parse() }
            }).collect::<Result<Vec<u8>,_>>().map_err(|e| e.to_string())?;
            src.push_str(&format!("(\"{module}.{name}\", &{b:?}),\n"));
        }
    }
    src.push_str("];\n");
    Ok(src)
}

pub struct SnapshotReceivers {
    pub base12: Receiver<Arc<Base12Snapshot>>,
    pub wave3: Receiver<Arc<ProofSnapshot>>,
    pub witness: Receiver<Arc<ProofSnapshot>>,
}

static SELFTEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn unique_patch(src: &str, needle: &str, replacement: &str) -> Result<String, String> {
    let count = src.matches(needle).count();
    if count != 1 || needle == replacement {
        return Err(format!(
            "Gate 2b needs one changing anchor, got {count} for {needle:?}"
        ));
    }
    Ok(src.replace(needle, replacement))
}

// The diagnostic must point inside the named function. Neither the crate
// name nor the generated file name counts as evidence of a proof failure.
fn function_range(src: &str, name: &str) -> Result<std::ops::Range<usize>, String> {
    let key = format!("fn {name}(");
    if src.matches(&key).count() != 1 {
        return Err(format!("ambiguous function {name}"));
    }
    let start = src.find(&key).ok_or("missing function")?;
    let indent = src[..start]
        .rsplit('\n')
        .next()
        .unwrap_or("")
        .chars()
        .take_while(|c| c.is_whitespace())
        .count();
    let close = format!("\n{}}}", " ".repeat(indent));
    let end = src[start..]
        .find(&close)
        .ok_or_else(|| format!("missing end for {name}"))?;
    Ok(start..start + end + close.len())
}

fn diagnostic_in(log: &str, src: &str, target: &str, subject: &str) -> Result<bool, String> {
    let range = function_range(src, target)?;
    let line = |offset| 1 + src[..offset].bytes().filter(|&b| b == b'\n').count();
    let (lo, hi) = (line(range.start), line(range.end));
    Ok(log.lines().any(|l| {
        let l = l.trim_start();
        let Some(location) = l.strip_prefix("-->").or_else(|| l.strip_prefix(":::")) else {
            return false;
        };
        let Some((path, pos)) = location.trim_start().rsplit_once(".rs:") else {
            return false;
        };
        // Match the complete basename, including on Windows drive paths.
        path.rsplit(['/', '\\']).next() == subject.strip_suffix(".rs")
            && pos.split(':').next().and_then(|x| x.parse::<usize>().ok())
                .is_some_and(|n| lo <= n && n <= hi)
    }))
}

type Patch = (&'static str, &'static str, &'static str);
struct Canary {
    name: &'static str,
    krate: &'static str,
    deps: &'static [&'static str],
    scope: Option<&'static str>,
    target: &'static str,
    diagnostic: &'static str,
    auxiliary: usize,
    edits: &'static [Patch],
}

const CANARIES: [Canary; 136] = [
    Canary {
        name: "M1",
        krate: "block_emit_v1",
        deps: &["block_ir_v1", "sha256", "validator"],
        scope: Some("refine_q16"),
        target: "lemma_step_q16_part1",
        diagnostic: "precondition not satisfied",
        auxiliary: 1,
        edits: &[
            ("spec_q16_part1", "0xE9u8, 32u8", "0xF9u8, 32u8"),
            ("emit_q16_part1", "0xE9u8, 32u8", "0xF9u8, 32u8"),
            ("lemma_step_q16_part1", "0xE9u8, 32u8];", "0xF9u8, 32u8];"),
            (
                "lemma_step_q16_part1",
                "0xE9u8, 32u8, v_shl",
                "0xF9u8, 32u8, v_shl",
            ),
        ],
    },
    Canary {
        name: "M2",
        krate: "block_emit_v1",
        deps: &["block_ir_v1", "sha256", "validator"],
        scope: Some("refine_q16"),
        target: "lemma_step_q16_part4",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[
            ("spec_q16_part4", "SCRATCH_A1_OFF", "SCRATCH_A0_OFF"),
            ("emit_q16_part4", "SCRATCH_A1_OFF", "SCRATCH_A0_OFF"),
            ("lemma_step_q16_part4", "SCRATCH_A1_OFF", "SCRATCH_A0_OFF"),
            ("lemma_step_q16_part4", "let c10 = a1.", "let c10 = a0."),
            ("lemma_step_q16_part4", "0x8Cu8, 34usize", "0x8Cu8, 33usize"),
            ("lemma_step_q16_part4", "35usize, a1, b0", "35usize, a0, b0"),
        ],
    },
    Canary {
        name: "M3",
        krate: "block_emit_v1",
        deps: &["block_ir_v1", "sha256", "validator"],
        scope: Some("refine_q16"),
        target: "lemma_refine_op_q16_mul_wide",
        diagnostic: "postcondition not satisfied",
        auxiliary: 1,
        edits: &[
            (
                "spec_emit_op",
                "0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF",
                "0x8Bu8, 0x84u8, SCRATCH_RCX_OFF",
            ),
            (
                "emit_op_q16_mul_wide",
                "0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF",
                "0x8Bu8, 0x84u8, SCRATCH_RCX_OFF",
            ),
            (
                "lemma_refine_op_q16_mul_wide",
                "0x8Bu8, 0x8Cu8, SCRATCH_RCX_OFF",
                "0x8Bu8, 0x84u8, SCRATCH_RCX_OFF",
            ),
            (
                "lemma_refine_op_q16_mul_wide",
                "s_loop, 0x8Cu8, 32usize",
                "s_loop, 0x84u8, 32usize",
            ),
        ],
    },
    Canary {
        name: "M4",
        krate: "block_rewrite_v1",
        deps: &["block_ir_v1"],
        scope: None,
        target: "check_rewrite_v1",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[(
            "check_rewrite_v1",
            "if let Err(e)=check_columns(&a,&b,c.obs_mask) {return Err(e);}",
            "",
        )],
    },
    Canary {
        name: "M7",
        krate: "block_q16_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "lemma_q16_mul_pow2_sar",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("lemma_q16_mul_pow2_sar", "(16 - s) as i64", "(15 - s) as i64")],
    },
    Canary {
        name: "M8",
        krate: "block_q16_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "lemma_q16_narrow_product_fits",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("lemma_q16_narrow_product_fits", "3_037_000_499", "3_037_000_500")],
    },
    Canary {
        name: "M5",
        krate: "system_isolation_v1",
        deps: SYS_V1_DEPS,
        scope: Some("f2"),
        target: "theorem_f2_payload_equal",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("theorem_f2_payload_equal", "spec_obs_covers_declared(c, b, ncols),", "true,")],
    },
    Canary {
        name: "M6",
        krate: "system_isolation_v1",
        deps: SYS_V1_DEPS,
        scope: Some("f1"),
        target: "commit_attempt_v1",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("commit_attempt_v1", "_ => (false, true, [[0i64; 8]; 8], 0usize, 0usize, 0i64)",
            "_ => (false, false, [[0i64; 8]; 8], cap.desc().expected_nrows, cap.desc().grant.declared_out_count, 0i64)")],
    },
    Canary {
        name: "M9",
        krate: "block_rewrite_v2",
        deps: RW2_DEPS,
        scope: None,
        target: "check_rewrite_v2",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("check_rewrite_v2", "if let Err(e)=check_columns(&a,&b,m.obs_mask) {return Err(e);}", "")],
    },
    Canary {
        name: "M10",
        krate: "block_rewrite_v2",
        deps: RW2_DEPS,
        scope: None,
        target: "intern_sar",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("intern_sar", "16 - s", "15 - s")],
    },
    Canary {
        name: "M11",
        krate: "system_isolation_v1",
        deps: SYS_V1_DEPS,
        scope: Some("f1e_witness"),
        target: "lemma_f1e_multi_chunk_non_vacuous",
        diagnostic: "assertion failed",
        auxiliary: 0,
        // Restore the old final-halt-only premise, admitting a skipped first chunk.
        edits: &[("spec_f1e_exit", " && spec_prefixes_halted(chunks, b.regions@, x0, steps)", "")],
    },
    Canary {
        name: "M12",
        krate: "beat_pub_v2",
        deps: PUB_V2_DEPS,
        scope: None,
        target: "begin_attempt_v2",
        diagnostic: "postcondition not satisfied",
        auxiliary: 2,
        edits: &[("begin_attempt_v2", "if self.owner[m] != 0 { return Err(PubErrV2::BlockBusy); }",
            "if self.owner[m] != 0 { return Ok(AttemptCapV2 { auth_gen: b.auth_gen, pub_id: b.pub_id, attempt_id: b.attempt_id + 1, geom: h, desc: d, phase: AttemptPhaseV2::Pending }); }")],
    },
    Canary {
        name: "M13",
        krate: "beat_pub_v2_geom",
        deps: GEOM_V2_DEPS,
        scope: None,
        target: "validate_grant_v2",
        diagnostic: "postcondition not satisfied",
        auxiliary: 1,
        edits: &[("validate_grant_v2", "if !ranges_disjoint(g) { return Err(PubErrV2::PageOverlap); }",
            "if !ranges_disjoint(g) { return Ok(()); }")],
    },
    Canary {
        name: "M14",
        krate: "beat_pub_v2_geom",
        deps: GEOM_V2_DEPS,
        scope: None,
        target: "validate_grant_v2",
        diagnostic: "postcondition not satisfied",
        auxiliary: 1,
        edits: &[("validate_grant_v2", "if rg.page_count != pages { return Err(PubErrV2::LenMismatch); }",
            "if rg.page_count != pages { return Ok(()); }")],
    },
    Canary {
        name: "M15",
        krate: "v1l_cache_audit_v2",
        deps: CACHE_V2_DEPS,
        scope: Some("grant"),
        target: "lemma_grant_v2_ft_rights",
        diagnostic: "postcondition not satisfied",
        auxiliary: 1,
        edits: &[("spec_grant_v2_ft", "FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask }", "FrameType::Column { owner: dom, readers_mask }")],
    },
    Canary {
        name: "M16",
        krate: "system_isolation_v2",
        deps: SYS_V2_DEPS,
        scope: Some("f2_witness"),
        target: "lemma_f2_v1l_non_vacuous",
        diagnostic: "postcondition not satisfied",
        auxiliary: 1,
        edits: &[("lemma_f2_v1l_non_vacuous", "&& d.0[0][0] == 2", "&& d.0[0][0] == 3")],
    },
    Canary {
        name: "M17",
        krate: "beat_pub_v2",
        deps: PUB_V2_DEPS,
        scope: None,
        target: "published_range",
        diagnostic: "assertion failed",
        auxiliary: 1,
        edits: &[("published_range", "&& n <= s.lens[k] as usize",
            "&& (s.lens[k] == 0 || n <= s.lens[k] as usize)")],
    },
    Canary {
        name: "M18",
        krate: "beat_pub_v2",
        deps: PUB_V2_DEPS,
        scope: None,
        target: "check_out_lens",
        diagnostic: "postcondition not satisfied",
        auxiliary: 1,
        edits: &[("check_out_lens", "if r.out_lens[j] > g.region_lens[region] as usize { return false; }",
            "if r.out_lens[j] > g.region_lens[region] as usize { return true; }")],
    },
    Canary {
        name: "M20",
        krate: "block_ir_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "combine_value",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("combine_value", "    eval_red(op,old_value,v)", "    v")],
    },
    Canary {
        name: "M21",
        krate: "block_ir_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "scatter_value",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("scatter_value", "else { red_identity(op) }", "else if matches!(op,RedOp::MinS) { 0i64 } else { red_identity(op) }")],
    },
    Canary {
        name: "M22",
        krate: "block_ir_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "may_append",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("may_append", "flag != 0 && out_n < cap\n}", "flag != 0\n}")],
    },
    Canary {
        name: "M25",
        krate: "block_ir_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "prior",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("prior", "if valid { previous } else { -1i64 }\n}", "if valid { previous } else { 0i64 }\n}")],
    },
    Canary {
        name: "M26",
        krate: "block_ir_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "scan_word",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("scan_word", "else { red_identity(op) }", "else { 0i64 }")],
    },
    Canary {
        name: "M32",
        krate: "block_ir_v2",
        deps: &["block_ir_v1"],
        scope: None,
        target: "fill_fetch_tail",
        diagnostic: "assertion failed",
        auxiliary: 1,
        edits: &[("fill_fetch_tail", "while j < p.len", "while j < p.len && false")],
    },
    Canary {
        name: "M19",
        krate: "block_emit_v2_ops",
        deps: OPS_V2_DEPS,
        scope: None,
        target: "mask_condition",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("mask_condition", "let op=SetB;", "let op=SetL;")],
    },
    Canary {
        name: "M27",
        krate: "block_emit_v2_ops",
        deps: OPS_V2_DEPS,
        scope: None,
        target: "compact_body",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[
            ("compact_body", "Short(Eq,p+8)", "Imm(Cmp,A,0)"),
            ("compact_body", "Short(AboveEq,p+8)", "Imm(Cmp,D,0)"),
        ],
    },
    Canary {
        name: "M29",
        krate: "block_emit_v2_ops",
        deps: OPS_V2_DEPS,
        scope: None,
        target: "clamp_code",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("clamp_code", "Cmov(true,to,D),Stack", "Rr(Mov,to,to),Stack")],
    },
    Canary {
        name: "M28",
        krate: "beat_pub_v2",
        deps: PUB_V2_DEPS,
        scope: None,
        target: "make_view",
        diagnostic: "assertion failed",
        auxiliary: 1,
        edits: &[("make_view", "s.lens[i] = r.out_lens[i] as u32;",
            "s.lens[i] = g.region_lens[region_of(r.desc.rw_mask,i)] as u32;")],
    },
    Canary {
        name: "N2",
        krate: "beat_pub_v2",
        deps: PUB_V2_DEPS,
        scope: None,
        target: "abort_attempt",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("abort_attempt", "!matches!(cap.phase, AttemptPhaseV2::Pending) || ", "")],
    },
    Canary {
        name: "M41",
        krate: "validator_v2",
        deps: VALIDATOR_V2_DEPS,
        scope: None,
        target: "decode_ext_v2",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("decode_ext_v2", "x < 0xc0 && ", "")],
    },
    Canary {
        name: "M42",
        krate: "validator_v2",
        deps: VALIDATOR_V2_DEPS,
        scope: None,
        target: "validate_block_v2",
        diagnostic: "assertion failed",
        auxiliary: 0,
        edits: &[("validate_block_v2", "Ok(r) => Ok(r),", "Ok(r) => Ok(BlockReport { insn_count: 1, ..r }),")],
    },
    Canary {
        name: "M30a",
        krate: "v1l_cache_audit_v2",
        deps: CACHE_V2_DEPS,
        scope: Some("resident"),
        target: "can_begin_load",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("can_begin_load", "!linked && mapped.is_none()\n}", "mapped.is_none()\n}")],
    },
    Canary {
        name: "M30b",
        krate: "v1l_cache_audit_v2",
        deps: CACHE_V2_DEPS,
        scope: Some("resident"),
        target: "accept_seal",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("accept_seal", "&& r.sha256.eq_digest(&s.active_sha256())", "")],
    },
    Canary {
        name: "M30c",
        krate: "v1l_cache_audit_v2",
        deps: CACHE_V2_DEPS,
        scope: Some("resident"),
        target: "can_map_chunk",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("can_map_chunk", "matches!(slot, Slot::Sealed { .. })", "!matches!(slot, Slot::Loading)")],
    },
    Canary {
        name: "M31a",
        krate: "v1l_cache_audit_v2",
        deps: CACHE_V2_DEPS,
        scope: Some("v1l_audit"),
        target: "audit_pte_ft",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("audit_pte_ft", "allowed_rights(view, ft)", "allowed_rights(view, FrameType::Unused)")],
    },
    Canary {
        name: "M31b",
        krate: "v1l_cache_audit_v2",
        deps: CACHE_V2_DEPS,
        scope: Some("v1l_audit"),
        target: "audit_pte_ft",
        diagnostic: "postcondition not satisfied",
        auxiliary: 0,
        edits: &[("audit_pte_ft", "pte == expected", "(pte & !cap_pt::PTE_XD) == (expected & !cap_pt::PTE_XD)")],
    },
    Canary {
        name: "M53a",
        krate: "huge_pool",
        deps: &[],
        scope: None,
        target: "begin_reclaim",
        diagnostic: "precondition not satisfied",
        auxiliary: 0,
        edits: &[("begin_reclaim", "if pins != 0 { return false; }", "")],
    },
    Canary {
        name: "M53b",
        krate: "huge_pool",
        deps: &[],
        scope: None,
        target: "begin_reclaim",
        diagnostic: "precondition not satisfied",
        auxiliary: 0,
        edits: &[("begin_reclaim", "let next = Scrubbing { done_4k: 0 };", "let next = Free;")],
    },
    Canary {
        name: "M54a",
        krate: "huge_pool",
        deps: &[],
        scope: None,
        target: "publish_builtin",
        diagnostic: "precondition not satisfied",
        auxiliary: 0,
        edits: &[("publish_builtin", "_ => return false,", "DmaGranted { .. } => 4096, _ => return false,")],
    },
    Canary {
        name: "M54b",
        krate: "huge_pool",
        deps: &[],
        scope: None,
        target: "register",
        diagnostic: "value may fail to meet its declared type invariant after assignment",
        auxiliary: 1,
        edits: &[("register", "if !self.excl.allows(base, HUGE_PAGE_BYTES) { return false; }", "")],
    },
    Canary {
        name: "M55a", krate: "nvme_ro", deps: &["huge_pool"], scope: None,
        target: "build_read_cmd", diagnostic: "constructed value may fail to meet its declared type invariant", auxiliary: 2,
        edits: &[("build_read_cmd", "header(cid,0x02)", "header(cid,0x01)")],
    },
    Canary {
        name: "M55b", krate: "nvme_ro", deps: &["huge_pool"], scope: None,
        target: "admin_fields", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("admin_fields", "(opc == 6 &&", "((opc == 6 || opc == 0x80) &&")],
    },
    Canary {
        name: "M56a", krate: "nvme_ro", deps: &["huge_pool"], scope: None,
        target: "build_read_cmd", diagnostic: "possible arithmetic underflow/overflow", auxiliary: 2,
        edits: &[("build_read_cmd", "if num_blocks == 0 { return None; }", "")],
    },
    Canary {
        name: "M56b", krate: "nvme_ro", deps: &["huge_pool"], scope: None,
        target: "check_prps", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("check_prps", "if p+8192 > dma.base+dma.len { return false; }", "")],
    },
    Canary {
        name: "M57", krate: "vtd_nvme", deps: &["vtd","huge_pool"], scope: None,
        target: "lemma_slpt_index_bijection", diagnostic: "assertion failed", auxiliary: 2,
        edits: &[("spec_slpt_pa_4k", "(l1 << 12u64) | off", "(l1 << 12u64) & off")],
    },
    Canary {
        name: "M58a", krate: "vtd_nvme", deps: &["vtd","huge_pool"], scope: None,
        target: "encode_nvme_context_entry", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("encode_nvme_context_entry", "=> Some((lo,hi))", "=> Some((lo | 8u64,hi))")],
    },
    Canary {
        name: "M58b", krate: "vtd_nvme", deps: &["vtd","huge_pool"], scope: None,
        target: "encode_slpt_leaf_4k_ro", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("encode_slpt_leaf_4k_ro", "let word = pa | 1u64;", "let word = pa | 3u64;")],
    },
    Canary {
        name: "M58c", krate: "vtd_nvme", deps: &["vtd","huge_pool"], scope: None,
        target: "encode_slpt_link_rw", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("encode_slpt_link_rw", "let word = pa | 3u64;", "let word = pa | 1u64;")],
    },
    Canary {
        name: "M59a", krate: "sha256_stream", deps: &["sha256"], scope: None,
        target: "absorb", diagnostic: "assertion failed", auxiliary: 0,
        edits: &[("absorb", "buf[pos] = byte;", "buf[pos] = if pos==63 { byte ^ 1u8 } else { byte };")],
    },
    Canary {
        name: "M59b", krate: "sha256_stream", deps: &["sha256"], scope: None,
        target: "padding_byte", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("padding_byte", "let bits = (len as u64)*8;", "let bits = (len as u64)*7;")],
    },
    Canary {
        name: "M60a", krate: "airlock_pack", deps: &["sha256","sha256_stream","huge_pool"], scope: None,
        target: "finish_and_publish", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("finish_and_publish", "digest.eq_digest(&self.expected.sha256)", "true")],
    },
    Canary {
        name: "M60b", krate: "airlock_pack", deps: &["sha256","sha256_stream","huge_pool"], scope: None,
        target: "validate_tile_entry", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("validate_tile_entry", "prev_end <= tile.byte_offset", "true")],
    },
    // S13 prefix keeps the pre-existing N2 plant distinct.
    Canary {
        name: "S13-N1", krate: "kbd_ps2", deps: &[], scope: None,
        target: "feed_byte", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("feed_byte", " || status & 0x20 != 0", "")],
    },
    Canary {
        name: "S13-N2", krate: "kbd_ps2", deps: &[], scope: None,
        target: "feed_byte", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("feed_byte", "self.phase = 0; // consume even malformed E0", "self.phase = if ext { 1 } else { 0 };")],
    },
    Canary {
        name: "S13-N3", krate: "kbd_ps2", deps: &[], scope: None,
        target: "feed_byte", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("feed_byte", "if m & 12 != 0 && m & 48 != 0 && ((!ext && data == 0x58) || (ext && data == DELETE)) {", "if data == 0x01 || (m & 12 != 0 && m & 48 != 0 && ((!ext && data == 0x58) || (ext && data == DELETE))) {")],
    },
    Canary {
        name: "S13-N4", krate: "kbd_ps2", deps: &[], scope: None,
        target: "push", diagnostic: "value may fail to meet its declared type invariant after assignment", auxiliary: 0,
        edits: &[("push", "if self.len == CAP {", "if false {")],
    },
    Canary {
        name: "S13-N5", krate: "kbd_ps2", deps: &[], scope: None,
        target: "init_step", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("init_step", "if deadline_hit || self.spins >= MAX_IBF_SPINS", "if self.spins >= MAX_IBF_SPINS { return IoCmd::Wait; }\n                if deadline_hit || self.spins >= MAX_IBF_SPINS")],
    },
    Canary {
        name: "S13-N6", krate: "kbd_ps2", deps: &[], scope: None,
        target: "init_step", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("init_step", "IoCmd::WriteCmd(0xa7)", "IoCmd::WriteCmd(0xad)")],
    },
    Canary {
        name: "S13-N6b", krate: "kbd_ps2", deps: &[], scope: None,
        target: "init_step", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("init_step", "else if data == orig {", "else if true {")],
    },
    Canary {
        name: "S13-N6c", krate: "kbd_ps2", deps: &[], scope: None,
        target: "init_step", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("init_step", "aux_disabled:self.aux_disabled", "aux_disabled:false")],
    },
    Canary {
        name: "S13-N7", krate: "term_fb", deps: &["term_grid", "term_dirty"], scope: None,
        target: "plan_row", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("plan_row", "if resized || prev != p {", "if resized {")],
    },
    Canary {
        name: "S13-N8", krate: "term_fb", deps: &["term_grid", "term_dirty"], scope: None,
        target: "plan_row", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("plan_row", "if resized || prev != p {", "if true {")],
    },
    Canary {
        name: "S13-N9", krate: "term_fb", deps: &["term_grid", "term_dirty"], scope: None,
        target: "pixel_offset", diagnostic: "precondition not satisfied", auxiliary: 0,
        edits: &[("pixel_offset", " || gx >= self.cw", "")],
    },
    Canary {
        name: "S13-N10", krate: "term_fb", deps: &["term_grid", "term_dirty"], scope: None,
        target: "pixel_offset", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("pixel_offset", "self.y_off + r as u32*self.ch + gy", "r as u32*self.ch + gy")],
    },
    Canary {
        name: "S14-N1", krate: "block_emit_v3_ctrl", deps: CTRL_V3_DEPS, scope: None,
        target: "append_into", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("append_into", "!block_ir_v3::statement_wf(l,s)", "false")],
    },
    Canary {
        name: "S14-N2", krate: "block_emit_v3_isa", deps: ISA_V3_DEPS, scope: None,
        target: "assemble_into", diagnostic: "invariant not satisfied", auxiliary: 2,
        edits: &[("assemble_into", "matches!(i,MachInst::Ud2)!=(k==m-1)", "false")],
    },
    Canary {
        name: "S14-N3", krate: "block_emit_v3_sem", deps: SEM_V3_DEPS, scope: None,
        target: "pack_chunk_into", diagnostic: "invariant not satisfied", auxiliary: 1,
        edits: &[("pack_chunk_into", "if !block_emit_v3_ctrl::append_into(b,tmp,l,p[i]) {return None;}",
            "block_emit_v3_ctrl::append_into(b,tmp,l,p[i]);")],
    },
    Canary {
        name: "S14-N4", krate: "block_emit_v3_ctrl", deps: CTRL_V3_DEPS, scope: None,
        target: "append_into", diagnostic: "assertion failed", auxiliary: 0,
        edits: &[("append_into", "Mem(true,A,PAGE,8), ", "")],
    },
    Canary {
        name: "S15-N1", krate: "cfnt_cov", deps: &[], scope: None,
        target: "parse_cov", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("parse_cov", " || b[27] != 0", "")],
    },
    Canary {
        name: "S15-N2", krate: "cfnt_cov", deps: &[], scope: None,
        target: "draw_row_band", diagnostic: "assertion failed", auxiliary: 4,
        edits: &[("draw_row_band", "blit_glyph_unchecked_pre(g_start, cw, ch, payload, &ramps[role], band, band_w, dst_x, dst_y);", "let _ = g_start;")],
    },
    Canary {
        name: "S15-N3", krate: "cfnt_cov", deps: &[], scope: None,
        target: "draw_row_band", diagnostic: "assertion failed", auxiliary: 4,
        edits: &[("draw_row_band", "&ramps[role]", "&ramps[0]")],
    },
    Canary {
        name: "S15-N4", krate: "cfnt_cov", deps: &[], scope: None,
        target: "draw_row_band", diagnostic: "invariant not satisfied", auxiliary: 4,
        edits: &[("draw_row_band", "&& role == 0usize", "")],
    },
    Canary {
        name: "S16-N1", krate: "ui_view_proj", deps: &[], scope: None,
        target: "try_untrusted_request", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("try_untrusted_request", "let cur = self.caps[view_id];", "let cur = self.caps[view_id]; self.caps[view_id] = cur | (req_bits & CAP_ALL_MASK);")],
    },
    Canary {
        name: "S16-N2", krate: "ui_view_proj", deps: &[], scope: None,
        target: "grant_via_trusted_path", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("grant_via_trusted_path", "!self.xray_active || ", "")],
    },
    Canary {
        name: "S16-N3", krate: "ui_view_proj", deps: &[], scope: None,
        target: "build_d2_studio_3d", diagnostic: "assertion failed", auxiliary: 0,
        edits: &[("build_d2_studio_3d", "let b1 = Rect { x: mid_x + 1, y: y0, w: x1 - (mid_x + 1), h: fh };", "let b1 = Rect { x: mid_x - 2, y: y0, w: x1 - (mid_x - 2), h: fh };")],
    },
    Canary {
        name: "S16-N4", krate: "aux_ps2", deps: &[], scope: None,
        target: "feed_byte", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("feed_byte", "|| (status & 0x20) == 0 ", "")],
    },
    Canary {
        name: "S18-N1", krate: "auth_fsm", deps: &[], scope: None,
        target: "try_sas_toggle", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("try_sas_toggle", "if !origin.is_physical() || !is_sas {", "if !is_sas {")],
    },
    Canary {
        name: "S18-N2", krate: "auth_fsm", deps: &[], scope: None,
        target: "finish_auth_verify", diagnostic: "constructed value may fail to meet its declared type invariant", auxiliary: 0,
        edits: &[("finish_auth_verify", "let next_scrub = if next_fails >= MAX_ONLINE_PIN_FAILS { true } else { self.vmk_scrubbed };", "let next_scrub = self.vmk_scrubbed;")],
    },
    Canary {
        name: "S18-N7", krate: "auth_fsm", deps: &[], scope: None,
        target: "finish_auth_verify", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("finish_auth_verify", "if !is_locked || self.failed_attempts >= MAX_ONLINE_PIN_FAILS {", "if !is_locked {")],
    },
    Canary {
        name: "S18-N3", krate: "membrane_cap", deps: &[], scope: None,
        target: "revoke_membrane", diagnostic: "invariant not satisfied", auxiliary: 1,
        edits: &[("revoke_membrane", "dom_active[i] = false;", "let _ = dom_active[i];")],
    },
    Canary {
        name: "S18-N4", krate: "membrane_cap", deps: &[], scope: None,
        target: "open_membrane", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("open_membrane", "if mem_id >= MAX_MEMBRANES || self.saturated || self.hw_barrier_pending || self.mem_active[mem_id] {", "if mem_id >= MAX_MEMBRANES || self.saturated || self.mem_active[mem_id] {")],
    },
    Canary {
        name: "S18-N5", krate: "noninterference_lock", deps: &[], scope: None,
        target: "admit_ring3_rect", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("admit_ring3_rect", "if direct_fullscreen {", "if false && direct_fullscreen {")],
    },
    Canary {
        name: "S18-N6", krate: "shadow_fb", deps: &[], scope: None,
        target: "lock_overwrite_box", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("lock_overwrite_box", "DirtyBox { x0: 0, y0: 0, x1: self.sw, y1: self.sh, frame_seq }", "DirtyBox { x0: 0, y0: 0, x1: self.sw - 1, y1: self.sh, frame_seq }")],
    },
    Canary {
        name: "P1-N1", krate: "nuc_policy_v2", deps: &[], scope: None,
        target: "assemble_barrier_bundle", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("assemble_barrier_bundle", "if vspace.is_valid() && spec_r.is_valid() && disp.is_valid() && dma.is_valid() && hid.is_valid() {", "if vspace.is_valid() && spec_r.is_valid() && disp.is_valid() && dma.is_valid() {")],
    },
    Canary {
        name: "P1-N2", krate: "nuc_cspace_v2", deps: &["nuc_policy_v2"], scope: None,
        target: "check_cap_allowed_by_policy", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("check_cap_allowed_by_policy", "if pol.is_ai_domain(dom) {", "if false && pol.is_ai_domain(dom) {")],
    },
    Canary {
        name: "P1-N3", krate: "nuc_vspace_v2", deps: &["nuc_policy_v2", "nuc_cspace_v2"], scope: None,
        target: "map_from_cap", diagnostic: "value may fail to meet its declared type invariant", auxiliary: 1,
        edits: &[("map_from_cap", "if (req_rights & RIGHT_WRITE) != 0u8 && (req_rights & RIGHT_EXEC) != 0u8 {", "if false && (req_rights & RIGHT_WRITE) != 0u8 && (req_rights & RIGHT_EXEC) != 0u8 {")],
    },
    Canary {
        name: "P1-N4", krate: "nuc_ipc_sched_v2", deps: &["nuc_policy_v2", "nuc_cspace_v2"], scope: None,
        target: "send_ipc", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("send_ipc", "if !pol.can_write(src_p, dst_p) {", "if false && !pol.can_write(src_p, dst_p) {")],
    },
    Canary {
        name: "P1-N5", krate: "nuc_init_v2", deps: &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2"], scope: None,
        target: "theorem_init0_establishes_invariant", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("theorem_init0_establishes_invariant", "use_type_invariant(init);", "let _ = init;")],
    },
    Canary {
        name: "P1-N6", krate: "nuc_syscall_v2", deps: &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2"], scope: None,
        target: "dispatch_syscall", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("dispatch_syscall", "if target_dom != caller && !self.policy.can_control(cp, tp) {", "if false && target_dom != caller && !self.policy.can_control(cp, tp) {")],
    },
    Canary {
        name: "P1-N7", krate: "nuc_if_v2", deps: &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2", "nuc_syscall_v2"], scope: None,
        target: "theorem_single_step_local_respect", diagnostic: "assertion failed", auxiliary: 0,
        edits: &[("theorem_single_step_local_respect", "pol.lemma_policy_axioms();", "let _ = pol;")],
    },
    Canary {
        name: "P2-N1", krate: "aead_chacha20", deps: &[], scope: None,
        target: "next_nonce", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("next_nonce", "self.next_counter = c + 1u64;", "self.next_counter = c;")],
    },
    Canary {
        name: "P2-N2", krate: "argon2id_mem", deps: &[], scope: None,
        target: "block_coords", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("block_coords", "if slab >= slabs_avail {", "if slab > slabs_avail {")],
    },
    Canary {
        name: "P2-N3", krate: "tpm2_aem", deps: &[], scope: None,
        target: "check_nv_monotonic_counter", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("check_nv_monotonic_counter", "    tpm_nv_counter > 0u64 && disk_sb_epoch >= tpm_nv_counter", "    tpm_nv_counter > 0u64")],
    },
    Canary {
        name: "P2-N4", krate: "lba_wall", deps: &[], scope: None,
        target: "check_write_range", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("check_write_range", "if nlb == 0u16 || slba < self.first_lba || slba > self.last_lba {", "if nlb == 0u16 || slba > self.last_lba {")],
    },
    Canary {
        name: "P2-N5", krate: "vtd_nvme_rw", deps: &["vtd", "huge_pool"], scope: None,
        target: "encode_slpt_leaf_2m_ro", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("encode_slpt_leaf_2m_ro", "let word = pa | SLPT_2M_RO_BITS;", "let word = pa | SLPT_2M_WO_BITS;")],
    },
    Canary {
        name: "P2-N6", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "next_cow_plan", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("next_cow_plan", "let target_is_a = !active_is_a;", "let target_is_a = active_is_a;")],
    },
    Canary {
        name: "P3-N1", krate: "prod_display_v2", deps: &["nuc_policy_v2"], scope: None,
        target: "admit_ring3_present", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("admit_ring3_present", "|| rect.y < TRUSTED_BAR_H", "|| false")],
    },
    Canary {
        name: "P3-N2", krate: "prod_display_v2", deps: &["nuc_policy_v2"], scope: None,
        target: "super_l_lock", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("super_l_lock", "session_gen: self.session_gen + 1u64,", "session_gen: self.session_gen,")],
    },
    Canary {
        name: "P4-N1", krate: "boot_parse_v2", deps: &[], scope: None,
        target: "is_valid_tpm2_crb_config", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("is_valid_tpm2_crb_config", "if start_method != TPM2_METHOD_CRB || ctrl_area != TPM2_CRB_CTRL_AREA_STD {", "if ctrl_area != TPM2_CRB_CTRL_AREA_STD {")],
    },
    Canary {
        name: "P4-N2", krate: "boot_parse_v2", deps: &[], scope: None,
        target: "validate_nvme_bar0_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("validate_nvme_bar0_pure", "if !ranges_disjoint(raw_bar, bar_end, ex.pe_start, ex.pe_end) {", "if false {")],
    },
    Canary {
        name: "P5-N1", krate: "pci_seal_v2", deps: &[], scope: None,
        target: "validate_vtd_seal_summary_pure", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("validate_vtd_seal_summary_pure", "|| (!s.is_hypervisor && s.igpu_kernel_slpt_units != 1)", "|| false")],
    },
    Canary {
        name: "P5-N2", krate: "pci_seal_v2", deps: &[], scope: None,
        target: "is_valid_kernel_sro_pte_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("is_valid_kernel_sro_pte_pure", "&& (pte & PTE_RW) == 0", "&& true")],
    },
    Canary {
        name: "P5-N3", krate: "sys_theorem_v2", deps: SYS_THM_V2_DEPS, scope: None,
        target: "verify_workstation_posture_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("verify_workstation_posture_pure", "|| (s.nvme_read_only_mode && s.nvme_writes_issued != 0u64)", "|| false")],
    },
    Canary {
        name: "P6-N1", krate: "hw_seal_v2", deps: &[], scope: None,
        target: "validate_igpu_rmrr_2m_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("validate_igpu_rmrr_2m_pure", "if (rb & PAGE_MASK_2M) != 0u64 || (r_end & PAGE_MASK_2M) != 0u64 {", "if false {")],
    },
    Canary {
        name: "P6-N2", krate: "hw_seal_v2", deps: &[], scope: None,
        target: "compute_nvme_slpt_plan_pure", diagnostic: "postcondition not satisfied", auxiliary: 3,
        edits: &[("compute_nvme_slpt_plan_pure", "if stop_g - start_g > 1u64 {", "if false {")],
    },
    Canary {
        name: "P6-N3", krate: "session_v2", deps: SESSION_V2_DEPS, scope: None,
        target: "on_physical_super_l", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("on_physical_super_l", "if !origin.is_physical() {", "if false {")],
    },
    Canary {
        name: "P11C-N1", krate: "session_v2", deps: SESSION_V2_DEPS, scope: None,
        target: "validate_multipage_ring_transfer", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("validate_multipage_ring_transfer", "src_dom == 3u8 && dst_dom == 5u8", "src_dom == 3u8 && (dst_dom == 5u8 || dst_dom == 6u8)")],
    },
    Canary {
        name: "P12B-N1", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "validate_vault_filename_pure", diagnostic: "invariant not satisfied", auxiliary: 1,
        edits: &[("validate_vault_filename_pure", "|| b == 0x2Du8;", "|| b == 0x2Du8 || b == 0x2Fu8;")],
    },
    Canary {
        name: "P13A-N1", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "compute_dir_slot_lba", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("compute_dir_slot_lba", "if slot == 0u8 { 2u64 } else { 3u64 }", "if slot == 0u8 { 0u64 } else { 3u64 }")],
    },
    Canary {
        name: "P13A-N2", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "encode_vault_nonce_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("encode_vault_nonce_pure", "(counter & 0xFFu64) as u8,", "0u8,")],
    },
    Canary {
        name: "P14A-N1", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "validate_vault_page_header_pure", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("validate_vault_page_header_pure", "got == ver", "true")],
    },
    Canary {
        name: "P14A-N2", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "find_dir_slot_by_name_pure", diagnostic: "invariant not satisfied", auxiliary: 2,
        edits: &[("find_dir_slot_by_name_pure", "dir_page[base] == 1u8 &&", "")],
    },
    Canary {
        name: "P15A-N1", krate: "app_foundation_v1", deps: &[], scope: None,
        target: "mark_ran_clean", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("mark_ran_clean", "self.run_rev = Some(self.content_rev);", "self.saved_rev = Some(self.content_rev); self.run_rev = Some(self.content_rev);")],
    },
    Canary {
        name: "P15A-N2", krate: "app_foundation_v1", deps: &[], scope: None,
        target: "from_origin_size_clipped", diagnostic: "postcondition not satisfied", auxiliary: 2,
        edits: &[("from_origin_size_clipped", "if y < top_y { top_y } else if y > sh { sh } else { y }", "if y > sh { sh } else { y }")],
    },
    Canary {
        name: "P15A-N3", krate: "app_edit_v1", deps: &["app_foundation_v1"], scope: None,
        target: "step_insert_inner", diagnostic: "precondition not satisfied", auxiliary: 0,
        edits: &[("step_insert_inner", "if (self.line_lens[row] as usize) >= EDIT_MAX_COLS {", "if (self.line_lens[row] as usize) > EDIT_MAX_COLS {")],
    },
    Canary {
        name: "P15A-N4", krate: "app_edit_v1", deps: &["app_foundation_v1"], scope: None,
        target: "step_undo_inner", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("step_undo_inner", "if session_gen != self.undo_session_gen {", "if false && session_gen != self.undo_session_gen {")],
    },
    Canary {
        name: "P15C-N1", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "pick_active_superblock_v3", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("pick_active_superblock_v3", "if a.epoch == b.epoch {\n            None", "if a.epoch == b.epoch {\n            Some((true, a))")],
    },
    Canary {
        name: "P15C-N2", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "decode_superblock_v3_authenticated", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("decode_superblock_v3_authenticated", "if !ct_eq_32_pure(&got_mac, &stored_mac) {", "if false && !ct_eq_32_pure(&got_mac, &stored_mac) {")],
    },
    Canary {
        name: "P16A-N1", krate: "block_emit_v1", deps: &["block_ir_v1", "sha256", "validator"], scope: Some("emit_core::bytes::api"),
        target: "emit_v1_ring3_into", diagnostic: "requires not satisfied", auxiliary: 3,
        edits: &[("emit_v1_ring3_into", "if (ow & ro_input_mask) != 0u16 {", "if false && (ow & ro_input_mask) != 0u16 {")],
    },
    Canary {
        name: "P16B-N1", krate: "hw_seal_v2", deps: &["boot_guards", "cap_pt", "ptable", "vtd", "vtd_nvme", "vtd_nvme_rw", "pci_seal_v2"], scope: None,
        target: "select_prod_huge_pool_profile_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("select_prod_huge_pool_profile_pure", "(41usize, 4usize)", "(16usize, 4usize)")],
    },
    Canary {
        name: "P16B-N2", krate: "tpm2_aem", deps: &[], scope: None,
        target: "parse_nv_read_u64_response", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("parse_nv_read_u64_response", "if hdr.tag != TPM2_ST_SESSIONS || hdr.rc != TPM2_RC_SUCCESS || hdr.size < 24u32 {", "if hdr.tag != TPM2_ST_SESSIONS || hdr.size < 24u32 {")],
    },
    Canary {
        name: "P18B-N1", krate: "hw_seal_v2", deps: &[], scope: None,
        target: "ps2_is_unsolicited_reset_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("ps2_is_unsolicited_reset_pure", "!ext && (data == 0x00u8 || data == 0xFFu8 || (!lshift_held && data == 0xAAu8))", "!ext && (data == 0x00u8 || data == 0xFFu8 || data == 0xAAu8)")],
    },
    Canary {
        name: "P18B-N2", krate: "hw_seal_v2", deps: &[], scope: None,
        target: "step_usage", diagnostic: "postcondition not satisfied", auxiliary: 2,
        edits: &[("step_usage", "if (class_cap & HID_CAP_KEYBOARD) == 0u8 {", "if false && (class_cap & HID_CAP_KEYBOARD) == 0u8 {")],
    },
    Canary {
        name: "P18B-N3", krate: "hw_seal_v2", deps: &[], scope: None,
        target: "classify_locked_key_pure", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("classify_locked_key_pure", "if is_fresh { LOCKED_KEY_SUBMIT_FRESH } else { LOCKED_KEY_IGNORE }", "LOCKED_KEY_SUBMIT_FRESH")],
    },
    Canary {
        name: "P18B-N4", krate: "session_v2", deps: SESSION_V2_DEPS, scope: None,
        target: "arbitrate_hid_poll", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("arbitrate_hid_poll", "if has_lock {", "if false && has_lock {")],
    },
    Canary {
        name: "P18B-N5", krate: "session_v2", deps: SESSION_V2_DEPS, scope: None,
        target: "feed_ps2_byte", diagnostic: "postcondition not satisfied", auxiliary: 1,
        edits: &[("feed_ps2_byte", "if (status & 0x01u8) == 0u8 || (status & 0x20u8) == 0u8 || (status & 0xC0u8) != 0u8 {\n            self.phase = 0u8;\n            self.buttons = 0u8;", "if (status & 0x01u8) == 0u8 || (status & 0x20u8) == 0u8 || (status & 0xC0u8) != 0u8 {\n            self.phase = 0u8;")],
    },
    Canary {
        name: "P18B-N6", krate: "prod_display_v2", deps: &["nuc_policy_v2"], scope: None,
        target: "admit_ring3_rect_v2", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("admit_ring3_rect_v2", "if !rect_valid(client_rect, sw, sh) {", "if false && !rect_valid(client_rect, sw, sh) {")],
    },
    Canary {
        name: "P18C-N1", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "can_revoke_keyslot_v4", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("can_revoke_keyslot_v4", "active_keyslot_count_v4(slots) >= 2u8", "active_keyslot_count_v4(slots) >= 1u8")],
    },
    Canary {
        name: "P18C-N2", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "entropy_sufficient_for_keygen", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("entropy_sufficient_for_keygen", "hw_entropy_bits_total(q) >= HW_ENTROPY_MIN_KEYGEN_BITS", "hw_entropy_bits_total(q) >= 0u16")],
    },
    Canary {
        name: "P18C-N3", krate: "nvme_rw_walled", deps: &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], scope: None,
        target: "decode_superblock_v4_with_ct_mac", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("decode_superblock_v4_with_ct_mac", "if !mac_ok_ct {", "if false && !mac_ok_ct {")],
    },
    Canary {
        name: "P18C-N4", krate: "session_v2", deps: SESSION_V2_DEPS, scope: None,
        target: "step_owner_enroll_pure", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("step_owner_enroll_pure", "if !hw_entropy_ok {", "if false && !hw_entropy_ok {")],
    },
    Canary {
        name: "P18C-N5", krate: "session_v2", deps: SESSION_V2_DEPS, scope: None,
        target: "effective_auth_fails", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("effective_auth_fails", "if tpm_clamped > ram_clamped { tpm_clamped } else { ram_clamped }", "ram_clamped")],
    },
    Canary {
        name: "P19A1-N1", krate: "hw_seal_v2", deps: &["boot_guards", "cap_pt", "ptable", "vtd", "vtd_nvme", "vtd_nvme_rw", "pci_seal_v2"], scope: None,
        target: "compute_nvme_slpt_plan_pure", diagnostic: "postcondition not satisfied", auxiliary: 3,
        edits: &[("compute_nvme_slpt_plan_pure", "if last >= MAX_NVME_POOL_PHYS {", "if last > MAX_NVME_POOL_PHYS {")],
    },
    Canary {
        name: "P19B-N1", krate: "vault_fs_v5", deps: &[], scope: None,
        target: "compute_layout_v5", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("compute_layout_v5", "if total_blocks < V5_MIN_VAULT_BLOCKS {", "if total_blocks < 1u64 {")],
    },
    Canary {
        name: "P19B-N2", krate: "vault_fs_v5", deps: &[], scope: None,
        target: "next_cow_commit_v5", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("next_cow_commit_v5", "let m0 = if active_ep >= torn_ep { active_ep } else { torn_ep };", "let m0 = active_ep;")],
    },
    Canary {
        name: "P19B-N3", krate: "vault_fs_v5", deps: &[], scope: None,
        target: "crypto_shred_lock_v5", diagnostic: "postcondition not satisfied", auxiliary: 0,
        edits: &[("crypto_shred_lock_v5", "plaintext_bytes: 0u64,", "plaintext_bytes: st.plaintext_bytes,")],
    },
];

fn check_phase15a_spec_pins(verified: &Path) -> Result<(), String> {
    for (name, expected) in [
        ("app_foundation_v1.rs", "568ea96ba9365ff377b220327d4c560d914fdefd34fbb67173f21fc7c71ef996"),
        ("app_edit_v1.rs", "06b116c5d8da81ee53b5a720a89a4cd3d73d1d046660371b6eb4021f08e331c4"),
    ] {
        let mut bytes = fs::read(verified.join(name)).map_err(|e| e.to_string())?;
        let matches_pin = |src: &[u8]| to_hex(&sha256_bytes(src)) == expected;
        if !matches_pin(&bytes) {
            return Err(format!("P15A-PIN {name} differs from Phase 15A SHA-256 spec pin"));
        }
        bytes[0] ^= 1;
        if matches_pin(&bytes) {
            return Err(format!("P15A-PIN {name} one-byte change accepted"));
        }
        println!("[9c P15A-PIN] {name} SHA256={expected} twin accepted, one-byte change rejected");
    }
    Ok(())
}

// Cross-repo comparison runs in locks_step13.py. Keep the pinned copies
// checkable on a standalone checkout too. Never write to the imported files.
fn check_term_freeze(verified: &Path) -> Result<(), String> {
    for (name, expected) in [
        ("term_grid.rs", "511680e185982c244d07ec997d7f2f224525c72f83faddcb10061648004ca176"),
        ("term_dirty.rs", "138fcd309a72ca8e8a1678b7274c3a5e46e408c0c97dbc43f499464fa2cd3592"),
    ] {
        let mut bytes = fs::read(verified.join(name)).map_err(|e| e.to_string())?;
        let matches_pin = |src: &[u8]| to_hex(&sha256_bytes(src)) == expected;
        if !matches_pin(&bytes) {
            return Err(format!("S13-N11 {name} differs from CreateTerm pin"));
        }
        bytes[0] ^= 1;
        if matches_pin(&bytes) {
            return Err(format!("S13-N11 {name} one-byte change accepted"));
        }
        println!("[9c S13-N11] {name} SHA256={expected} twin accepted, one-byte change rejected");
    }
    Ok(())
}

fn scoped_mutations(
    lock: &ToolLock, verified: &Path, base: &Path, dir: &Path,
    wave3_rx: Option<Receiver<Arc<ProofSnapshot>>>, wave3: &mut Option<Arc<ProofSnapshot>>,
) -> Result<(), String> {
    let start = std::time::Instant::now();
    // Launch the same pinned Verus compiler directly. Resolve rustc DLLs
    // from the locked sysroot instead of invoking rustup for every job.
    let exe = &lock
        .verus_core_files
        .get("rust_verify.exe")
        .ok_or("missing Verus compiler")?
        .path;
    let z3 = &lock.verus_core_files.get("z3.exe").ok_or("missing Z3")?.path;
    let z3_path = z3.to_string_lossy();
    let bin = lock.sysroot_dir.join("bin");
    let envs = [
        ("RUSTUP_TOOLCHAIN", lock.toolchain_name.as_str()),
        ("VERUS_Z3_PATH", z3_path.as_ref()),
        ("PATH", bin.to_str().ok_or("invalid toolchain path")?),
    ];
    let probe = |log: &str| diagnostic_in(log, "// header\nfn probe() {\n}\n", "probe", "subject.rs");
    if !probe(" --> F:\\proofs\\subject.rs:2:7")?
        || !probe(" ::: out/subject.rs:3:1")?
        || probe(" --> dependency.rs:2:7\n ::: not_subject.rs:3:1")?
        || probe(" --> subject.rs:1:1\n ::: subject.rs:4:1")?
    {
        return Err("Gate 2b diagnostic path or function range mismatch".into());
    }
    check_term_freeze(verified)?;
    check_phase15a_spec_pins(verified)?;
    let trials: Vec<_> = CANARIES.iter().flat_map(|m| {
        let seeds = if m.name.starts_with("S13-") { 5 } else if m.name.starts_with("S18-") { 2 } else { 1 };
        (0..seeds).map(move |seed| (m, seed))
    }).collect();
    // Partition into `early` (zero-dep or Base12-only deps; starts immediately when Base12 lands!)
    // vs `late` (depends on Wave3 crates). Zero proofs or seeds dropped — pure DAG hoisting!
    let is_base12_dep = |d: &str| {
        matches!(
            d,
            "boot_guards"
                | "ptable"
                | "slots"
                | "cap_pt"
                | "vtd"
                | "sha256"
                | "validator"
                | "sched"
                | "sys_gov"
                | "block_ir"
                | "block_emit"
                | "system_isolation"
                | "block_ir_v1"
        )
    };
    let (mut early_vec, mut late_vec): (Vec<_>, Vec<_>) = trials
        .into_iter()
        .partition(|(m, _)| m.deps.iter().all(|d| is_base12_dep(d)));
    let band = |m: &Canary| match m.krate {
        "block_emit_v1" | "system_isolation_v1" | "system_isolation_v2" => 0,
        "block_emit_v2_ops" | "block_rewrite_v2" | "validator_v2" => 1,
        "block_ir_v2" | "beat_pub_v2" | "block_q16_v2" => 2,
        "block_emit_v3_isa" | "block_emit_v3_ops" | "block_emit_v3_ctrl" | "block_emit_v3_sem" | "cfnt_cov" => 3,
        "kbd_ps2" if m.target == "init_step" => 3,
        "kbd_ps2" | "sha256_stream" | "airlock_pack" => 4,
        _ => 5,
    };
    early_vec.sort_by_key(|(m, _)| band(m));
    late_vec.sort_by_key(|(m, _)| band(m));
    let split = early_vec.len();
    let mut trials = early_vec;
    trials.extend(late_vec);
    let mut sources = Vec::new();
    let mut run_for = Vec::with_capacity(2 * trials.len());
    // Feed each ready twin and mutant to the next available worker. A slow
    // emitter check need not hold up unrelated checks. Keep both snapshots
    // pinned through the join, and restore queue order before grading.
    let (tx, rx) = std::sync::mpsc::channel::<(usize, Vec<String>, PathBuf)>();
    let jobs = std::sync::Mutex::new(rx);
    // Leave 4 logical threads unpinned so concurrent host latency probes (`blockc`)
    // and the OS scheduler do not get starved by 100% Z3 saturation.
    let workers = std::thread::available_parallelism().map_or(8, |n| n.get().saturating_sub(4).clamp(8, 18));
    let runs = std::thread::scope(|scope| -> Result<Vec<_>, String> {
        let mut handles = Vec::new();
        for _ in 0..workers {
            handles.push(scope.spawn(|| -> Result<Vec<_>, String> {
                let mut results = Vec::new();
                loop {
                    let job = jobs.lock().map_err(|_| "Gate 2b worker queue poisoned")?.recv();
                    let Ok((index, args, cwd)) = job else { break };
                    let out = run_command_with_timeout(exe, &args, Some(&cwd), &envs, Duration::from_secs(60))?;
                    results.push((index, out));
                }
                Ok(results)
            }));
        }
        let mut index = 0;
        let mut enqueue = |canaries: &[(&Canary, u32)], imports: &Path| -> Result<(), String> {
            let mut twins = BTreeMap::new();
            for &(m, seed) in canaries {
                let krate = m.krate;
                let src = fs::read_to_string(verified.join(format!("{krate}.rs")))
                    .map_err(|e| e.to_string())?
                    .replace("\r\n", "\n");
                let mut mutated = src.clone();
                for &(func, a, b) in m.edits {
                    let r = function_range(&mutated, func)?;
                    let patch = unique_patch(&mutated[r.clone()], a, b)?;
                    mutated.replace_range(r, &patch);
                }
                for (kind, body) in [("twin", &src), ("mutant", &mutated)] {
                    let cwd = dir.join(format!("{}-{seed}-{kind}", m.name));
                    let mut args = vec![
                        "--sysroot".into(),
                        lock.sysroot_dir.to_string_lossy().into_owned(),
                        "subject.rs".into(),
                        "--crate-name".into(),
                        krate.into(),
                        "--crate-type".into(),
                        "lib".into(),
                        "--triggers-mode".into(),
                        "silent".into(),
                        "--smt-option".into(),
                        format!("smt.random_seed={seed}"),
                        "-L".into(),
                        format!("dependency={}", imports.display()),
                    ];
                    for dep in m.deps {
                        args.extend([
                            "--import".into(),
                            format!("{dep}={}", imports.join(format!("{dep}.vir")).display()),
                            "--extern".into(),
                            format!("{dep}={}", imports.join(format!("lib{dep}.rlib")).display()),
                        ]);
                    }
                    if let Some(scope) = m.scope {
                        args.extend(["--verify-only-module".into(), scope.into()]);
                    } else {
                        args.push("--verify-root".into());
                    }
                    args.extend(["--verify-function".into(), m.target.into(), "--num-threads".into(), "1".into()]);
                    if kind == "twin" {
                        let proof = *twins.entry((args.clone(), body.clone())).or_insert(index);
                        if proof != index {
                            run_for.push(proof);
                            continue;
                        }
                    }
                    fs::create_dir(&cwd).map_err(|e| e.to_string())?;
                    fs::write(cwd.join("subject.rs"), body).map_err(|e| e.to_string())?;
                    run_for.push(index);
                    tx.send((index, args, cwd)).map_err(|_| "Gate 2b workers stopped")?;
                    index += 1;
                }
                sources.push(mutated);
            }
            Ok(())
        };
        enqueue(&trials[..split], base)?;
        if let Some(rx) = wave3_rx {
            *wave3 = Some(rx.recv().map_err(|_| "Wave3 snapshot unavailable")?);
        }
        enqueue(&trials[split..], wave3.as_ref().map_or(base, |snap| snap.dir.as_path()))?;
        drop(tx);
        let mut runs = Vec::new();
        for handle in handles {
            runs.extend(handle.join().map_err(|_| "Gate 2b worker panicked")??);
        }
        runs.sort_by_key(|(index, _)| *index);
        Ok(runs.into_iter().map(|(_, out)| out).collect())
    })?;
    if run_for.len() != 2 * trials.len() || run_for.last().copied() != runs.len().checked_sub(1) {
        return Err("missing scoped canary output".into());
    }
    let mut errors = vec![];
    println!("[9c] {} pairs, {} Verus launches, {} identical positive runs shared, {workers} workers",
        trials.len(), runs.len(), run_for.len() - runs.len());
    for (i, &(m, seed)) in trials.iter().enumerate() {
        let twin = &runs[run_for[2*i]];
        let mutant = &runs[run_for[2*i+1]];
        for j in 0..2 {
            let run = if j == 0 { twin } else { mutant };
            let log = format!("{}\n{}", run.stdout, run.stderr);
            // This Verus counts loop and bit-vector queries separately.
            // Pin those successes too, on both sides of the mutation.
            let expected = (m.auxiliary + 1 - j, j);
            let counts = crate::runner::parse_verus_counts(&log);
            if run.timed_out
                || counts != Some(expected)
                || run.exit_code != Some(j as i32)
                || (j == 1
                    && (!log.contains(&format!("error: {}", m.diagnostic))
                        || !diagnostic_in(&log, &sources[i], m.target, "subject.rs")?))
            {
                errors.push(format!(
                    "{} {} seed={seed} expected {expected:?}, timeout={} exit={:?}\n{log}",
                    m.name, m.target, run.timed_out, run.exit_code
                ));
            }
        }
        println!(
            "[9c {}] {} twin {:?}, mutant {:?} (verified, errors), {} auxiliary queries ({}ms/{}ms) seed={seed}",
            m.name,
            m.target,
            crate::runner::parse_verus_counts(&twin.stdout),
            crate::runner::parse_verus_counts(&mutant.stdout),
            m.auxiliary, twin.elapsed_ms, mutant.elapsed_ms
        );
    }
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    println!(
        "PASS [9c] M1-M22 + M25-M29 + M30a/M30b/M30c + M31a/M31b + M32 + N2 + M41/M42 + M53a/M53b + M54a/M54b + M55a/M55b + M56a/M56b + M57 + M58a/M58b/M58c + M59a/M59b + M60a/M60b + S13-N1..N10 including N6b/N6c (5 seeds) + S13-N11 twins and targeted SMT failures ({}ms)",
        start.elapsed().as_millis()
    );
    Ok(())
}

fn make_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let base = std::env::temp_dir();
    let seq = SELFTEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = base.join(format!("{prefix}-{}-{seq}", std::process::id()));
    fs::create_dir(&dir)
        .map_err(|e| format!("failed to create unique temp dir {}: {e}", dir.display()))?;
    Ok(dir)
}

#[path="airlock_composition.rs"]
mod airlock_composition;

// The same guest check runs in both images. Make a private source copy
// and change exactly one input after generation. No fault selector, new
// branch or special result case in the production kernel.
pub(super) fn soldier_control(
    lock: &ToolLock,
    root: &Path,
    out: &Path,
    rlibs: &BTreeMap<String, PathBuf>,
    cache: &Path,
    metrics: &mut crate::BuildMetrics,
    normal_sha: &[u8; 32],
    raw: &Path,
) -> Result<(), String> {
    airlock_composition::check(lock, root, out)?;
    let uefi =
        fs::read_to_string(root.join("kernel/hal/src/uefi.rs")).map_err(|e| e.to_string())?;
    let src = uefi.split_whitespace().collect::<String>();
    if src.matches("SIMPLE_FILE_SYSTEM_GUID").count() != 2
        || !src.contains("(bs.handle_protocol)(li.device_handle,&SIMPLE_FILE_SYSTEM_GUID,&mutraw)")
        || src.matches(".open_volume)").count() != 1
        || src.matches("(bs.locate_protocol)").count() != 2
        || !src.contains("(bs.locate_protocol)(&GOP_GUID,")
        || !src.contains("(bs.locate_protocol)(&EFI_RNG_PROTOCOL_GUID,")
        || src.contains("(bs.locate_protocol)(&SIMPLE_FILE_SYSTEM_GUID")
        || !matches!((src.find("=boot_cfg(bs,li)"),src.find("(bs.get_memory_map)")),
            (Some(a),Some(b)) if a<b)
    {
        return Err("C15 SimpleFileSystem selection/order".into());
    }
    println!("PASS [C15 source] only LoadedImage.device_handle, LocateProtocol(SFS)=0, before GetMemoryMap");
    crate::qmp_oracle::nvme_oracle::trace_control()?;
    for (esp, feature) in [
        ("esp-nvme-fatal", "plant_nvme_fatal"),
        ("esp-nvme-high", "nvme_ro_image"),
        ("esp-nvme-two", "nvme_ro_image"),
        ("esp-nvme-m60", "nvme_ro_image"),
        ("esp-nvme-hint", "nvme_ro_image"),
        ("esp-nvme-bad", "nvme_ro_image"),
        ("esp-nvme-stale", "nvme_ro_image"),
    ] {
        let (efi, _) =
            crate::build_kernel_variant(lock, root, out, rlibs, esp, &[feature], cache, metrics)?;
        let key = crate::sha256::sha256_file_bytes(&efi).map_err(|e| e.to_string())?;
        if key == *normal_sha {
            return Err("NVMe control image aliases release".into());
        }
        crate::qmp_oracle::run_qemu_with_host_oracle(
            lock,
            out,
            esp,
            &format!("qemu-{esp}"),
            Duration::from_secs(90),
        )?;
        metrics.qemu_runs += 1;
    }
    let witness = out.join("huge-pool-cases.exe");
    let args = [
        "--edition=2021".into(),
        "-C".into(),
        "panic=abort".into(),
        "--extern".into(),
        format!("huge_pool={}", rlibs["huge_pool"].display()),
        "--extern".into(),format!("nvme_ro={}",rlibs["nvme_ro"].display()),
        "--extern".into(),format!("vtd_nvme={}",rlibs["vtd_nvme"].display()),
        "--extern".into(),format!("sha256_stream={}",rlibs["sha256_stream"].display()),
        "--extern".into(),format!("airlock_pack={}",rlibs["airlock_pack"].display()),
        "-L".into(), format!("dependency={}",out.join("verified").display()),
        "-L".into(),
        format!("dependency={}", lock.verus_core_dir.display()),
        root.join("build/src/huge_pool_cases.rs").display().to_string(),
        "-o".into(),
        witness.display().to_string(),
    ];
    let compile = run_command_with_timeout(
        &lock.rustc_exe()?.path,
        &args,
        None,
        &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
        Duration::from_secs(30),
    )?;
    if compile.exit_code != Some(0) || compile.timed_out {
        return Err(format!("HugePool witness compile: {}", compile.stderr));
    }
    let run = run_command_with_timeout(&witness, &[], None, &[], Duration::from_secs(10))?;
    if run.exit_code != Some(0) || run.timed_out || !run.stdout.contains("PASS HugePool runtime") {
        return Err(format!("HugePool witness: {}{}", run.stderr, run.stdout));
    }
    print!("{}", run.stdout);
    let (twin, clean) =
        crate::run_qemu_with_cpu(lock, out, "esp", "c14-twin.log", "max", Duration::from_secs(35))?;
    if !clean || twin.contains("FATAL") || twin.contains("PANIC") {
        return Err(format!("C14 normal boot failed\n{twin}"));
    }
    crate::qmp_oracle::check_soldier_serial(&twin)?;
    let private = make_temp_dir("createos-c14")?;
    let build = (|| {
        let mut files = Vec::new();
        crate::collect_rs_recursive(&root.join("kernel"), &mut files)?;
        let mut plants = 0;
        for f in files {
            let path = private.join(f.strip_prefix(root).map_err(|e| e.to_string())?);
            fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
            let mut body = fs::read_to_string(&f).map_err(|e| e.to_string())?;
            if f.ends_with("beat_v1l/soldiers.rs") {
                body = unique_patch(
                    &body,
                    "dst[offset(c, i)] = input(c, i);",
                    "dst[offset(c, i)] = input(c, i) ^ i64::from(c == 0 && i == 0);",
                )?;
                plants += 1;
            }
            fs::write(path, body).map_err(|e| e.to_string())?;
        }
        if plants != 1 {
            return Err("C14 coordinate plant count".to_string());
        }
        let ex_dst = private.join("blockc").join("examples");
        fs::create_dir_all(&ex_dst).map_err(|e| e.to_string())?;
        for file in crate::BLANG_TEMPLATES {
            fs::copy(root.join("blockc/examples").join(file), ex_dst.join(file))
                .map_err(|e| e.to_string())?;
        }
        crate::build_kernel_variant(
            lock,
            &private,
            out,
            rlibs,
            "esp-c14-coordinate",
            &[],
            cache,
            metrics,
        )
    })();
    fs::remove_dir_all(&private).map_err(|e| e.to_string())?;
    let mutant_sha = crate::sha256::sha256_file_bytes(&build?.0).map_err(|e| e.to_string())?;
    if mutant_sha == *normal_sha {
        return Err("C14 image alias".into());
    }
    let (log, clean) = crate::run_qemu_with_cpu(
        lock,
        out,
        "esp-c14-coordinate",
        "c14-coordinate.log",
        "max",
        Duration::from_secs(35),
    )?;
    // Row zero heads along +X. Its even x, x+1m and new x are all away
    // from cell boundaries, so the only changed word is out_x[0] (+1).
    let raw = fs::read(raw).map_err(|e| e.to_string())?;
    let mut tile = raw.get(..4096 * 96).ok_or("C14 tile")?.to_vec();
    let x = i64::from_le_bytes(tile[..8].try_into().unwrap());
    tile[..8].copy_from_slice(&(x + 1).to_le_bytes());
    let expected = sha256_bytes(&tile);
    let prefix = u64::from_be_bytes(expected[..8].try_into().unwrap());
    let marker = format!("STEP12_REJECT: tile=0 sha256_prefix={prefix:#x}");
    if !clean
        || !log.contains("V1L suite PASS")
        || !log.lines().any(|s| s == marker)
        || !log.trim_end().ends_with("FATAL: STEP12 soldier digest mismatch")
        || log.matches("FATAL").count() != 1
        || log.contains("PANIC")
        || log.contains("STEP12_TILE: PASS")
        || log.contains("STEP12_SOLDIERS: PASS")
    {
        return Err(format!("C14 expected {marker} then digest rejection\n{log}"));
    }
    println!(
        "PASS [C14] QEMU pos_x[0] XOR 1, {marker}, FATAL: STEP12 soldier digest mismatch, twin={} mutant={}",
        to_hex(normal_sha),
        to_hex(&mutant_sha)
    );
    Ok(())
}

pub fn run_self_test(lock: &ToolLock, root: &Path) -> Result<(), String> {
    run_self_test_ex(lock, root, true, None)
}

pub fn run_self_test_ex(
    lock: &ToolLock,
    root: &Path,
    run_gate1: bool,
    snapshots: Option<SnapshotReceivers>,
) -> Result<(), String> {
    println!("=== CREATEOS v2 BUILD ENGINE SELF-TEST & SCALING SUITE ===");

    // -----------------------------------------------------------------------
    // 1. NIST SHA-256 vectors + Gate 1 Tool Lock
    // -----------------------------------------------------------------------
    let h_empty = to_hex(&sha256_bytes(b""));
    if h_empty != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" {
        return Err(format!("FAIL [SHA-256 empty vector]: got {h_empty}"));
    }
    let h_abc = to_hex(&sha256_bytes(b"abc"));
    if h_abc != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
        return Err(format!("FAIL [SHA-256 abc vector]: got {h_abc}"));
    }
    if run_gate1 {
        let lock_errs = lock.check_all();
        if !lock_errs.is_empty() {
            return Err(format!("FAIL [Gate 1 tools.lock.json]: {:?}", lock_errs));
        }
    }
    if lock.qemu_dll_files.is_empty() {
        return Err("FAIL [Gate 1 qemu.lock.json]: empty QEMU DLL closure!".into());
    }
    println!(
        "PASS [1/8 Gate 1 & SHA-256] NIST vectors ok; all locked tool + {} sysroot + {} QEMU DLL SHA-256 hashes match.",
        lock.sysroot_files.len(),
        lock.qemu_dll_files.len()
    );

    // -----------------------------------------------------------------------
    // 2. Verus-Proved Flat ECS N vs 10N Scaling Count Gate + Planted Faults
    // -----------------------------------------------------------------------
    let mut scaling_report = Vec::new();
    for &extra_jobs in &[10usize, 100, 1000] {
        // Files: 0 (edited input), 1 (job0 output), 2 (shared unrelated input), 3..3+extra_jobs (unrelated outputs)
        let mut g = EcsGraph::new(3 + extra_jobs);
        let j0 = g
            .register_job(vec![0], 1, vec![])
            .map_err(|e| format!("register j0 failed: {e:?}"))?;
        if j0 != 0 {
            return Err("expected j0 == 0".into());
        }
        for k in 0..extra_jobs {
            g.register_job(vec![2], 3 + k, vec![])
                .map_err(|e| format!("register extra job {k} failed: {e:?}"))?;
        }
        let mut reader = g.open_reader();
        let affected = g.collect_affected(&mut reader, 0);
        let visits = reader.observed_count();
        if affected != vec![0] || visits != 1 || reader.observed_at(0) != Some(0) {
            return Err(format!(
                "FAIL [N vs 10N count gate N={extra_jobs}]: affected={affected:?} visits={visits}"
            ));
        }
        scaling_report.push(format!("N={extra_jobs}->visits={visits}"));
    }

    // Early cutoff & decision checks
    if decide_one(true, true, true) != JobDecision::Reuse
        || decide_one(false, true, true) != JobDecision::Run
        || should_propagate(true)
        || !should_propagate(false)
    {
        return Err("FAIL [ECS decide_one / early_cutoff]".into());
    }

    // Planted Faults on ECS Graph: missing_link (cycle / dup producer / bad file id) & extra_scan
    {
        let mut g = EcsGraph::new(4);
        let j0 = g.register_job(vec![0], 1, vec![]).map_err(|e| format!("{e:?}"))?;
        // Duplicate producer on file 1 MUST fail
        if g.register_job(vec![0], 1, vec![]) != Err(GraphErr::DuplicateOutput) {
            return Err("FAIL [plant duplicate_output]: was not rejected!".into());
        }
        // Self-cycle or forward dep (dep >= next job id 1) MUST fail
        if g.register_job(vec![1], 2, vec![1]) != Err(GraphErr::CycleOrInvalidDep) {
            return Err("FAIL [plant cycle_dep]: was not rejected!".into());
        }
        // Produced input without producer in deps MUST fail
        if g.register_job(vec![1], 2, vec![]) != Err(GraphErr::CycleOrInvalidDep) {
            return Err("FAIL [plant missing_producer_dep]: was not rejected!".into());
        }
        // 1-job self-loop (job reads its own output) MUST fail
        {
            let mut g_self = EcsGraph::new(1);
            if g_self.register_job(vec![0], 0, vec![]) != Err(GraphErr::CycleOrInvalidDep) {
                return Err("FAIL [plant 1-job self_loop]: was not rejected!".into());
            }
        }
        // 2-job file cycle (job 0 reads 1 -> writes 0; job 1 reads 0 -> writes 1) MUST fail
        {
            let mut g_cyc = EcsGraph::new(2);
            let _ = g_cyc.register_job(vec![1], 0, vec![]).map_err(|e| format!("{e:?}"))?;
            if g_cyc.register_job(vec![0], 1, vec![0]) != Err(GraphErr::CycleOrInvalidDep) {
                return Err("FAIL [plant 2-job file_cycle]: was not rejected!".into());
            }
        }
        // Invalid FileId MUST fail
        if g.register_job(vec![99], 2, vec![j0]) != Err(GraphErr::InvalidFileId) {
            return Err("FAIL [plant invalid_file_id]: was not rejected!".into());
        }
        // Plant `extra_scan`: reading an unrelated job increases Reader::observed_count past affected.len()
        let _j1 = g.register_job(vec![2], 3, vec![]).map_err(|e| format!("{e:?}"))?;
        let mut reader = g.open_reader();
        let affected = g.collect_affected(&mut reader, 0);
        let _ = reader.read_output(1); // planted extra scan!
        if reader.observed_count() == affected.len() {
            return Err("FAIL [plant extra_scan]: extra read was not detected by Reader!".into());
        }
        // Wide fan-in linear-time registration test (200 produced inputs + duplicate inputs + error mark-reset check)
        {
            const WIDE: usize = 200;
            let mut wg = EcsGraph::new(1 + WIDE + 2);
            let mut wide_inputs = Vec::with_capacity(WIDE + 2);
            let mut wide_deps = Vec::with_capacity(WIDE);
            for i in 0..WIDE {
                let jid = wg
                    .register_job(vec![0], 1 + i, vec![])
                    .map_err(|e| format!("wide prod {i} failed: {e:?}"))?;
                wide_inputs.push(1 + i);
                wide_deps.push(jid);
            }
            // Error path with partial marks MUST reset marks cleanly (missing last dep)
            let mut bad_deps = wide_deps.clone();
            bad_deps.pop();
            if wg.register_job(wide_inputs.clone(), 1 + WIDE, bad_deps) != Err(GraphErr::CycleOrInvalidDep) {
                return Err("FAIL [wide ecs missing_dep]: was not rejected!".into());
            }
            // Now register wide consumer with duplicate inputs cleanly (proves marks were reset)
            wide_inputs.push(1);
            wide_inputs.push(WIDE);
            wg.register_job(wide_inputs, 1 + WIDE, wide_deps)
                .map_err(|e| format!("wide join after error reset failed: {e:?}"))?;
        }
    }
    println!(
        "PASS [2/8 Proved Flat ECS N vs 10N] {} (O(1) visits); rejected dup-producer, cycle, bad-id, extra_scan; O(N) wide fan-in verified.",
        scaling_report.join(", ")
    );

    // -----------------------------------------------------------------------
    // 3. Verus-Proved O(1) Release Gate + Planted Faults
    // -----------------------------------------------------------------------
    {
        let src_key = digest_to_key(&sha256_bytes(b"source-tree-v1"));
        let img_key = digest_to_key(&sha256_bytes(b"bootx64-efi-v1"));
        let wrong_img_key = digest_to_key(&sha256_bytes(b"bootx64-efi-TAMPERED"));

        // All named verdicts together must still fail without the
        // two additional Oracle 9 checkpoints. Each must have its own digest.
        let mut suite = release_gate::RuntimeOracleSuite::new(img_key);
        let key = |i: u8| digest_to_key(&sha256_bytes(&[i]));
        for i in 0..release_gate::ORACLE_SLOT_COUNT {
            if !suite.record_named_slot(i, if i == 0 { img_key } else { key(i as u8) }, true) {
                return Err("FAIL: named oracle control rejected".into());
            }
        }
        if suite.all_verified_for(img_key) || suite.record_v1l_mixed(img_key, true)
            || suite.record_v1l_mixed(key(8), true) || suite.record_v1l_mixed(key(20), false)
            || suite.all_verified_for(img_key) || !suite.record_v1l_mixed(key(20), true)
            || suite.all_verified_for(img_key) || suite.record_v1l_mixed(key(21), true)
            || suite.record_v1l_flagship(img_key, true) || suite.record_v1l_flagship(key(8), true)
            || suite.record_v1l_flagship(key(20), true) || suite.record_v1l_flagship(key(21), false)
            || suite.all_verified_for(img_key) || !suite.record_v1l_flagship(key(21), true)
            || !suite.all_verified_for(img_key) || suite.record_v1l_flagship(key(22), true) {
            return Err("FAIL: mixed or flagship V1L freeze verdict or binding".into());
        }
        println!("PASS Oracle 9 mixed and flagship freezes required, failed, duplicate and reused digests rejected");
        let mut sg = Gate::new(src_key, 1);
        let mut ig = Gate::new(img_key, 1);
        sg.add_required();
        ig.add_required();

        // Dispatch slot 0, then re-dispatch slot 0 -> first ticket is STALE!
        let stale_t = sg.dispatch(0).ok_or("dispatch failed")?;
        let fresh_t = sg.dispatch(0).ok_or("re-dispatch failed")?;
        if sg.report(stale_t, true) {
            return Err("FAIL [plant stale_ticket]: stale ticket was accepted!".into());
        }
        if !sg.report(fresh_t, true) {
            return Err("FAIL [fresh source ticket rejected]".into());
        }

        // Plant `failed_wins`: fail then try to pass on same ticket -> must remain blocked!
        let it1 = ig.dispatch(0).ok_or("image dispatch failed")?;
        if !ig.report(it1, false) {
            return Err("FAIL [image fail report rejected]".into());
        }
        let _ = ig.report(it1, true);
        if can_publish(&sg, src_key, 1, &ig, img_key, 1) {
            return Err("FAIL [plant failed_wins]: failed image was permitted!".into());
        }

        // Clean re-dispatch -> pass
        let it2 = ig.dispatch(0).ok_or("image re-dispatch failed")?;
        if !ig.report(it2, true) {
            return Err("FAIL [image retry pass rejected]".into());
        }
        if !can_publish(&sg, src_key, 1, &ig, img_key, 1) {
            return Err("FAIL [Gate can_publish]: clean passed gates were rejected!".into());
        }
        for bad in [10usize,11] {
            let mut negative=release_gate::RuntimeOracleSuite::new(img_key);
            let mut failing=Gate::new(img_key,1);
            for i in 0..release_gate::ORACLE_SLOT_COUNT {
                if !negative.record_named_slot(i,if i==0 {img_key} else {key(i as u8)},i!=bad)
                    || !failing.add_required() {return Err("slot control setup".into());}
                let ticket=failing.dispatch(i).ok_or("slot control dispatch")?;
                if !failing.report(ticket,i!=bad){return Err("slot control report".into());}
            }
            if !negative.record_v1l_mixed(key(20),true) || !negative.record_v1l_flagship(key(21),true)
                || !release_gate::can_publish_with_oracle(&sg,src_key,1,&ig,img_key,1,&suite)
                || release_gate::can_publish_with_oracle(&sg,src_key,1,&ig,img_key,1,&negative)
                || can_publish(&sg,src_key,1,&failing,img_key,1) || failing.full_recount()!=1 {
                return Err(format!("C2 slot {bad} negative control failed"));
            }
            println!("PASS [C2] slot {bad} failed, publication refused by both gates");
        }
        if sg.blocking_count() != sg.full_recount() || ig.blocking_count() != ig.full_recount() {
            return Err("FAIL [Gate O(1) blocking != full_recount]".into());
        }
        // Plant `wrong_image`: 1-bit different BOOTX64.EFI key MUST be refused!
        if can_publish(&sg, src_key, 1, &ig, wrong_img_key, 1) {
            return Err("FAIL [plant wrong_image]: tampered BOOTX64.EFI key was permitted!".into());
        }

        // Phase 3 DualReleaseGate (`release_gate_v2`) positive + negative controls!
        if DualReleaseGate::new(0, 2).is_some()
            || DualReleaseGate::new(2, 0).is_some()
            || DualReleaseGate::new(42, 42).is_some()
        {
            return Err("FAIL [DualReleaseGate]: accepted zero or aliased verify/prod keys!".into());
        }
        let mut dg_ok = DualReleaseGate::new(0x1111, 0x2222).ok_or("DualReleaseGate::new failed")?;
        if dg_ok.can_publish_dual() {
            return Err("FAIL [DualReleaseGate]: empty gate permitted publish!".into());
        }
        dg_ok.record_verify_evidence(0x1111, true, true);
        dg_ok.record_prod_static_evidence(0x2222, true, true);
        dg_ok.record_prod_oracle22(0x2222, true);
        if dg_ok.can_publish_dual() {
            return Err("FAIL [DualReleaseGate]: published without Oracle #23 NVMe evidence!".into());
        }
        dg_ok.record_prod_oracle23_nvme(0x2222, true, true, true);
        if !dg_ok.can_publish_dual() {
            return Err("FAIL [DualReleaseGate]: clean dual evidence was rejected!".into());
        }
        // Negative controls: missing Micro-asmrefine, outside-wall tamper, or cleartext MUST poison!
        for case in 0..4u8 {
            let mut dg_bad = DualReleaseGate::new(0x1111, 0x2222).unwrap();
            dg_bad.record_verify_evidence(0x1111, true, case != 0);
            dg_bad.record_prod_static_evidence(0x2222, true, case != 1);
            dg_bad.record_prod_oracle22(0x2222, true);
            dg_bad.record_prod_oracle23_nvme(0x2222, true, case != 2, case != 3);
            if dg_bad.can_publish_dual() {
                return Err(format!("FAIL [DualReleaseGate negative case {case}]: poisoned gate permitted!"));
            }
        }
    }
    println!("PASS [3/8 Proved O(1) Release Gate + DualReleaseGate] Clean publish ok; rejected stale_ticket, failed_wins, wrong_image, aliased keys, missing Micro-asmrefine, NVMe tamper/cleartext.");

    // -----------------------------------------------------------------------
    // 4. Verus-Proved Cost Gate (R11) + Planted Faults
    // -----------------------------------------------------------------------
    {
        let card = vec![10u32, 5];
        let costs = vec![100u32, 200]; // floor = 2000 hundredths = 20.00 units; margin 150 -> 30.00 units
        if verdict(&card, &costs, 150, 29) != WITHIN {
            return Err("FAIL [cost_gate]: expected WITHIN".into());
        }
        if verdict(&card, &costs, 150, 31) != OVER {
            return Err("FAIL [plant cost_over_limit]: expected OVER".into());
        }
        if verdict(&card, &costs, 0, 1) != UNKNOWN {
            return Err("FAIL [plant cost_zero_margin]: expected UNKNOWN".into());
        }
        if verdict(&vec![u32::MAX, u32::MAX], &vec![u32::MAX, u32::MAX], 150, 1) != UNKNOWN {
            return Err("FAIL [plant cost_overflow]: expected UNKNOWN".into());
        }
        // Enforced cost gate MUST return Ok on WITHIN and Err on OVER / zero-margin / overflow / mismatch
        if enforce_cost("selftest_ok", &card, &costs, 150, 29).is_err() {
            return Err("FAIL [enforce_cost WITHIN]: unexpectedly rejected".into());
        }
        if enforce_cost("selftest_over", &card, &costs, 150, 31).is_ok() {
            return Err("FAIL [plant enforce_cost OVER]: was not rejected!".into());
        }
        if enforce_cost("selftest_zero", &card, &costs, 0, 1).is_ok() {
            return Err("FAIL [plant enforce_cost zero_margin]: was not rejected!".into());
        }
        if enforce_cost("selftest_ovf", &vec![u32::MAX, u32::MAX], &vec![u32::MAX, u32::MAX], 150, 1).is_ok() {
            return Err("FAIL [plant enforce_cost overflow]: was not rejected!".into());
        }
        if enforce_cost("selftest_len", &vec![1u32], &costs, 150, 1).is_ok() {
            return Err("FAIL [plant enforce_cost len_mismatch]: was not rejected!".into());
        }
        if floor("no_such_crate").is_ok() {
            return Err("FAIL [plant floors unknown_crate]: was not rejected!".into());
        }
        if validate_table(&[("a", 1), ("a", 2)]).is_ok() {
            return Err("FAIL [plant floors duplicate_name]: was not rejected!".into());
        }
        if validate_table(&[("b", 1), ("a", 2)]).is_ok() {
            return Err("FAIL [plant floors unsorted]: was not rejected!".into());
        }
        if validate_table(&[("a", 0)]).is_ok() {
            return Err("FAIL [plant floors zero_floor]: was not rejected!".into());
        }
    }
    println!("PASS [4/8 Proved Cost Gate] WITHIN / OVER / UNKNOWN (zero-margin, overflow) verified.");

    // -----------------------------------------------------------------------
    // 5. Runner Trust Plants (R3 .d undeclared_read, cache tamper/swap, timeout)
    // -----------------------------------------------------------------------
    let tdir = make_temp_dir("createos-v2-selftest")?;
    let res = std::thread::scope(|scope| {
        let dir = &tdir;
        let gate = scope.spawn(move || real_mutations(lock, root, dir, snapshots));
        let tests = run_temp_tests(lock, dir);
        if let Err(ref e) = tests {
            println!("FAIL [run_temp_tests]: {e}");
        }
        gate.join().map_err(|_| "Gate 2b thread panicked")??;
        tests
    });
    let _ = fs::remove_dir_all(&tdir);
    res?;

    println!("=== ALL 9 BUILD ENGINE & M0/GATE-2B SUITES PASSED ===");
    Ok(())
}

fn run_temp_tests(
    lock: &ToolLock,
    tdir: &Path,
) -> Result<(), String> {
    // 5a. Runner cache tamper / foreign key / swapped output / job rename
    {
        let cdir = tdir.join("cache-trust");
        let work = tdir.join("work-trust");
        fs::create_dir_all(&work).map_err(|e| e.to_string())?;
        let fa = work.join("a.bin");
        let fb = work.join("b.bin");
        fs::write(&fa, b"AAA-FIRST-OUTPUT").map_err(|e| e.to_string())?;
        fs::write(&fb, b"BBB-SECOND-OUTPUT").map_err(|e| e.to_string())?;

        let mut tools = BTreeMap::new();
        tools.insert("tool".into(), "deadbeef".into());
        let k1 = compute_recipe_key("test", "job_alpha", &tools, &[], &[("in".into(), fa.clone())])?;
        let k2 = compute_recipe_key("test", "job_beta", &tools, &[], &[("in".into(), fa.clone())])?;
        if k1 == k2 {
            return Err("FAIL [plant job_rename]: renaming job produced identical recipe key!".into());
        }

        let outs = vec![("a.bin".into(), fa.clone()), ("b.bin".into(), fb.clone())];
        let _ = commit_cache_atomic(&cdir, &k1, &outs, "ok log")?;

        // Clean hit
        let dst_a = work.join("out_a.bin");
        let dst_b = work.join("out_b.bin");
        let dst_outs = vec![("a.bin".into(), dst_a.clone()), ("b.bin".into(), dst_b.clone())];
        if try_restore_cache_ex(&cdir, &k1, &dst_outs, true).is_none() {
            return Err("FAIL [cache restore]: clean multi-output cache missed!".into());
        }

        // Plant `foreign_cache`: copy entry under foreign key k2 -> MUST be rejected!
        let foreign_dir = cdir.join(&k2);
        fs::create_dir_all(&foreign_dir).map_err(|e| e.to_string())?;
        for f in ["manifest.txt", "log.txt", "a.bin", "b.bin"] {
            fs::copy(cdir.join(&k1).join(f), foreign_dir.join(f)).map_err(|e| e.to_string())?;
        }
        if try_restore_cache_ex(&cdir, &k2, &dst_outs, true).is_some() {
            return Err("FAIL [plant foreign_cache]: copied foreign cache entry was accepted!".into());
        }

        // Plant `swapped_outputs`: swap a.bin and b.bin inside k1 cache -> MUST be rejected!
        let tmp_swap = cdir.join(&k1).join("swap.tmp");
        fs::rename(cdir.join(&k1).join("a.bin"), &tmp_swap).map_err(|e| e.to_string())?;
        fs::rename(cdir.join(&k1).join("b.bin"), cdir.join(&k1).join("a.bin"))
            .map_err(|e| e.to_string())?;
        fs::rename(&tmp_swap, cdir.join(&k1).join("b.bin")).map_err(|e| e.to_string())?;
        if try_restore_cache_ex(&cdir, &k1, &dst_outs, true).is_some() {
            return Err("FAIL [plant swapped_outputs]: swapped cache artifacts were accepted!".into());
        }
    }

    // 5b. Plant `undeclared_read` via real rustc `.d` depfile enforcement (R3)
    {
        let repo = tdir.join("fake-repo");
        fs::create_dir_all(&repo).map_err(|e| e.to_string())?;
        let main_rs = repo.join("main.rs");
        let secret_rs = repo.join("secret.rs");
        fs::write(&secret_rs, "pub fn x() -> u32 { 42 }\n").map_err(|e| e.to_string())?;
        fs::write(&main_rs, "mod secret;\nfn main() { let _ = secret::x(); }\n")
            .map_err(|e| e.to_string())?;

        let cache = tdir.join("r3-cache");
        let exe_out = tdir.join("r3-out").join("test.exe");
        let dep_out = tdir.join("r3-out").join("test.d");
        let r_bad = compile_rustc_with_depfile(
            lock,
            &repo,
            "r3_undeclared_plant",
            &main_rs,
            &[], // Intentionally omit secret.rs!
            &["--edition".into(), "2021".into()],
            &[("test.exe".into(), exe_out.clone())],
            &dep_out,
            &cache,
            Duration::from_secs(30),
        )?;
        if r_bad.ok || r_bad.undeclared_reads.is_empty() {
            return Err("FAIL [plant undeclared_read]: rustc .d depfile did NOT catch undeclared secret.rs!".into());
        }
        // Cache MUST stay empty after R3 violation!
        if cache.exists() && fs::read_dir(&cache).map(|mut d| d.next().is_some()).unwrap_or(false) {
            return Err("FAIL [plant undeclared_read]: failed R3 job polluted cache!".into());
        }

        // Now declare secret.rs -> MUST succeed and hit cache on 2nd run!
        let r_good1 = compile_rustc_with_depfile(
            lock,
            &repo,
            "r3_declared_ok",
            &main_rs,
            &[secret_rs.clone()],
            &["--edition".into(), "2021".into()],
            &[("test.exe".into(), exe_out.clone())],
            &dep_out,
            &cache,
            Duration::from_secs(30),
        )?;
        let r_good2 = compile_rustc_with_depfile(
            lock,
            &repo,
            "r3_declared_ok",
            &main_rs,
            &[secret_rs],
            &["--edition".into(), "2021".into()],
            &[("test.exe".into(), exe_out)],
            &dep_out,
            &cache,
            Duration::from_secs(30),
        )?;
        if !r_good1.ok || r_good1.cache_hit || !r_good2.ok || !r_good2.cache_hit {
            return Err("FAIL [R3 declared compile]: expected Miss -> Hit".into());
        }
    }

    // 5c. Plant `job_timeout` + grandchild process-tree kill: runaway child + grandchild MUST BOTH be killed!
    {
        let self_exe = std::env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
        let gpid_file = tdir.join("grandchild.pid");
        let res = run_command_with_timeout(
            &self_exe,
            &[
                "--internal-spawn-sleep-10s".into(),
                gpid_file.to_string_lossy().into_owned(),
            ],
            None,
            &[],
            Duration::from_millis(450),
        )?;
        if !res.timed_out || res.elapsed_ms > 5000 {
            return Err(format!(
                "FAIL [plant job_timeout]: timed_out={} elapsed={}ms",
                res.timed_out, res.elapsed_ms
            ));
        }
        #[cfg(windows)]
        {
            if let Ok(pid_txt) = fs::read_to_string(&gpid_file) {
                let gpid = pid_txt.trim();
                if !gpid.is_empty() {
                    std::thread::sleep(Duration::from_millis(120));
                    let chk = std::process::Command::new("tasklist")
                        .args(["/FI", &format!("PID eq {gpid}"), "/FO", "CSV", "/NH"])
                        .output()
                        .map_err(|e| format!("tasklist check failed: {e}"))?;
                    let out = String::from_utf8_lossy(&chk.stdout);
                    if out.contains(&format!("\"{gpid}\"")) {
                        return Err(format!(
                            "FAIL [plant grandchild_kill]: grandchild PID {gpid} survived parent timeout!"
                        ));
                    }
                }
            } else {
                return Err("FAIL [plant grandchild_kill]: child did not spawn grandchild before timeout".into());
            }
        }
        // 5d. Parallel batch runner: 3 concurrent sleepers at 200ms MUST all time out with peak_active == 3!
        let batch_tasks = vec![
            (vec!["--internal-sleep-10s".into()], None),
            (vec!["--internal-sleep-10s".into()], None),
            (vec!["--internal-sleep-10s".into()], None),
        ];
        let (batch_res, peak_active) =
            run_parallel_batch(&self_exe, &batch_tasks, &[], Duration::from_millis(200), 8)?;
        if batch_res.len() != 3 || !batch_res.iter().all(|r| r.timed_out) || peak_active != 3 {
            return Err(format!(
                "FAIL [plant parallel_batch_timeout]: len={} all_to={} peak_active={}",
                batch_res.len(),
                batch_res.iter().all(|r| r.timed_out),
                peak_active
            ));
        }
    }
    println!("PASS [5/8 Runner Trust & R3] Caught undeclared_read (cache blocked), foreign_cache, swapped_outputs, job_rename, job_timeout.");

    // -----------------------------------------------------------------------
    // 6. Gate 2 (Trust), Gate 8 (Totality), Gate 3 & 4 (Verus Cache + Anti-Vacuity)
    // -----------------------------------------------------------------------
    {
        let empty_allow: BTreeSet<&str> = BTreeSet::new();
        let plants = [
            ("assume", "fn f() { assume(false); }\n", true),
            ("ext_body", "#[verifier::external_body]\nfn f() {}\n", true),
            ("ghost_split", "#[cfg(verus_keep_ghost)]\nfn f() {}\n", true),
            ("ghost_body_split", "#[cfg(verus_keep_ghost_body)]\nfn f() {}\n", true),
            ("in_verif_split", "#[cfg(verus_in_verification)]\nfn f() {}\n", true),
            ("verify_core_split", "#[cfg(verus_verify_core)]\nfn f() {}\n", true),
            ("kernel_float", "fn f(x: f32) -> f32 { x }\n", true),
            ("no_dec", "#[verifier::exec_allows_no_decreases_clause]\nfn f() {}\n", true),
            ("macro_rules", "macro_rules! m { () => {}; }\n", true),
            ("include_str", "const S: &str = include_str!(\"x\");\n", true),
            ("std_leak", "fn f() { let _ = std::vec::Vec::<u8>::new(); }\n", true),
            // Adversarial lexer & token-stream stress-test plants (Sonnet 5.5 red-team):
            ("br_raw_backslash", "fn f() { let _a = br\"\\\"; assume(false); let _b = \"\"; }\n", true),
            ("cr_raw_backslash", "fn f() { let _a = cr\"\\\"; assume(false); let _b = \"\"; }\n", true),
            ("split_line_assume", "fn f() { assume\n(false); }\n", true),
            ("raw_ident_assume", "fn f() { r#assume(false); }\n", true),
            // Neon XHigh adversarial Gate 2 negative controls:
            ("verifier_paren_external", "#[verifier(external)]\nfn f() {}\n", true),
            ("paren_assume", "fn f() { (assume)(false); }\n", true),
            ("aliased_assume", "fn f() { let g = assume; g(false); }\n", true),
            ("naked_asm", "fn f() { core::arch::naked_asm!(\"ret\"); }\n", true),
            ("core_no_mangle", "#[no_mangle]\npub fn spoof() {}\n", true),
            ("core_link_section", "#[link_section = \".kpti\"]\npub fn spoof() {}\n", true),
            ("external_path_attr", "#[path = \"C:/tmp/evil.rs\"]\nmod evil;\n", true),
            ("verus_broadcast", "broadcast proof fn ax() ensures true {}\n", true),
            ("verus_axiom_fn", "verus! { axiom fn ax() ensures false; }\n", true),
            ("verus_verify_external", "#[verus_verify(external)]\npub fn f() -> bool { false }\n", true),
            ("verus_spec_attr", "#[verus_spec]\npub fn f() -> bool { false }\n", true),
            ("attr_external_generic", "#[vstd::contrib::external]\npub fn f() -> bool { false }\n", true),
            ("verus_integer_ring", "proof fn r(x: int) { assert(x == x) by (integer_ring); }\n", true),
        ];
        for (name, code, ban_std) in plants {
            let (v, _) = scan_trust_str(name, code, true, ban_std, &empty_allow);
            if v.is_empty() {
                return Err(format!("FAIL [Gate 2 plant {name}]: NOT CAUGHT!"));
            }
        }
        let (v_clean, _) = scan_trust_str(
            "clean.rs",
            "// comment mentioning assume(false), f32, and std::vec\nfn ok(x: u64) -> u64 { x }\n",
            true,
            true,
            &empty_allow,
        );
        if !v_clean.is_empty() {
            return Err(format!("FAIL [Gate 2 clean false positive]: {v_clean:?}"));
        }
        // Split-line `asm\n!(...)` & brace-delimited `asm!{...}` honest asm counter checks
        let split_asm = "fn bad() { unsafe { core::arch::asm\n!(\n\"nop\"\n); } }\n";
        let (v_split, n_split) = scan_trust_str("split_asm.rs", split_asm, true, true, &empty_allow);
        if v_split.is_empty() || n_split != 1 {
            return Err(format!("FAIL [Gate 2 split-line asm bypass]: hits={} asm_lines={}", v_split.len(), n_split));
        }
        let brace_asm = "fn bad() { unsafe { asm!{\n\"nop\"\n\"nop\"\n}; } }\n";
        let (_, n_brace) = scan_trust_str("brace_asm.rs", brace_asm, true, true, &empty_allow);
        if n_brace != 2 {
            return Err(format!("FAIL [Gate 2 brace asm count]: expected 2, got {}", n_brace));
        }
        let semi_asm = "fn bad() { unsafe { asm!(\"nop; nop; nop\"); } }\n";
        let (_, n_semi) = scan_trust_str("semi_asm.rs", semi_asm, true, true, &empty_allow);
        if n_semi != 3 {
            return Err(format!("FAIL [Gate 2 semicolon-packed asm count]: expected 3, got {}", n_semi));
        }

        // Out-of-line `mod secret;` and rlimit/spinoff/loop_isolation plants (Gate 2) MUST be caught!
        let (v_mod, _) = scan_trust_str("mod_plant.rs", "mod secret;\n", true, true, &empty_allow);
        if v_mod.is_empty() {
            return Err("FAIL [Gate 2 plant mod_file]: out-of-line `mod secret;` NOT CAUGHT!".into());
        }
        for (label, src) in [
            ("rlimit_attr", "#[verifier::rlimit(50)]\nfn f() {}\n"),
            ("spinoff_attr", "#[verifier::spinoff_prover]\nfn f() {}\n"),
            ("loop_iso_attr", "#[verifier::loop_isolation(false)]\nfn f() {}\n"),
        ] {
            let (vr, _) = scan_trust_str(label, src, true, true, &empty_allow);
            if vr.is_empty() {
                return Err(format!("FAIL [Gate 2 plant {label}]: NOT CAUGHT!"));
            }
        }

        // Gate 8 totality plants
        let g8_bad_req = "pub fn bad(x: u32) -> u32 requires x < 10 { x }\n";
        if scan_gate8_totality_str("g8_req", g8_bad_req).is_empty() {
            return Err("FAIL [Gate 8 plant pub_requires]: NOT CAUGHT!".into());
        }
        let g8_bad_field = "pub struct S { pub x: u32 }\nimpl S { #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n";
        if scan_gate8_totality_str("g8_field", g8_bad_field).is_empty() {
            return Err("FAIL [Gate 8 plant pub_field]: NOT CAUGHT!".into());
        }
        // Fable Blind Spot #2 & Bug 5 plants: `impl Trait` in signatures/return types MUST NOT clear tracked impl struct!
        for (lbl, code) in [
            ("g8_impl_fn", "pub struct S { pub x: u32 }\nimpl S { fn m(f: impl Fn(u8) -> u8) -> u8 { 0 } #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n"),
            ("g8_ref_lt_impl", "pub struct S { pub x: u32 }\nimpl S { fn m<'a>(&'a self) -> &'a impl Copy { &self.x } #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n"),
            ("g8_ref_mut_impl", "pub struct S { pub x: u32 }\nimpl S { fn m(&mut self) -> &mut impl Copy { &mut self.x } #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n"),
            ("g8_arr_impl", "pub struct S { pub x: u32 }\nimpl S { fn m(&self) -> [impl Copy; 2] { [0u8, 0u8] } #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n"),
        ] {
            if scan_gate8_totality_str(lbl, code).is_empty() {
                return Err(format!("FAIL [Gate 8 plant {lbl}]: NOT CAUGHT!"));
            }
        }
        let g8_bad_path_impl = "pub struct S { pub x: u32 }\nimpl crate::S { #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n";
        if scan_gate8_totality_str("g8_path_impl", g8_bad_path_impl).is_empty() {
            return Err("FAIL [Gate 8 plant impl crate::S]: NOT CAUGHT!".into());
        }
        let g8_bad_pub_exec = "pub exec fn bypass(x: u64) -> u64 requires x > 0 { x }\n";
        if scan_gate8_totality_str("g8_pub_exec", g8_bad_pub_exec).is_empty() {
            return Err("FAIL [Gate 8 plant pub exec fn]: NOT CAUGHT!".into());
        }
        let g8_bad_trait = "pub trait Bypass { fn bad(&self, x: u64) -> u64 requires x > 0 { x } }\n";
        if scan_gate8_totality_str("g8_pub_trait", g8_bad_trait).is_empty() {
            return Err("FAIL [Gate 8 plant pub trait fn]: NOT CAUGHT!".into());
        }
        let g8_good = "pub struct S { x: u32 }\nimpl S {\n  #[verifier::type_invariant]\n  spec fn inv(self) -> bool { self.x < 5 }\n  pub proof fn lemma(a: int) requires a > 0 {}\n  pub fn total(x: u32) -> u32 ensures true { x }\n}\n";
        let g8_ok = scan_gate8_totality_str("g8_good", g8_good);
        if !g8_ok.is_empty() {
            return Err(format!("FAIL [Gate 8 clean false positive]: {g8_ok:?}"));
        }

        // Gate 3 & 4: real verus-core Miss -> Hit + anti-vacuity assert(false)
        let good_rs = tdir.join("good_v.rs");
        fs::write(
            &good_rs,
            "use vstd::prelude::*;\nverus! {\npub fn add_one(x: u32) -> (r: u32) ensures x < 100 ==> r == x + 1 { if x < 100 { x + 1 } else { x } }\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let v_cache = tdir.join("verus-cache");
        let r1 = prove_verus_crate_ex(
            lock,
            "core",
            "good_v",
            &good_rs,
            &tdir.join("vout1"),
            &v_cache,
            &[],
            true,
            true,
            1,
            Duration::from_secs(60),
            true,
            true,
            None,
        )?;
        let r2 = prove_verus_crate_ex(
            lock,
            "core",
            "good_v",
            &good_rs,
            &tdir.join("vout2"),
            &v_cache,
            &[],
            true,
            true,
            1,
            Duration::from_secs(60),
            true,
            true,
            None,
        )?;
        if !r1.ok || r1.cache_hit || !r2.ok || !r2.cache_hit {
            return Err(format!(
                "FAIL [Gate 3 verus cache]: r1=(ok={},hit={}) r2=(ok={},hit={})\n{}",
                r1.ok, r1.cache_hit, r2.ok, r2.cache_hit, r1.log
            ));
        }

        let bad_rs = tdir.join("vacuity_plant.rs");
        fs::write(
            &bad_rs,
            "use vstd::prelude::*;\nverus! {\npub proof fn must_fail() { assert(false); }\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let rb = prove_verus_crate_ex(
            lock,
            "core",
            "vacuity_plant",
            &bad_rs,
            &tdir.join("vout3"),
            &v_cache,
            &[],
            false,
            false,
            1,
            Duration::from_secs(60),
            false,
            false,
            None,
        )?;
        if !is_genuine_smt_rejection_for(&rb, Some("vacuity_plant"), true) {
            return Err(format!(
                "FAIL [Gate 4 anti-vacuity]: assert(false) was NOT genuinely rejected by SMT!\n{}",
                rb.log
            ));
        }
        // Real non-SMT failure plants (Fable Bug 4): missing-import and syntax-error MUST NOT count as genuine SMT rejection!
        let miss_rs = tdir.join("missing_import_plant.rs");
        fs::write(&miss_rs, "extern crate no_such_crate_xyz;\nuse vstd::prelude::*;\nverus! { pub proof fn f() {} }\n")
            .map_err(|e| e.to_string())?;
        let r_miss = prove_verus_crate_ex(
            lock, "core", "missing_import_plant", &miss_rs, &tdir.join("vout_miss"), &v_cache,
            &[], false, false, 1, Duration::from_secs(30), false, false, None,
        )?;
        if is_genuine_smt_rejection(&r_miss) {
            return Err(format!("FAIL [plant missing_import]: falsely accepted as genuine SMT rejection!\n{}", r_miss.log));
        }
        let syn_rs = tdir.join("syntax_err_plant.rs");
        fs::write(&syn_rs, "use vstd::prelude::*;\nverus! { pub proof fn broken( { }\n")
            .map_err(|e| e.to_string())?;
        let r_syn = prove_verus_crate_ex(
            lock, "core", "syntax_err_plant", &syn_rs, &tdir.join("vout_syn"), &v_cache,
            &[], false, false, 1, Duration::from_secs(30), false, false, None,
        )?;
        if is_genuine_smt_rejection(&r_syn) {
            return Err(format!("FAIL [plant syntax_err]: falsely accepted as genuine SMT rejection!\n{}", r_syn.log));
        }
        // Negative controls on `is_genuine_smt_rejection`: timeout and `0 verified, 0 errors` MUST return false!
        let fake_timeout = VerusRunResult {
            ok: false,
            cache_hit: false,
            timed_out: true,
            exit_code: None,
            verified_count: 0,
            error_count: 1,
            outputs_digest: String::new(),
            log: "TIMEOUT after 5ms\n".into(),
            elapsed_ms: 5,
        };
        if is_genuine_smt_rejection(&fake_timeout) {
            return Err("FAIL [plant genuine_smt timeout]: timeout falsely accepted as SMT rejection!".into());
        }
        let fake_zero = VerusRunResult {
            ok: false,
            cache_hit: false,
            timed_out: false,
            exit_code: Some(1),
            verified_count: 0,
            error_count: 1,
            outputs_digest: String::new(),
            log: "verification results:: 0 verified, 0 errors\n".into(),
            elapsed_ms: 5,
        };
        if is_genuine_smt_rejection(&fake_zero) {
            return Err("FAIL [plant genuine_smt zero_errors]: 0-error summary falsely accepted as SMT rejection!".into());
        }
    }
    println!("PASS [6/8 Gates 2, 3, 4 & 8] Caught 28 trust plants (incl. axiom/verus_verify(external)/verifier(external)/naked_asm/linker_attr/path), split+semi asm ratchet, 5 Gate 8 plants; Verus Miss->Hit & assert(false) verified.");

    // -----------------------------------------------------------------------
    // 7. Hardened Gate 5, Gate 5b (Privileged Census & .kpti), Gate 6 (.pdata)
    // -----------------------------------------------------------------------
    {
        // Synthetic disassembly checks for Hardened Gate 5 (*64, memory-only x87, regs) & Gate 5b
        let simd_samples = [
            "Disassembly of section .text:\n  1000: 66 48 0f 6e c0\tmovq\txmm0, rax\n",
            "Disassembly of section .text:\n  1005: c5 f5 ef c9\tvpxor\tymm1, ymm1, ymm1\n",
            "Disassembly of section .text:\n  1008: 62 f1 7d 48 ef ff\tvpxord\tzmm31, zmm31, zmm31\n",
            "Disassembly of section .text:\n  100a: d9 c0\tfld\tst(0)\n",
            "Disassembly of section .text:\n  100c: 48 0f ae 28\txrstor64\t[rax]\n",
            "Disassembly of section .text:\n  1010: d9 28\tfldcw\tword ptr [rax]\n",
            "Disassembly of section .text:\n  1012: df e0\tfnstsw\tax\n",
            "Disassembly of section .text:\n  1014: 0f 77\temms\n",
        ];
        for s in simd_samples {
            let a = audit_efi_disasm_str(s, 0, false, None);
            if a.simd_hits.is_empty() {
                return Err(format!("FAIL [Gate 5 hardened missed]: {}", s.trim()));
            }
        }
        // Verify `.kpti` xrstor64 + xsave64 + `.text` xsetbv allowlist & `verw` non-SIMD census
        let kpti_ok = "Disassembly of section .text:\n  1000: 0f 01 d1\txsetbv\nDisassembly of section .kpti:\n  2000: fc\tcld\n  2001: 0f 01 ca\tclac\n  2004: 48 0f ae 28\txrstor64\t[rax]\n  2008: 48 0f ae 20\txsave64\t[rax]\n  200c: 0f 00 28\tverw\tword ptr [rax]\n";
        let a_ok = audit_efi_disasm_str(kpti_ok, 0, true, Some(4096));
        if !a_ok.simd_hits.is_empty()
            || !a_ok.banned_priv_hits.is_empty()
            || a_ok.kpti_xrstor64_count != 1
            || a_ok.kpti_xsave64_count != 1
            || a_ok.text_xsetbv_count != 1
        {
            return Err(format!("FAIL [Gate 5/5b clean .kpti/.text false positive]: {a_ok:?}"));
        }
        // Negative plants for M7/P1: 2nd xrstor64, 2nd xsave64, xrstor64/xsave64 in .text, 32-bit xrstor in .kpti, 2nd xsetbv, xsetbv in .kpti
        let bad_xsave_samples = [
            "Disassembly of section .kpti:\n  2000: 48 0f ae 28\txrstor64\t[rax]\n  2004: 48 0f ae 28\txrstor64\t[rax]\n",
            "Disassembly of section .kpti:\n  2000: 48 0f ae 20\txsave64\t[rax]\n  2004: 48 0f ae 20\txsave64\t[rax]\n",
            "Disassembly of section .text:\n  1000: 48 0f ae 28\txrstor64\t[rax]\n",
            "Disassembly of section .text:\n  1000: 48 0f ae 20\txsave64\t[rax]\n",
            "Disassembly of section .kpti:\n  2000: 0f ae 28\txrstor\t[rax]\n",
            "Disassembly of section .text:\n  1000: 0f 01 d1\txsetbv\n  1003: 0f 01 d1\txsetbv\n",
            "Disassembly of section .kpti:\n  2000: 0f 01 d1\txsetbv\n",
        ];
        for s in bad_xsave_samples {
            let ab = audit_efi_disasm_str(s, 0, true, Some(4096));
            if ab.simd_hits.is_empty() {
                return Err(format!("FAIL [Gate 5 M7 xsave/xsetbv plant missed]: {}", s.trim()));
            }
        }
        // Negative plants for Neon M3: missing xrstor64/xsetbv, fxtract, addr32-prefixed syscall, (bad) in .kpti
        let a_missing = audit_efi_disasm_str("Disassembly of section .kpti:\n  2000: fc\tcld\n", 0, true, Some(4096));
        if a_missing.banned_priv_hits.len() < 2 {
            return Err(format!("FAIL [Gate 5b Neon M3 missing xrstor64/xsetbv not caught]: {a_missing:?}"));
        }
        let a_fxtract = audit_efi_disasm_str("Disassembly of section .text:\n  1000: d9 f4\tfxtract\n", 0, false, None);
        if a_fxtract.simd_hits.is_empty() {
            return Err("FAIL [Gate 5 Neon M3 fxtract missed]".into());
        }
        let a_prefixed = audit_efi_disasm_str("Disassembly of section .text:\n  1000: 67 0f 05\taddr32 syscall\n", 0, false, None);
        if a_prefixed.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b Neon M3 addr32 syscall missed]".into());
        }
        let a_bad_kpti = audit_efi_disasm_str("Disassembly of section .kpti:\n  2000: ff\t(bad)\n", 0, false, Some(4096));
        if a_bad_kpti.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b (bad) in .kpti missed]".into());
        }
        // llvm-objdump emits `<unknown>` for undecodable bytes in .kpti
        let a_unk_kpti = audit_efi_disasm_str("Disassembly of section .kpti:\n  2000: 06\t<unknown>\n", 0, false, Some(4096));
        if a_unk_kpti.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b M1 <unknown> in .kpti missed]".into());
        }
        let a_xaq = audit_efi_disasm_str("Disassembly of section .text:\n  1000: f2 0f 05\txacquire syscall\n", 0, false, None);
        if a_xaq.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b xacquire syscall missed]".into());
        }
        // Oversized .kpti > 4096 MUST fail Gate 5b!
        let a_big = audit_efi_disasm_str(kpti_ok, 0, true, Some(4097));
        if a_big.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b plant .kpti > 4096B]: NOT CAUGHT!".into());
        }
        // Banned privileged + VMX opcodes MUST fail Gate 5b! (H5)
        for op in ["syscall", "swapgs", "popfq", "std", "stac", "sysenter", "vmcall", "vmxon", "vmlaunch", "invept"] {
            let sample = format!("Disassembly of section .text:\n  1000: 0f 05\t{op}\n");
            let ab = audit_efi_disasm_str(&sample, 0, false, None);
            if ab.banned_priv_hits.is_empty() {
                return Err(format!("FAIL [Gate 5b plant {op}]: NOT CAUGHT!"));
            }
        }

        // Gate 5c (Step 18) secret-hygiene + CT + .pdata scrub + W^X positive & negative controls
        let g5c_map = concat!(
            " Preferred load address is 0000000140000000\n",
            " 0001:00001000 hal_explicit_zero 0000000140001000 f\n",
            " 0001:00001100 hal_scrub_stack_below 0000000140001100 f\n",
            " 0001:00001200 ct_eq_32 0000000140001200 f\n",
            " 0001:00001300 hal_scrub_all_secret_cells 0000000140001300 f\n",
            " 0001:00001400 hal_verify_passphrase_ct 0000000140001400 f\n",
            " 0001:00001500 scrub_now 0000000140001500 f\n",
        );
        let g5c_good_disasm = concat!(
            "Disassembly of section .text:\n",
            "  140001000: c3\tret\n",
            "  140001100: e8 fb fe ff ff\tcall\t0x140001000\n",
            "  140001105: c3\tret\n",
            "  140001200: 48 31 d0\txor\trax, rdx\n",
            "  140001203: 0f 94 c0\tsete\tal\n",
            "  140001206: c3\tret\n",
            "  140001300: e9 fb fc ff ff\tjmp\t0x140001000\n",
            "  140001400: e8 fb fd ff ff\tcall\t0x140001200\n",
            "  140001405: e8 f6 fb ff ff\tcall\t0x140001000\n",
            "  14000140a: e8 f1 fb ff ff\tcall\t0x140001000\n",
            "  14000140f: e8 ec fb ff ff\tcall\t0x140001000\n",
            "  140001414: e8 e7 fb ff ff\tcall\t0x140001000\n",
            "  140001419: e8 e2 fc ff ff\tcall\t0x140001100\n",
            "  14000141e: c3\tret\n",
            "  140001500: e8 fb fa ff ff\tcall\t0x140001000\n",
            "  140001505: c3\tret\n",
        );
        let g5c_ok = audit_efi_secret_hygiene_str(g5c_good_disasm, g5c_map, &[(0x1100, 3104)], vec![])?;
        if !g5c_ok.violations.is_empty() {
            return Err(format!("FAIL [Gate 5c clean control]: {:?}", g5c_ok.violations));
        }
        // Negative 1: conditional jump `jne` or tail-call `jmp` in `ct_eq_32` MUST fail Gate 5c!
        for bad_br in ["75 02\tjne\t0x140001206", "e9 00 00 00 00\tjmp\t0x140009000", "72 02\tjc\t0x140001206", "e2 fe\tloop\t0x140001200"] {
            let g5c_bad = g5c_good_disasm.replace("0f 94 c0\tsete\tal", bad_br);
            if audit_efi_secret_hygiene_str(&g5c_bad, g5c_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
                return Err(format!("FAIL [Gate 5c plant `{bad_br}` in ct_eq_32]: NOT CAUGHT!"));
            }
        }
        // Negative 2: `div` / `bsf` / `call` in `ct_eq_32` MUST fail Gate 5c!
        for bad_op in ["f7 f1\tdiv\trcx", "0f bc c1\tbsf\teax, ecx", "e8 00 00 00 00\tcall\t0x140009000"] {
            let mut_d = g5c_good_disasm.replace("48 31 d0\txor\trax, rdx", bad_op);
            if audit_efi_secret_hygiene_str(&mut_d, g5c_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
                return Err(format!("FAIL [Gate 5c plant `{bad_op}` in ct_eq_32]: NOT CAUGHT!"));
            }
        }
        // Negative 2b: code placed AFTER first `ret` in `ct_eq_32` MUST fail Gate 5c!
        let g5c_post_ret = g5c_good_disasm.replace(
            "  140001206: c3\tret\n",
            "  140001206: c3\tret\n  140001207: 75 02\tjne\t0x140001209\n",
        );
        if audit_efi_secret_hygiene_str(&g5c_post_ret, g5c_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c plant post-ret code in ct_eq_32]: NOT CAUGHT!".into());
        }
        // Negative 3: undersized `hal_scrub_stack_below` (.pdata 512 B < 3072 B) MUST fail Gate 5c!
        if audit_efi_secret_hygiene_str(g5c_good_disasm, g5c_map, &[(0x1100, 512)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c plant undersized scrub frame]: NOT CAUGHT!".into());
        }
        // Negative 4: W+X PE section MUST fail Gate 5c!
        if audit_efi_secret_hygiene_str(g5c_good_disasm, g5c_map, &[(0x1100, 3104)], vec![".rwx".into()])?.violations.is_empty() {
            return Err("FAIL [Gate 5c plant W+X PE section]: NOT CAUGHT!".into());
        }
        // Negative 5: LLVM DSE deleting even ONE of the 4 `hal_explicit_zero` calls in `hal_verify_passphrase_ct` MUST fail Gate 5c!
        let g5c_dse = g5c_good_disasm.replace("  140001414: e8 e7 fb ff ff\tcall\t0x140001000\n", "  140001414: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_dse, g5c_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c plant DSE deleted digest zero in hal_verify_passphrase_ct]: NOT CAUGHT!".into());
        }
        // Negative 5b (Phase 15A/19A `G5c-P15A-1..3`, `G5c-P19A-1`): prod editor/shell/JIT scrubbers MUST retain `hal_zero_and_clflush_raw` (`clflush`+`mfence`) / `explicit_zero_slice`!
        let g5c_p15a_map = concat!(
            " Preferred load address is 0000000140000000\n",
            " 0001:00001000 hal_explicit_zero 0000000140001000 f\n",
            " 0001:00001100 hal_scrub_stack_below 0000000140001100 f\n",
            " 0001:00001200 ct_eq_32 0000000140001200 f\n",
            " 0001:00001300 hal_scrub_all_secret_cells 0000000140001300 f\n",
            " 0001:00001400 hal_verify_passphrase_ct 0000000140001400 f\n",
            " 0001:00001500 scrub_now 0000000140001500 f\n",
            " 0001:00001600 _RNvNtCs0_10kernel_hal6secret19explicit_zero_slice 0000000140001600 f\n",
            " 0001:00001680 _RNvNtCs0_10kernel_hal6secret24hal_zero_and_clflush_raw 0000000140001680 f\n",
            " 0001:00001700 _RNvNtCs0_16kernel_prod_core4boot25scrub_prod_editor_and_jit 0000000140001700 f\n",
            " 0001:00001800 _RNvMNtCs0_16kernel_prod_core4bootNtB2_10SessionCtx13clear_cmd_buf 0000000140001800 f\n",
            " 0001:00001900 _RNvMNtCs0_16kernel_prod_core9r3_jit_v2NtB2_10JitScratch10scrub_zero 0000000140001900 f\n",
            " 0001:00001a00 hal_derive_vault_key_argon2id 0000000140001a00 f\n",
        );
        let g5c_p15a_good = format!(
            "{}{}",
            g5c_good_disasm,
            concat!(
                "  140001600: e9 fb f9 ff ff\tjmp\t0x140001000\n",
                "  140001680: e8 7b f9 ff ff\tcall\t0x140001000\n",
                "  140001685: 0f ae 39\tclflush\tbyte ptr [rcx]\n",
                "  140001688: 0f ae f0\tmfence\t\n",
                "  14000168b: c3\tret\n",
                "  140001700: e8 7b ff ff ff\tcall\t0x140001680\n",
                "  140001705: e8 76 ff ff ff\tcall\t0x140001680\n",
                "  14000170a: e8 71 ff ff ff\tcall\t0x140001680\n",
                "  14000170f: e8 6c ff ff ff\tcall\t0x140001680\n",
                "  140001714: e8 67 ff ff ff\tcall\t0x140001680\n",
                "  140001719: e8 62 ff ff ff\tcall\t0x140001680\n",
                "  14000171e: c3\tret\n",
                "  140001800: e8 fb fd ff ff\tcall\t0x140001600\n",
                "  140001805: c3\tret\n",
                "  140001900: e8 fb fc ff ff\tcall\t0x140001600\n",
                "  140001905: e8 f6 fc ff ff\tcall\t0x140001600\n",
                "  14000190a: e8 f1 fc ff ff\tcall\t0x140001600\n",
                "  14000190f: c3\tret\n",
                "  140001a00: e8 fb f5 ff ff\tcall\t0x140001000\n",
                "  140001a05: e8 f6 f5 ff ff\tcall\t0x140001000\n",
                "  140001a0a: e8 f1 f5 ff ff\tcall\t0x140001000\n",
                "  140001a0f: e8 ec f5 ff ff\tcall\t0x140001000\n",
                "  140001a14: e8 e7 f5 ff ff\tcall\t0x140001000\n",
                "  140001a19: e8 e2 f6 ff ff\tcall\t0x140001100\n",
                "  140001a1e: c3\tret\n",
            )
        );
        let g5c_p15a_ok = audit_efi_secret_hygiene_str(&g5c_p15a_good, g5c_p15a_map, &[(0x1100, 3104)], vec![])?;
        if !g5c_p15a_ok.violations.is_empty() {
            return Err(format!("FAIL [Gate 5c P15A clean control]: {:?}", g5c_p15a_ok.violations));
        }
        // G5c-P15A-1: drop one `hal_zero_and_clflush_raw` from `scrub_prod_editor_and_jit`
        let g5c_p15a_n1 = g5c_p15a_good.replace("  140001719: e8 62 ff ff ff\tcall\t0x140001680\n", "  140001719: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_p15a_n1, g5c_p15a_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c G5c-P15A-1 DSE in scrub_prod_editor_and_jit]: NOT CAUGHT!".into());
        }
        // G5c-P19A-1: drop `clflush` from `hal_zero_and_clflush_raw` (cold-boot regression!)
        let g5c_p19a_n1 = g5c_p15a_good.replace("  140001685: 0f ae 39\tclflush\tbyte ptr [rcx]\n", "  140001685: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_p19a_n1, g5c_p15a_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c G5c-P19A-1 missing clflush in hal_zero_and_clflush_raw]: NOT CAUGHT!".into());
        }
        // G5c-P15A-2: drop `explicit_zero_slice` from `SessionCtx::clear_cmd_buf`
        let g5c_p15a_n2 = g5c_p15a_good.replace("  140001800: e8 fb fd ff ff\tcall\t0x140001600\n", "  140001800: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_p15a_n2, g5c_p15a_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c G5c-P15A-2 DSE in SessionCtx::clear_cmd_buf]: NOT CAUGHT!".into());
        }
        // G5c-P15A-3: drop one `explicit_zero_slice` from `JitScratch::scrub_zero`
        let g5c_p15a_n3 = g5c_p15a_good.replace("  14000190a: e8 f1 fc ff ff\tcall\t0x140001600\n", "  14000190a: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_p15a_n3, g5c_p15a_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c G5c-P15A-3 DSE in JitScratch::scrub_zero]: NOT CAUGHT!".into());
        }
        // G5c-P15B-1: drop one `hal_explicit_zero` from `hal_derive_vault_key_argon2id`
        let g5c_p15b_n1 = g5c_p15a_good.replace("  140001a14: e8 e7 f5 ff ff\tcall\t0x140001000\n", "  140001a14: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_p15b_n1, g5c_p15a_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c G5c-P15B-1 DSE in hal_derive_vault_key_argon2id]: NOT CAUGHT!".into());
        }
        // G5c-P15B-2: drop `hal_scrub_stack_below` from `hal_derive_vault_key_argon2id`
        let g5c_p15b_n2 = g5c_p15a_good.replace("  140001a19: e8 e2 f6 ff ff\tcall\t0x140001100\n", "  140001a19: 90\tnop\n");
        if audit_efi_secret_hygiene_str(&g5c_p15b_n2, g5c_p15a_map, &[(0x1100, 3104)], vec![])?.violations.is_empty() {
            return Err("FAIL [Gate 5c G5c-P15B-2 missing stack scrub in hal_derive_vault_key_argon2id]: NOT CAUGHT!".into());
        }
        // Negative 6: Gate 2 `forget` / `ManuallyDrop` / `MaybeUninit` / `hal_sealed_token` bans MUST catch ALL!
        let empty_allow: BTreeSet<&str> = BTreeSet::new();
        for bad_f in [
            "fn f(x: u8) { core::mem::forget(x); }",
            "fn g(x: core::mem::ManuallyDrop<u8>) {}",
            "fn h(x: u8) { let _ = core::mem::MaybeUninit::new(x); }",
            "fn k() { let _ = InputOrigin::physical_ps2(); }",
            "fn m() { let _ = HardwareBarrierProof::from_verified_receipts(true,true,true,true,true,true); }",
            "fn n() { let _ = VSpaceFlushReceipt::mint_hw_vspace_receipt(0,0,1,true); }",
            "fn p() { let _ = SpecMitigationReceipt::mint_hw_spec_receipt(1,true,true,true); }",
            "fn q() { let _ = DisplayScrubReceipt::mint_hw_display_receipt(1,1,true); }",
            "fn r() { let _ = DmaQuietReceipt::mint_hw_dma_receipt(0,true); }",
            "fn s() { let _ = HidDrainReceipt::mint_hw_hid_receipt(0,true,true); }",
            "fn t() { let _ = DisplayLockReceipt::from_verified_display_barrier(1,true,true,true,true); }",
        ] {
            let (fv, _) = scan_trust_str("s18_gate2.rs", bad_f, true, true, &empty_allow);
            if fv.is_empty() {
                return Err(format!("FAIL [Gate 2 Step 18 plant `{bad_f}`]: NOT CAUGHT!"));
            }
        }

        // Phase 3 Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N7`, `G5c-N10`)!
        let z3_path = &lock.z3_exe()?.path;
        let mref_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       end_sentinel               0000000140001400 f\n",
        );
        let mref_clean_disasm = concat!(
            "  140001000: c3\tret\n",
            "  140001100: 56\tpush\trsi\n",
            "  140001101: 48 81 ec 30 0c 00 00\tsub\trsp, 0xc30\n",
            "  140001108: 48 8d 74 24 30\tlea\trsi, [rsp + 0x30]\n",
            "  14000110d: 48 89 74 24 20\tmov\tqword ptr [rsp + 0x20], rsi\n",
            "  140001112: 48 8b 4c 24 20\tmov\trcx, qword ptr [rsp + 0x20]\n",
            "  140001117: ba 00 0c 00 00\tmov\tedx, 0xc00\n",
            "  14000111c: e8 df fe ff ff\tcall\t0x140001000\n",
            "  140001121: 48 81 c4 30 0c 00 00\tadd\trsp, 0xc30\n",
            "  140001128: 5e\tpop\trsi\n",
            "  140001129: c3\tret\n",
            "  140001200: 48 8b 01\tmov\trax, qword ptr [rcx]\n",
            "  140001203: 48 33 02\txor\trax, qword ptr [rdx]\n",
            "  140001206: 4c 8b 41 08\tmov\tr8, qword ptr [rcx + 0x8]\n",
            "  14000120a: 4c 33 42 08\txor\tr8, qword ptr [rdx + 0x8]\n",
            "  14000120e: 4c 09 c0\tor\trax, r8\n",
            "  140001211: 4c 8b 41 10\tmov\tr8, qword ptr [rcx + 0x10]\n",
            "  140001215: 4c 33 42 10\txor\tr8, qword ptr [rdx + 0x10]\n",
            "  140001219: 4c 09 c0\tor\trax, r8\n",
            "  14000121c: 4c 8b 41 18\tmov\tr8, qword ptr [rcx + 0x18]\n",
            "  140001220: 4c 33 42 18\txor\tr8, qword ptr [rdx + 0x18]\n",
            "  140001224: 4c 09 c0\tor\trax, r8\n",
            "  140001227: 48 85 c0\ttest\trax, rax\n",
            "  14000122a: 0f 94 c0\tsete\tal\n",
            "  14000122d: c3\tret\n",
            "  140001300: 48 8b 01\tmov\trax, qword ptr [rcx]\n",
            "  140001303: 48 33 02\txor\trax, qword ptr [rdx]\n",
            "  140001306: 4c 8b 41 08\tmov\tr8, qword ptr [rcx + 0x8]\n",
            "  14000130a: 4c 33 42 08\txor\tr8, qword ptr [rdx + 0x8]\n",
            "  14000130e: 4c 09 c0\tor\trax, r8\n",
            "  140001311: 48 85 c0\ttest\trax, rax\n",
            "  140001314: 0f 94 c0\tsete\tal\n",
            "  140001317: c3\tret\n",
        );
        verify_micro_asmrefine_str(z3_path, mref_clean_disasm, mref_map, false)
            .map_err(|e| format!("FAIL [Micro-asmrefine clean control]: {e}"))?;
        // G5c-N7: 24-byte truncated `ct_eq_32` (ignores bytes 24..31) MUST be caught by Z3 (`sat`)!
        let mref_n7 = mref_clean_disasm.replace(
            "  140001224: 4c 09 c0\tor\trax, r8\n",
            "  140001224: 90\tnop\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n7, mref_map, false).is_ok() {
            return Err("FAIL [G5c-N7 Micro-asmrefine]: 24-byte truncated ct_eq_32 was NOT caught by Z3!".into());
        }
        // G5c-N10: `hal_scrub_stack_below` passing `edx = 0x400` (< 0xC00) despite 0xC30 frame MUST be caught by Z3 (`sat`)!
        let mref_n10 = mref_clean_disasm.replace(
            "  140001117: ba 00 0c 00 00\tmov\tedx, 0xc00\n",
            "  140001117: ba 00 04 00 00\tmov\tedx, 0x400\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n10, mref_map, false).is_ok() {
            return Err("FAIL [G5c-N10 Micro-asmrefine]: undersized 0x400 scrub length was NOT caught by Z3!".into());
        }
        // Phase 4 Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N11`, `G5c-N12`, `G5c-N13`)!
        let mref_p4_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       hal_scrub_all_secret_cells 0000000140001400 f\n",
            " 0001:00001500       _RNvNtCs0_10kernel_hal6paging19verify_tpm2_mmio_uc 0000000140001500 f\n",
            " 0001:00001600       _RNvNtCs0_10kernel_hal9prod_kpti20flip_prod_surface_ro 0000000140001600 f\n",
            " 0001:00001700       _RNvNtCs0_10kernel_hal9prod_kpti22audit_prod_domain_pml4 0000000140001700 f\n",
            " 0001:00001800       end_sentinel               0000000140001800 f\n",
        );
        let mref_p4_clean = format!(
            "{mref_clean_disasm}\
              140001400: 56\tpush\trsi\n\
              140001401: 48 83 ec 20\tsub\trsp, 0x20\n\
              140001405: 48 8d 35 f4 eb 0d 00\tlea\trsi, [rip + 0xdeb00] # 0x1400e0000\n\
              14000140c: ba 00 02 00 00\tmov\tedx, 0x200\n\
              140001411: 48 89 f1\tmov\trcx, rsi\n\
              140001414: e8 e7 fb ff ff\tcall\t0x140001000\n\
              140001419: 0f ae 3e\tclflush\tbyte ptr [rsi]\n\
              14000141c: 48 8d 46 40\tlea\trax, [rsi + 0x40]\n\
              140001420: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              140001423: 48 8d 46 80\tlea\trax, [rsi + 0x80]\n\
              140001427: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              14000142a: 48 8d 86 c0 00 00 00\tlea\trax, [rsi + 0xc0]\n\
              140001431: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              140001434: 48 8d 86 00 01 00 00\tlea\trax, [rsi + 0x100]\n\
              14000143b: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              14000143e: 48 8d 86 40 01 00 00\tlea\trax, [rsi + 0x140]\n\
              140001445: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              140001448: 48 8d 86 80 01 00 00\tlea\trax, [rsi + 0x180]\n\
              14000144f: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              140001452: 48 8d 86 c0 01 00 00\tlea\trax, [rsi + 0x1c0]\n\
              140001459: 0f ae 38\tclflush\tbyte ptr [rax]\n\
              14000145c: 0f ae f0\tmfence\n\
              14000145f: 48 83 c4 20\tadd\trsp, 0x20\n\
              140001463: 5e\tpop\trsi\n\
              140001464: c3\tret\n\
              140001500: 48 8b 05 00 00 00 00\tmov\trax, qword ptr [rip + 0x1000] # 0x140002507\n\
              140001507: a8 01\ttest\tal, 0x1\n\
              140001509: 74 50\tje\t0x14000155b\n\
              14000150b: 48 ba 00 f0 ff ff ff 0f 00 00\tmovabs\trdx, 0xffffffffff000\n\
              140001515: 48 21 d0\tand\trax, rdx\n\
              140001518: 48 8b 40 18\tmov\trax, qword ptr [rax + 0x18]\n\
              14000151c: 89 c1\tmov\tecx, eax\n\
              14000151e: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              140001524: 83 f9 01\tcmp\tecx, 0x1\n\
              140001527: 75 32\tjne\t0x14000155b\n\
              140001529: 48 21 d0\tand\trax, rdx\n\
              14000152c: 48 8b 80 b0 0f 00 00\tmov\trax, qword ptr [rax + 0xfb0]\n\
              140001533: 89 c1\tmov\tecx, eax\n\
              140001535: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              14000153b: 83 f9 01\tcmp\tecx, 0x1\n\
              14000153e: 75 1b\tjne\t0x14000155b\n\
              140001540: 48 b9 7b 00 d4 fe 00 00 00 80\tmovabs\trcx, -0x7fffffff012bff85\n\
              14000154a: 48 21 d0\tand\trax, rdx\n\
              14000154d: 48 8b 90 00 0a 00 00\tmov\trdx, qword ptr [rax + 0xa00]\n\
              14000154e: 48 39 ca\tcmp\trdx, rcx\n\
              14000154f: 75 0a\tjne\t0x14000155b\n\
              140001550: 48 8b 90 08 0a 00 00\tmov\trdx, qword ptr [rax + 0xa08]\n\
              140001551: 4c 8d 81 00 10 00 00\tlea\tr8, [rcx + 0x1000]\n\
              140001552: 4c 39 c2\tcmp\trdx, r8\n\
              140001553: 75 06\tjne\t0x14000155b\n\
              140001554: 48 8b 90 10 0a 00 00\tmov\trdx, qword ptr [rax + 0xa10]\n\
              140001555: 4c 8d 81 00 20 00 00\tlea\tr8, [rcx + 0x2000]\n\
              140001556: 4c 39 c2\tcmp\trdx, r8\n\
              140001557: 75 02\tjne\t0x14000155b\n\
              140001558: 48 8b 90 18 0a 00 00\tmov\trdx, qword ptr [rax + 0xa18]\n\
              140001559: 4c 8d 81 00 30 00 00\tlea\tr8, [rcx + 0x3000]\n\
              14000155a: 4c 39 c2\tcmp\trdx, r8\n\
              14000155b: 31 c0\txor\teax, eax\n\
              14000155c: c3\tret\n"
        );
        // Clean 5-page verify_tpm2_mmio_uc fixture (exact addresses for G5c-N11!)
        let mref_p4_ok = mref_p4_clean.replace(
            "14000155a: 4c 39 c2\tcmp\trdx, r8\n14000155b: 31 c0\txor\teax, eax\n14000155c: c3\tret\n",
            "14000155a: 4c 39 c2\tcmp\trdx, r8\n\
             14000155b: 75 10\tjne\t0x14000156b\n\
             14000155d: 48 8b 80 20 0a 00 00\tmov\trax, qword ptr [rax + 0xa20]\n\
             140001564: 48 81 c1 00 40 00 00\tadd\trcx, 0x4000\n\
             140001567: 48 39 c8\tcmp\trax, rcx\n\
             140001569: 0f 94 c0\tsete\tal\n\
             14000156a: c3\tret\n\
             14000156b: 31 c0\txor\teax, eax\n\
             14000156c: c3\tret\n",
        )
        .replace("0x14000155b", "0x14000156b");
        let mref_p4_full = format!(
            "{mref_p4_ok}\
              140001600: 48 83 ec 28\tsub\trsp, 0x28\n\
              140001604: 48 83 f9 0f\tcmp\trcx, 0xf\n\
              140001608: 77 40\tja\t0x14000164a\n\
              14000160a: 48 83 f9 05\tcmp\trcx, 0x5\n\
              14000160e: 74 3a\tje\t0x14000164a\n\
              140001610: 48 83 fa 05\tcmp\trdx, 0x5\n\
              140001614: 75 34\tjne\t0x14000164a\n\
              140001616: 48 89 ca\tmov\trdx, rcx\n\
              140001619: 48 c1 e2 0e\tshl\trdx, 0xe\n\
              14000161d: 48 8d 05 00 00 00 00\tlea\trax, [rip + 0xe9dc] # 0x140010000\n\
              140001624: 48 83 7c 02 10 00\tcmp\tqword ptr [rdx + rax + 0x10], 0x0\n\
              14000162a: 74 1e\tje\t0x14000164a\n\
              14000162c: 48 83 3d 00 00 00 00 00\tcmp\tqword ptr [rip + 0x1e9cc], 0x0 # 0x140020000\n\
              140001634: 74 14\tje\t0x14000164a\n\
              140001635: 4c 8d 05 00 00 00 00\tlea\tr8, [rip + 0x2e9ca] # 0x140030000\n\
              140001636: 49 01 d0\tadd\tr8, rdx\n\
              140001637: 49 81 c0 00 20 00 00\tadd\tr8, 0x2000\n\
              140001638: 48 01 d0\tadd\trax, rdx\n\
              140001639: 48 ba 25 00 00 00 00 00 00 80\tmovabs\trdx, -0x7fffffffffffffdb\n\
              14000163a: 49 09 d0\tor\tr8, rdx\n\
              14000163b: 4c 89 80 20 30 00 00\tmov\tqword ptr [rax + 0x3020], r8\n\
              14000163c: 4c 89 05 00 00 00 00\tmov\tqword ptr [rip + 0x3e9c3], r8 # 0x140040000\n\
              14000163d: 0f 20 d8\tmov\trax, cr3\n\
              14000163e: 0f 22 d8\tmov\tcr3, rax\n\
              14000163f: 31 d2\txor\tedx, edx\n\
              140001640: e8 bb 00 00 00\tcall\t0x140001700\n\
              140001641: 84 c0\ttest\tal, al\n\
              140001642: 74 06\tje\t0x14000164a\n\
              140001643: b9 05 00 00 00\tmov\tecx, 0x5\n\
              140001644: 31 d2\txor\tedx, edx\n\
              140001645: 48 83 c4 28\tadd\trsp, 0x28\n\
              140001646: e9 b5 00 00 00\tjmp\t0x140001700\n\
              14000164a: 31 c0\txor\teax, eax\n\
              14000164c: 48 83 c4 28\tadd\trsp, 0x28\n\
              14000164e: c3\tret\n\
              140001700: c3\tret\n"
        );
        verify_micro_asmrefine_str(z3_path, &mref_p4_full, mref_p4_map, false)
            .map_err(|e| format!("FAIL [Phase 4 Micro-asmrefine clean control]: {e}"))?;
        // G5c-N11: Tampering TPM2 UC PTE constant (`0x7B` -> `0x63` WB!) MUST be caught by Z3 (`sat`)!
        let mref_n11 = mref_p4_full.replace("-0x7fffffff012bff85", "-0x7fffffff012bff9d");
        if verify_micro_asmrefine_str(z3_path, &mref_n11, mref_p4_map, false).is_ok() {
            return Err("FAIL [G5c-N11 Micro-asmrefine]: WB-mapped TPM2 MMIO PTE was NOT caught by Z3!".into());
        }
        // G5c-N12: Tampering DisplayServer `flip_prod_surface_ro` PTE from `U_RO|NX` (`0x25`) to `U_RW|NX` (`0x27`) MUST be caught by Z3 (`sat`)!
        let mref_n12 = mref_p4_full.replace("-0x7fffffffffffffdb", "-0x7fffffffffffffd9");
        if verify_micro_asmrefine_str(z3_path, &mref_n12, mref_p4_map, false).is_ok() {
            return Err("FAIL [G5c-N12 Micro-asmrefine]: writable U_RW DisplayServer PTE was NOT caught by Z3!".into());
        }
        // G5c-N13: Dropping one `clflush` cache line in `hal_scrub_all_secret_cells` MUST be caught by Z3 (`sat`)!
        let mref_n13 = mref_p4_full.replace("140001459: 0f ae 38\tclflush\tbyte ptr [rax]\n", "140001459: 90\tnop\n");
        if verify_micro_asmrefine_str(z3_path, &mref_n13, mref_p4_map, false).is_ok() {
            return Err("FAIL [G5c-N13 Micro-asmrefine]: missing 8th clflush line was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N7/N10/N11/N12/N13] Z3 QF_BV proved clean controls unsat and rejected 24B truncation, 0x400 scrub, WB TPM2 PTE, U_RW DisplayServer PTE, & missing clflush (sat).");

        // Phase 5 Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N14`, `G5c-N15`, `G5c-N16`)!
        let mref_p5_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       _RNvNtCs0_10kernel_hal3cpu14verw_mds_clear 0000000140001400 f\n",
            " 0001:00001500       _RNvNtCs0_10kernel_hal9prod_kpti21reset_prod_xsave_area 0000000140001500 f\n",
            " 0001:00001600       _RNvNtCs0_10kernel_hal9prod_kpti22audit_prod_domain_pml4 0000000140001600 f\n",
            " 0001:00001900       _RNvNtCs0_10kernel_hal9prod_kpti25present_prod_rect_clipped 0000000140001900 f\n",
            " 0001:00001b00       _RNvNtCs0_10kernel_hal9prod_kpti27execute_prod_revoke_barrier 0000000140001b00 f\n",
            " 0001:00001f00       end_sentinel               0000000140001f00 f\n",
        );
        let mref_p5_full = format!(
            "{mref_clean_disasm}\
              140001400: c3\tret\n\
              140001500: 56\tpush\trsi\n\
              140001501: 57\tpush\trdi\n\
              140001502: 53\tpush\trbx\n\
              140001503: 48 83 ec 20\tsub\trsp, 0x20\n\
              140001507: 48 89 cf\tmov\trdi, rcx\n\
              14000150a: 48 c1 e7 0c\tshl\trdi, 0xc\n\
              14000150e: 48 8d 1d eb ea 13 00\tlea\trbx, [rip + 0x13eaeb] # 0x140140000\n\
              140001515: 48 8d 34 3b\tlea\trsi, [rbx + rdi]\n\
              140001519: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              14000151e: 48 89 f1\tmov\trcx, rsi\n\
              140001521: e8 da fa ff ff\tcall\t0x140001000\n\
              140001526: 66 c7 04 1f 7f 03\tmov\tword ptr [rdi + rbx], 0x37f\n\
              14000152c: c7 44 1f 18 c0 9f 00 00\tmov\tdword ptr [rdi + rbx + 0x18], 0x9fc0\n\
              140001534: 48 c7 84 1f 00 02 00 00 07 00 00 00\tmov\tqword ptr [rdi + rbx + 0x200], 0x7\n\
              140001540: 48 c7 84 1f 08 02 00 00 00 00 00 00\tmov\tqword ptr [rdi + rbx + 0x208], 0x0\n\
              14000154c: 31 c0\txor\teax, eax\n\
              14000154e: 48 8d 0d 00 10 00 00\tlea\trcx, [rip + 0x1000] # 0x140002555\n\
              140001555: 48 83 f8 19\tcmp\trax, 0x19\n\
              140001559: 77 09\tja\t0x140001564\n\
              14000155b: 48 63 14 81\tmovsxd\trdx, dword ptr [rcx + 4*rax]\n\
              14000155f: 48 01 ca\tadd\trdx, rcx\n\
              140001562: ff e2\tjmp\trdx\n\
              140001564: 48 3d 00 02 00 00\tcmp\trax, 0x200\n\
              14000156a: 75 04\tjne\t0x140001570\n\
              14000156c: b2 07\tmov\tdl, 0x7\n\
              14000156e: eb 12\tjmp\t0x140001582\n\
              140001570: 31 d2\txor\tedx, edx\n\
              140001572: b2 7f\tmov\tdl, 0x7f\n\
              140001574: b2 03\tmov\tdl, 0x3\n\
              140001576: b2 c0\tmov\tdl, -0x40\n\
              140001578: b2 9f\tmov\tdl, -0x61\n\
              140001582: 44 0f b6 04 06\tmovzx\tr8d, byte ptr [rsi + rax]\n\
              140001587: 41 38 d0\tcmp\tr8b, dl\n\
              14000158a: 75 0c\tjne\t0x140001598\n\
              14000158c: 48 3d 3f 03 00 00\tcmp\trax, 0x33f\n\
              140001592: 48 8d 40 01\tlea\trax, [rax + 0x1]\n\
              140001596: 75 bd\tjne\t0x140001555\n\
              140001598: 41 38 d0\tcmp\tr8b, dl\n\
              14000159b: 0f 94 c0\tsete\tal\n\
              14000159e: 48 83 c4 20\tadd\trsp, 0x20\n\
              1400015a2: 5b\tpop\trbx\n\
              1400015a3: 5f\tpop\trdi\n\
              1400015a4: 5e\tpop\trsi\n\
              1400015a5: c3\tret\n\
              140001600: 56\tpush\trsi\n\
              140001601: 57\tpush\trdi\n\
              140001602: 53\tpush\trbx\n\
              140001603: 48 83 f9 0f\tcmp\trcx, 0xf\n\
              140001607: 77 1f\tja\t0x14000162c\n\
              140001609: 49 81 fa fc 01 00 00\tcmp\tr10, 0x1fc\n\
              140001610: 48 81 f9 ff 01 00 00\tcmp\trcx, 0x1ff\n\
              140001617: 49 8d 90 27 10 00 00\tlea\trdx, [r8 + 0x1027]\n\
              14000161e: 4c 8d 52 27\tlea\tr10, [rdx + 0x27]\n\
              140001622: 4d 8d 88 27 30 00 00\tlea\tr9, [r8 + 0x3027]\n\
              140001629: eb 07\tjmp\t0x140001632\n\
              14000162c: 31 c0\txor\teax, eax\n\
              14000162e: 5b\tpop\trbx\n\
              14000162f: 5f\tpop\trdi\n\
              140001630: 5e\tpop\trsi\n\
              140001631: c3\tret\n\
              140001632: 48 c7 c2 02 fe ff ff\tmov\trdx, -0x1fe\n\
              140001639: 48 ba 00 f0 ff ff ff ff 0f 00\tmovabs\trdx, 0xffffffffff000\n\
              140001643: 4c 8d 0d b6 b9 0f 00\tlea\tr9, [rip + 0xfb9b6] # 0x1400fd000\n\
              14000164a: 48 81 c1 00 40 00 00\tadd\trcx, 0x4000\n\
              140001651: 48 8d 35 a8 b9 13 00\tlea\trsi, [rip + 0x13b9a8] # 0x14013d000\n\
              140001658: eb 24\tjmp\t0x1400016a0\n\
              14000167c: 84 db\ttest\tbl, bl\n\
              14000167e: 0f 84 a8 ff ff ff\tje\t0x14000162c\n\
              140001690: 49 ff c3\tinc\tr11\n\
              140001693: 49 81 fb 00 02 00 00\tcmp\tr11, 0x200\n\
              14000169a: 0f 84 8e 00 00 00\tje\t0x14000172e\n\
              1400016a0: 4b 8b 3c d8\tmov\trdi, qword ptr [r8 + 8*r11]\n\
              1400016a4: 40 f6 c7 01\ttest\tdil, 0x1\n\
              1400016a8: 74 e6\tje\t0x140001690\n\
              1400016aa: 89 f8\tmov\teax, edi\n\
              1400016ac: 25 84 00 00 00\tand\teax, 0x84\n\
              1400016b1: 83 f8 04\tcmp\teax, 0x4\n\
              1400016b4: 0f 85 72 ff ff ff\tjne\t0x14000162c\n\
              1400016ba: 40 f6 c7 02\ttest\tdil, 0x2\n\
              1400016be: 75 45\tjne\t0x140001705\n\
              1400016c0: 48 89 f8\tmov\trax, rdi\n\
              1400016c3: 48 21 d0\tand\trax, rdx\n\
              1400016c6: 4c 39 d0\tcmp\trax, r10\n\
              1400016c9: 40 0f 93 c5\tsetae\tbpl\n\
              1400016cd: 48 39 c8\tcmp\trax, rcx\n\
              1400016d0: 0f 92 c3\tsetb\tbl\n\
              1400016d3: 40 20 eb\tand\tbl, bpl\n\
              1400016d6: 48 85 ff\ttest\trdi, rdi\n\
              1400016d9: 79 a1\tjns\t0x14000167c\n\
              1400016db: 4c 39 c8\tcmp\trax, r9\n\
              1400016de: 72 9c\tjb\t0x14000167c\n\
              1400016e0: 48 39 f0\tcmp\trax, rsi\n\
              1400016e3: 73 97\tjae\t0x14000167c\n\
              1400016e5: 4c 29 c8\tsub\trax, r9\n\
              1400016e8: 48 3d ff 7f 00 00\tcmp\trax, 0x7fff\n\
              1400016ee: 76 8c\tjbe\t0x14000167c\n\
              1400016f0: 25 00 30 00 00\tand\teax, 0x3000\n\
              1400016f5: 3d 00 20 00 00\tcmp\teax, 0x2000\n\
              1400016fa: 0f 94 c0\tsete\tal\n\
              1400016fd: 08 c3\tor\tbl, al\n\
              1400016ff: 75 8f\tjne\t0x140001690\n\
              140001701: e9 26 ff ff ff\tjmp\t0x14000162c\n\
              140001705: 48 85 ff\ttest\trdi, rdi\n\
              140001708: 0f 89 1e ff ff ff\tjns\t0x14000162c\n\
              14000170e: 48 21 d7\tand\trdi, rdx\n\
              140001711: 31 c0\txor\teax, eax\n\
              140001713: 4c 39 d7\tcmp\trdi, r10\n\
              140001716: 0f 82 12 ff ff ff\tjb\t0x14000162e\n\
              14000171c: 48 39 cf\tcmp\trdi, rcx\n\
              14000171f: 0f 82 6b ff ff ff\tjb\t0x140001690\n\
              140001725: e9 04 ff ff ff\tjmp\t0x14000162e\n\
              14000172e: b0 01\tmov\tal, 0x1\n\
              140001730: e9 f9 fe ff ff\tjmp\t0x14000162e\n\
              140001900: 56\tpush\trsi\n\
              140001901: 48 83 ec 28\tsub\trsp, 0x28\n\
              140001905: 48 83 f9 0f\tcmp\trcx, 0xf\n\
              140001909: 77 07\tja\t0x140001912\n\
              14000190b: 41 83 78 1c 01\tcmp\tdword ptr [r8 + 0x1c], 0x1\n\
              140001910: 76 0c\tjbe\t0x14000191e\n\
              140001912: 31 c0\txor\teax, eax\n\
              140001914: 48 83 c4 28\tadd\trsp, 0x28\n\
              140001918: 5e\tpop\trsi\n\
              140001919: c3\tret\n\
              14000191e: 41 8b 78 10\tmov\tedi, dword ptr [r8 + 0x10]\n\
              140001922: 45 8b 48 18\tmov\tr9d, dword ptr [r8 + 0x18]\n\
              140001926: 31 c0\txor\teax, eax\n\
              140001928: 41 39 f9\tcmp\tr9d, edi\n\
              14000192b: 72 e7\tjb\t0x140001914\n\
              14000192d: 44 8d 97 ff bf ff ff\tlea\tr10d, [rdi - 0x4001]\n\
              140001934: 41 81 fa ff c0 ff ff\tcmp\tr10d, 0xffffc0ff\n\
              14000193b: 72 d7\tjb\t0x140001914\n\
              14000193d: 41 8b 58 14\tmov\tebx, dword ptr [r8 + 0x14]\n\
              140001941: 44 8d 93 ff bf ff ff\tlea\tr10d, [rbx - 0x4001]\n\
              140001948: 41 81 fa 9f c0 ff ff\tcmp\tr10d, 0xffffc09f\n\
              14000194f: 72 c3\tjb\t0x140001914\n\
              140001951: 4d 8b 10\tmov\tr10, qword ptr [r8]\n\
              140001954: 4d 85 d2\ttest\tr10, r10\n\
              140001957: 0f 94 c0\tsete\tal\n\
              14000195a: 41 f6 c2 07\ttest\tr10b, 0x7\n\
              14000195e: 41 0f 95 c3\tsetne\tr11b\n\
              140001962: 41 08 c3\tor\tr11b, al\n\
              140001965: 75 ab\tjne\t0x140001912\n\
              140001967: 49 8b 40 08\tmov\trax, qword ptr [r8 + 0x8]\n\
              14000196b: 4d 89 d0\tmov\tr8, r10\n\
              14000196e: 49 01 c0\tadd\tr8, rax\n\
              140001971: 72 9f\tjb\t0x140001912\n\
              140001973: 49 89 d8\tmov\tr8, rbx\n\
              140001976: 4d 0f af c1\timul\tr8, r9\n\
              14000197a: 49 c1 e0 02\tshl\tr8, 0x2\n\
              14000197e: 49 39 c0\tcmp\tr8, rax\n\
              140001980: 77 8f\tja\t0x140001912\n\
              140001981: 49 81 f8 00 00 00 10\tcmp\tr8, 0x10000000\n\
              140001982: 77 8f\tja\t0x140001912\n\
              140001983: 44 8b 42 04\tmov\tr8d, dword ptr [rdx + 0x4]\n\
              140001987: 49 83 f8 24\tcmp\tr8, 0x24\n\
              14000198b: 72 85\tjb\t0x140001912\n\
              14000198d: 44 8b 5a 08\tmov\tr11d, dword ptr [rdx + 0x8]\n\
              140001991: 4d 85 db\ttest\tr11, r11\n\
              140001994: 0f 84 78 ff ff ff\tje\t0x140001912\n\
              14000199a: 8b 72 0c\tmov\tesi, dword ptr [rdx + 0xc]\n\
              14000199d: 48 85 f6\ttest\trsi, rsi\n\
              1400019a0: 0f 84 6c ff ff ff\tje\t0x140001912\n\
              1400019a6: 8b 02\tmov\teax, dword ptr [rdx]\n\
              1400019a8: 4a 8d 14 18\tlea\trdx, [rax + r11]\n\
              1400019ac: 48 39 fa\tcmp\trdx, rdi\n\
              1400019af: 0f 87 5d ff ff ff\tja\t0x140001912\n\
              1400019b5: 4a 8d 14 06\tlea\trdx, [rsi + r8]\n\
              1400019b9: 48 39 da\tcmp\trdx, rbx\n\
              1400019bc: 0f 87 50 ff ff ff\tja\t0x140001912\n\
              1400019c2: 48 c1 e1 0e\tshl\trcx, 0xe\n\
              1400019c6: 49 0f af d1\timul\trdx, r9\n\
              1400019ca: 4e 8d 3c 8d 00 00 00 00\tlea\tr15, [4*r9]\n\
              1400019d2: 0f ae f8\tsfence\n\
              1400019d5: b0 01\tmov\tal, 0x1\n\
              1400019d7: e9 38 ff ff ff\tjmp\t0x140001914\n\
              140001b00: 56\tpush\trsi\n\
              140001b01: 48 83 ec 38\tsub\trsp, 0x38\n\
              140001b05: 48 89 ce\tmov\trsi, rcx\n\
              140001b08: 40 b5 02\tmov\tbpl, 0x2\n\
              140001b0b: 48 83 fa 0f\tcmp\trdx, 0xf\n\
              140001b0f: 0f 87 d0 00 00 00\tja\t0x140001be5\n\
              140001b15: 48 89 d7\tmov\trdi, rdx\n\
              140001b18: 48 89 d3\tmov\trbx, rdx\n\
              140001b1b: 48 c1 e3 0e\tshl\trbx, 0xe\n\
              140001b1f: 48 8d 05 00 00 00 00\tlea\trax, [rip + 0xb0000] # 0x1400b1b26\n\
              140001b26: 48 c7 44 03 10 00 00 00 00\tmov\tqword ptr [rbx + rax + 0x10], 0x0\n\
              140001b2f: 48 81 f9 00 02 00 00\tcmp\trcx, 0x200\n\
              140001b36: 4c 8d 25 c3 b4 0f 00\tlea\tr12, [rip + 0xfb4c3] # 0x1400fd000\n\
              140001b3d: 49 8d 0c 1c\tlea\trcx, [r12 + rbx]\n\
              140001b41: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              140001b46: e8 b5 f4 ff ff\tcall\t0x140001000\n\
              140001b4b: 4a 8d 0c 23\tlea\trcx, [rbx + r12]\n\
              140001b4f: 48 81 c1 00 10 00 00\tadd\trcx, 0x1000\n\
              140001b56: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              140001b5b: e8 a0 f4 ff ff\tcall\t0x140001000\n\
              140001b60: 4a 8d 0c 23\tlea\trcx, [rbx + r12]\n\
              140001b64: 48 81 c1 00 20 00 00\tadd\trcx, 0x2000\n\
              140001b6b: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              140001b70: e8 8b f4 ff ff\tcall\t0x140001000\n\
              140001b75: 4a 8d 0c 23\tlea\trcx, [rbx + r12]\n\
              140001b79: 48 81 c1 00 30 00 00\tadd\trcx, 0x3000\n\
              140001b80: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              140001b85: e8 76 f4 ff ff\tcall\t0x140001000\n\
              140001b8a: 0f 20 d8\tmov\trax, cr3\n\
              140001b8d: 0f 22 d8\tmov\tcr3, rax\n\
              140001b90: 48 89 f9\tmov\trcx, rdi\n\
              140001b93: b2 01\tmov\tdl, 0x1\n\
              140001b95: e8 66 fa ff ff\tcall\t0x140001600\n\
              140001b9a: 48 89 f9\tmov\trcx, rdi\n\
              140001b9d: e8 5e f9 ff ff\tcall\t0x140001500\n\
              140001ba2: b9 49 00 00 00\tmov\tecx, 0x49\n\
              140001ba7: b8 01 00 00 00\tmov\teax, 0x1\n\
              140001bac: 31 d2\txor\tedx, edx\n\
              140001bae: 0f 30\twrmsr\n\
              140001bb0: e8 4b f8 ff ff\tcall\t0x140001400\n\
              140001bb5: 0f ae f0\tmfence\n\
              140001bb8: 22 5c 24 2b\tand\tbl, byte ptr [rsp + 0x2b]\n\
              140001bbc: 48 85 c9\ttest\trcx, rcx\n\
              140001bbf: 41 0f 95 c0\tsetne\tr8b\n\
              140001bc3: 41 20 d8\tand\tr8b, bl\n\
              140001bc6: 41 80 f8 01\tcmp\tr8b, 0x1\n\
              140001bca: 75 19\tjne\t0x140001be5\n\
              140001bcc: 49 39 ca\tcmp\tr10, rcx\n\
              140001bcf: 0f 92 c1\tsetb\tcl\n\
              140001bd2: 34 01\txor\tal, 0x1\n\
              140001bd4: 08 c8\tor\tal, cl\n\
              140001bd6: 75 0d\tjne\t0x140001be5\n\
              140001bd8: 84 d2\ttest\tdl, dl\n\
              140001bda: 75 09\tjne\t0x140001be5\n\
              140001bdc: 41 0f b6 c3\tmovzx\teax, r11b\n\
              140001be0: 31 ed\txor\tebp, ebp\n\
              140001be2: 0f 45 e8\tcmovne\tebp, eax\n\
              140001be5: 40 88 6e 09\tmov\tbyte ptr [rsi + 0x9], bpl\n\
              140001be9: 0f ae f8\tsfence\n\
              140001bec: 48 83 c4 38\tadd\trsp, 0x38\n\
              140001bf0: 5e\tpop\trsi\n\
              140001bf1: c3\tret\n"
        );
        let p5_rep = verify_micro_asmrefine_str(z3_path, &mref_p5_full, mref_p5_map, false)
            .map_err(|e| format!("FAIL [Phase 5 Micro-asmrefine clean control]: {e}"))?;
        if !(p5_rep.reset_xsave_proved
            && p5_rep.audit_pml4_proved
            && p5_rep.present_clip_proved
            && p5_rep.revoke_barrier_proved)
        {
            return Err(format!("FAIL [Phase 5 Micro-asmrefine clean flags]: {p5_rep:?}"));
        }
        // G5c-N14: Dropping `W^X` `jns` check in `audit_prod_domain_pml4` MUST be caught by Z3 (`sat`)!
        let mref_n14 = mref_p5_full.replace(
            "140001708: 0f 89 1e ff ff ff\tjns\t0x14000162c\n",
            "140001708: 90\tnop\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n14, mref_p5_map, false).is_ok() {
            return Err("FAIL [G5c-N14 Micro-asmrefine]: dropped W^X jns check in audit_prod_domain_pml4 was NOT caught by Z3!".into());
        }
        // G5c-N14b: Weakening `pool_off > 0x7fff` -> `0x3fff` (exposing Dom 1 Factotum to U_RO!) MUST be caught by Z3 (`sat`)!
        let mref_n14b = mref_p5_full.replace(
            "1400016e8: 48 3d ff 7f 00 00\tcmp\trax, 0x7fff\n",
            "1400016e8: 48 3d ff 3f 00 00\tcmp\trax, 0x3fff\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n14b, mref_p5_map, false).is_ok() {
            return Err("FAIL [G5c-N14b Micro-asmrefine]: Dom 1 Factotum U_RO alias relaxation was NOT caught by Z3!".into());
        }
        // G5c-N15: Weakening TrustedBar `y >= 36` (`0x24`) to `y >= 35` (`0x23`) in `present_prod_rect_clipped` MUST be caught by Z3 (`sat`)!
        let mref_n15 = mref_p5_full.replace(
            "140001987: 49 83 f8 24\tcmp\tr8, 0x24\n",
            "140001987: 49 83 f8 23\tcmp\tr8, 0x23\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n15, mref_p5_map, false).is_ok() {
            return Err("FAIL [G5c-N15 Micro-asmrefine]: TrustedBar y>=35 tamper in present_prod_rect_clipped was NOT caught by Z3!".into());
        }
        // G5c-N16: Dropping `mov cr3, rax` TLB shootdown in `execute_prod_revoke_barrier` MUST be caught!
        let mref_n16 = mref_p5_full.replace(
            "140001b8d: 0f 22 d8\tmov\tcr3, rax\n",
            "140001b8d: 90\tnop\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n16, mref_p5_map, false).is_ok() {
            return Err("FAIL [G5c-N16 Micro-asmrefine]: dropped CR3 TLB flush in execute_prod_revoke_barrier was NOT caught!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N14/N15/N16] Z3 QF_BV proved Phase 5 controls unsat and rejected dropped W^X jns, TrustedBar y>=35 tamper, & missing CR3 TLB flush.");

        // Phase 6 Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N17`, `G5c-N18`, `G5c-N19`, `G5c-N20`)!
        let mref_p6_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       _RNvNtCs0_10kernel_hal3cpu14verw_mds_clear 0000000140001400 f\n",
            " 0001:00001420       _RNvCs0_6sha25612sha256_bytes 0000000140001420 f\n",
            " 0001:00001440       _RNvNtCs0_10kernel_hal3cpu10fatal_halt 0000000140001440 f\n",
            " 0001:00001460       memset                     0000000140001460 f\n",
            " 0001:00001480       _RNvNtCs0_10kernel_hal6secret24hal_zero_and_clflush_raw 0000000140001480 f\n",
            " 0001:000014a0       _RNvNtCs0_10kernel_hal3cpu13clflush_slice 00000001400014a0 f\n",
            " 0001:00001500       _RNvNtCs0_10kernel_hal9prod_kpti21reset_prod_xsave_area 0000000140001500 f\n",
            " 0001:00001600       _RNvNtCs0_10kernel_hal9prod_kpti22audit_prod_domain_pml4 0000000140001600 f\n",
            " 0001:00001900       _RNvNtCs0_10kernel_hal9prod_kpti25present_prod_rect_clipped 0000000140001900 f\n",
            " 0001:00001b00       _RNvNtCs0_10kernel_hal9prod_kpti27execute_prod_revoke_barrier 0000000140001b00 f\n",
            " 0001:00001c00       _RNvNtCs0_10kernel_hal9prod_kpti33execute_prod_super_l_lock_barrier 0000000140001c00 f\n",
            " 0001:00001e00       hal_verify_passphrase_ct   0000000140001e00 f\n",
            " 0001:00002000       _RNvNtCs0_10kernel_hal3cpu22apply_t8_and_spec_ctrl 0000000140002000 f\n",
            " 0001:00002200       _RNvNtCs0_10kernel_hal9prod_kpti17stage_prod_domain 0000000140002200 f\n",
            " 0001:00002500       end_sentinel               0000000140002500 f\n",
        );
        let mref_p6_full = format!(
            "{mref_p5_full}\
              140001420: c3\tret\n\
              140001440: 0f 0b\tud2\n\
              140001460: c3\tret\n\
              140001480: c3\tret\n\
              1400014a0: c3\tret\n\
              140001c00: c6 41 0b 02\tmov\tbyte ptr [rcx + 0xb], 0x2\n\
              140001c04: 48 c7 44 18 10 00 00 00 00\tmov\tqword ptr [rax + rbx + 0x10], 0x0\n\
              140001c10: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              140001c15: e8 00 00 00 00\tcall\t0x140001000\n\
              140001c20: ba 00 40 00 00\tmov\tedx, 0x4000\n\
              140001c25: e8 00 00 00 00\tcall\t0x140001480\n\
              140001c30: e8 00 00 00 00\tcall\t0x140001500\n\
              140001c38: ba 00 10 00 00\tmov\tedx, 0x1000\n\
              140001c3d: e8 00 00 00 00\tcall\t0x1400014a0\n\
              140001c45: 48 83 f8 10\tcmp\trax, 0x10\n\
              140001d7e: 0f 20 d8\tmov\trax, cr3\n\
              140001d81: 0f 22 d8\tmov\tcr3, rax\n\
              140001d84: b9 49 00 00 00\tmov\tecx, 0x49\n\
              140001d89: b8 01 00 00 00\tmov\teax, 0x1\n\
              140001d8e: 31 d2\txor\tedx, edx\n\
              140001d90: 0f 30\twrmsr\n\
              140001d92: e8 00 00 00 00\tcall\t0x140001400\n\
              140001d97: 0f ae f0\tmfence\n\
              140001d9a: 48 8d 14 ff\tlea\trdx, [rdi + 8*rdi]\n\
              140001d9e: 48 c1 e2 04\tshl\trdx, 0x4\n\
              140001da2: 49 c1 e1 02\tshl\tr9, 0x2\n\
              140001da6: 41 ba 24 00 00 00\tmov\tr10d, 0x24\n\
              140001dac: 0f ae f8\tsfence\n\
              140001daf: b2 01\tmov\tdl, 0x1\n\
              140001db6: e8 00 00 00 00\tcall\t0x140001600\n\
              140001dc0: 48 83 fe 10\tcmp\trsi, 0x10\n\
              140001ddf: 48 85 c0\ttest\trax, rax\n\
              140001de2: c7 41 08 01 01 01 01\tmov\tdword ptr [rcx + 0x8], 0x1010101\n\
              140001de9: c3\tret\n\
              140001e00: 48 83 f9 04\tcmp\trcx, 0x4\n\
              140001e04: 48 83 fa 41\tcmp\trdx, 0x41\n\
              140001e08: e8 00 00 00 00\tcall\t0x140001100\n\
              140001e0d: 44 0f 43 c9\tcmovae\tr9d, ecx\n\
              140001e11: 44 0f 43 c9\tcmovae\tr9d, ecx\n\
              140001e15: 44 0f 43 c9\tcmovae\tr9d, ecx\n\
              140001e19: 44 0f 43 c9\tcmovae\tr9d, ecx\n\
              140001e1d: 49 83 f8 40\tcmp\tr8, 0x40\n\
              140001e21: e8 00 00 00 00\tcall\t0x140001420\n\
              140001e26: e8 00 00 00 00\tcall\t0x140001420\n\
              140001e2b: 81 fd 00 10 00 00\tcmp\tebp, 0x1000\n\
              140001e31: 48 8d 7c 24 48\tlea\trdi, [rsp + 0x48]\n\
              140001e36: e8 00 00 00 00\tcall\t0x140001200\n\
              140001e3b: 48 8d 4c 24 68\tlea\trcx, [rsp + 0x68]\n\
              140001e40: ba 80 00 00 00\tmov\tedx, 0x80\n\
              140001e45: e8 00 00 00 00\tcall\t0x140001000\n\
              140001e4a: 48 8d 8c 24 e8 00 00 00\tlea\trcx, [rsp + 0xe8]\n\
              140001e52: ba 40 00 00 00\tmov\tedx, 0x40\n\
              140001e57: e8 00 00 00 00\tcall\t0x140001000\n\
              140001e5c: 48 8d 4c 24 28\tlea\trcx, [rsp + 0x28]\n\
              140001e61: ba 20 00 00 00\tmov\tedx, 0x20\n\
              140001e66: e8 00 00 00 00\tcall\t0x140001000\n\
              140001e6b: ba 20 00 00 00\tmov\tedx, 0x20\n\
              140001e70: 48 89 f9\tmov\trcx, rdi\n\
              140001e73: e8 00 00 00 00\tcall\t0x140001000\n\
              140001e78: e8 00 00 00 00\tcall\t0x140001100\n\
              140001e7d: c3\tret\n\
              140002000: 49 81 e4 d1 ff fe 9f\tand\tr12, -0x6001002f\n\
              140002007: 49 81 cc 2e 00 01 00\tor\tr12, 0x1002e\n\
              14000200e: 41 c1 e6 14\tshl\tr14d, 0x14\n\
              140002012: c1 e3 15\tshl\tebx, 0x15\n\
              140002015: c1 e7 0b\tshl\tedi, 0xb\n\
              140002018: 49 bf 5b 80 48 fe fe ff ff ff\tmovabs\tr15, -0x101b77fa5\n\
              140002022: 4c 21 fe\tand\trsi, r15\n\
              140002025: 48 83 c3 24\tadd\trbx, 0x24\n\
              140002029: 25 fe f7 ff ff\tand\teax, 0xfffff7fe\n\
              14000202e: 49 81 c6 00 08 00 00\tadd\tr14, 0x800\n\
              140002035: 41 0f 22 c4\tmov\tcr0, r12\n\
              140002039: 0f 22 e3\tmov\tcr4, rbx\n\
              14000203c: b9 80 00 00 c0\tmov\tecx, 0xc0000080\n\
              140002041: 0f 30\twrmsr\n\
              140002043: 0f 20 c7\tmov\trdi, cr0\n\
              140002046: 0f 20 e6\tmov\trsi, cr4\n\
              140002049: 0f 32\trdmsr\n\
              14000204b: b9 74 01 00 00\tmov\tecx, 0x174\n\
              140002050: 31 c0\txor\teax, eax\n\
              140002052: 31 d2\txor\tedx, edx\n\
              140002054: 0f 30\twrmsr\n\
              140002056: b9 75 01 00 00\tmov\tecx, 0x175\n\
              14000205b: 0f 30\twrmsr\n\
              14000205d: b9 76 01 00 00\tmov\tecx, 0x176\n\
              140002062: 0f 30\twrmsr\n\
              140002064: b9 81 00 00 c0\tmov\tecx, 0xc0000081\n\
              140002069: 0f 30\twrmsr\n\
              14000206b: b9 82 00 00 c0\tmov\tecx, 0xc0000082\n\
              140002070: 0f 30\twrmsr\n\
              140002072: b9 83 00 00 c0\tmov\tecx, 0xc0000083\n\
              140002077: 0f 30\twrmsr\n\
              140002079: b9 84 00 00 c0\tmov\tecx, 0xc0000084\n\
              14000207e: 0f 30\twrmsr\n\
              140002080: 48 ff c6\tinc\trsi\n\
              140002083: b9 48 00 00 00\tmov\tecx, 0x48\n\
              140002088: 0f 30\twrmsr\n\
              14000208a: 0f 32\trdmsr\n\
              14000208c: b9 49 00 00 00\tmov\tecx, 0x49\n\
              140002091: b8 01 00 00 00\tmov\teax, 0x1\n\
              140002096: 31 d2\txor\tedx, edx\n\
              140002098: 0f 30\twrmsr\n\
              14000209a: c3\tret\n\
              140002200: 48 83 fa 10\tcmp\trdx, 0x10\n\
              140002204: 49 8d 89 ff ef ff ff\tlea\trcx, [r9 - 0x1001]\n\
              14000220b: 48 81 f9 00 f0 ff ff\tcmp\trcx, -0x1000\n\
              140002212: 41 b8 00 10 00 00\tmov\tr8d, 0x1000\n\
              140002218: b2 cc\tmov\tdl, -0x34\n\
              14000221a: e8 00 00 00 00\tcall\t0x140001460\n\
              14000221f: 41 b8 00 30 00 00\tmov\tr8d, 0x3000\n\
              140002225: 31 d2\txor\tedx, edx\n\
              140002227: e8 00 00 00 00\tcall\t0x140001460\n\
              14000222c: 41 b8 00 30 00 00\tmov\tr8d, 0x3000\n\
              140002232: 31 d2\txor\tedx, edx\n\
              140002234: e8 00 00 00 00\tcall\t0x140001460\n\
              140002239: 48 b8 67 00 00 00 00 00 00 80\tmovabs\trax, -0x7fffffffffffff99\n\
              140002243: 48 8d 53 25\tlea\trdx, [rbx + 0x25]\n\
              140002247: 49 89 95 00 30 00 00\tmov\tqword ptr [r13 + 0x3000], rdx\n\
              14000224e: 4d 89 bd 10 30 00 00\tmov\tqword ptr [r13 + 0x3010], r15\n\
              140002255: 49 89 bd 20 30 00 00\tmov\tqword ptr [r13 + 0x3020], rdi\n\
              14000225c: 49 89 9d 30 30 00 00\tmov\tqword ptr [r13 + 0x3030], rbx\n\
              140002263: 48 83 c8 27\tor\trax, 0x27\n\
              140002267: 48 83 c9 27\tor\trcx, 0x27\n\
              14000226b: 49 83 ce 27\tor\tr14, 0x27\n\
              14000226f: 4d 89 75 10\tmov\tqword ptr [r13 + 0x10], r14\n\
              140002273: e8 00 00 00 00\tcall\t0x140001500\n\
              140002278: 31 d2\txor\tedx, edx\n\
              14000227a: e8 00 00 00 00\tcall\t0x140001600\n\
              14000227f: bd 01 00 00 00\tmov\tebp, 0x1\n\
              140002284: c3\tret\n"
        );
        let p6_rep = verify_micro_asmrefine_str(z3_path, &mref_p6_full, mref_p6_map, false)
            .map_err(|e| format!("FAIL [Phase 6 Micro-asmrefine clean control]: {e}"))?;
        if !(p6_rep.super_l_barrier_proved
            && p6_rep.verify_passphrase_proved
            && p6_rep.apply_t8_proved
            && p6_rep.stage_domain_proved)
        {
            return Err(format!("FAIL [Phase 6 Micro-asmrefine clean flags]: {p6_rep:?}"));
        }
        // G5c-N17: Tampering Super+L GOP wipe start row `y0 = 0x24` (36) -> `0x0` (wiping TrustedBar!) MUST be caught by Z3 (`sat`)!
        let mref_n17 = mref_p6_full.replace(
            "140001da6: 41 ba 24 00 00 00\tmov\tr10d, 0x24\n",
            "140001da6: 41 ba 00 00 00 00\tmov\tr10d, 0x0\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n17, mref_p6_map, false).is_ok() {
            return Err("FAIL [G5c-N17 Micro-asmrefine]: Super+L TrustedBar wipe y0=0 was NOT caught by Z3!".into());
        }
        // G5c-N17b: Shrinking Super+L domain teardown loop `0x10` (16) -> `0x4` (leaving Dom 4..15 live!) MUST be caught by Z3 (`sat`)!
        let mref_n17b = mref_p6_full.replace(
            "140001c45: 48 83 f8 10\tcmp\trax, 0x10\n",
            "140001c45: 48 83 f8 04\tcmp\trax, 0x4\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n17b, mref_p6_map, false).is_ok() {
            return Err("FAIL [G5c-N17b Micro-asmrefine]: Super+L 4-domain partial teardown was NOT caught by Z3!".into());
        }
        // G5c-N18: Shrinking `padded` secret buffer scrub `0x80` -> `0x40` in `hal_verify_passphrase_ct` MUST be caught by Z3 (`sat`)!
        let mref_n18 = mref_p6_full.replace(
            "140001e40: ba 80 00 00 00\tmov\tedx, 0x80\n",
            "140001e40: ba 40 00 00 00\tmov\tedx, 0x40\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n18, mref_p6_map, false).is_ok() {
            return Err("FAIL [G5c-N18 Micro-asmrefine]: incomplete 64B passphrase scrub was NOT caught by Z3!".into());
        }
        // G5c-N19: Re-enabling `EFER.SCE` (`0x800` -> `0x801`) in `apply_t8_and_spec_ctrl` MUST be caught by Z3 (`sat`)!
        let mref_n19 = mref_p6_full.replace(
            "14000202e: 49 81 c6 00 08 00 00\tadd\tr14, 0x800\n",
            "14000202e: 49 81 c6 01 08 00 00\tadd\tr14, 0x801\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n19, mref_p6_map, false).is_ok() {
            return Err("FAIL [G5c-N19 Micro-asmrefine]: EFER.SCE=1 re-enable in apply_t8_and_spec_ctrl was NOT caught by Z3!".into());
        }
        // G5c-N20: Making Ring-3 domain code page `U_RWX` (`+0x25` -> `+0x27`) in `stage_prod_domain` MUST be caught by Z3 (`sat`)!
        let mref_n20 = mref_p6_full.replace(
            "140002243: 48 8d 53 25\tlea\trdx, [rbx + 0x25]\n",
            "140002243: 48 8d 53 27\tlea\trdx, [rbx + 0x27]\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n20, mref_p6_map, false).is_ok() {
            return Err("FAIL [G5c-N20 Micro-asmrefine]: writable+executable U_RWX code PTE in stage_prod_domain was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N17/N18/N19/N20] Z3 QF_BV proved Phase 6 controls unsat and rejected Super+L y0=0 bar wipe, 64B secret scrub gap, EFER.SCE=1, & U_RWX code PTE.");

        // Phase 11B Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N21`, `G5c-N22`, `G5c-N23`, `G5c-N24`)!
        let mref_p11b_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       _RNvNtCs0_10kernel_hal3cpu14verw_mds_clear 0000000140001400 f\n",
            " 0001:00001420       _RNvCs0_6sha25612sha256_bytes 0000000140001420 f\n",
            " 0001:00001440       _RNvNtCs0_10kernel_hal3cpu10fatal_halt 0000000140001440 f\n",
            " 0001:00001460       memset                     0000000140001460 f\n",
            " 0005:000000c9       kpti_prod_run_user         00000001401840c9 f\n",
            " 0001:00002600       _RNvNtCs0_10kernel_hal9prod_kpti20run_prod_domain_once 0000000140002600 f\n",
            " 0001:00002700       _RNvNtCs0_10kernel_hal9prod_kpti20write_prod_frame_u64 0000000140002700 f\n",
            " 0001:00002800       _RNvNtCs0_10kernel_hal9prod_kpti21blit_gop_span_checked 0000000140002800 f\n",
            " 0001:00002a00       l0_reload_gdt_and_tss      0000000140002a00 f\n",
            " 0001:00002b00       end_sentinel               0000000140002b00 f\n",
        );
        let mref_p11b_full = format!(
            "{mref_p6_full}\
              140002600: 48 83 b9 d0 00 00 00 0f\tcmp\tqword ptr [rcx + 0xd0], 0xf\n\
              140002608: 77 30\tja\t0x14000263a\n\
              14000260a: 48 8b 05 00 00 00 00\tmov\trax, qword ptr [rip + 0x100]\n\
              140002611: 48 85 c0\ttest\trax, rax\n\
              140002614: 0f 95 c2\tsetne\tdl\n\
              140002617: 4c 39 d0\tcmp\trax, r10\n\
              14000261a: 0f 95 c0\tsetne\tal\n\
              14000261d: b9 49 00 00 00\tmov\tecx, 0x49\n\
              140002622: b8 01 00 00 00\tmov\teax, 0x1\n\
              140002627: 31 d2\txor\tedx, edx\n\
              140002629: 0f 30\twrmsr\n\
              14000262b: 4c 89 15 00 00 00 00\tmov\tqword ptr [rip + 0x100], r10\n\
              140002632: 48 89 41 28\tmov\tqword ptr [rcx + 0x28], rax\n\
              140002636: e9 00 00 00 00\tjmp\t0x1401840c9\n\
              14000263a: e8 00 00 00 00\tcall\t0x140001440\n\
              14000263f: 0f 0b\tud2\n\
              140002700: 48 83 f9 10\tcmp\trcx, 0x10\n\
              140002704: 0f 92 c0\tsetb\tal\n\
              140002707: 48 83 fa 04\tcmp\trdx, 0x4\n\
              14000270b: 41 0f 92 c2\tsetb\tr10b\n\
              14000270f: 49 81 f8 f9 0f 00 00\tcmp\tr8, 0xff9\n\
              140002716: 41 0f 92 c3\tsetb\tr11b\n\
              14000271a: 41 f6 c0 07\ttest\tr8b, 0x7\n\
              14000271e: 0f 94 c0\tsete\tal\n\
              140002721: 75 10\tjne\t0x140002733\n\
              140002723: 48 c1 e1 0e\tshl\trcx, 0xe\n\
              140002727: 48 c1 e2 0c\tshl\trdx, 0xc\n\
              14000272b: 4d 89 0c 10\tmov\tqword ptr [r8 + rdx], r9\n\
              140002733: c3\tret\n\
              140002800: 48 85 f6\ttest\trsi, rsi\n\
              140002803: 83 79 1c 01\tcmp\tdword ptr [rcx + 0x1c], 0x1\n\
              140002807: 41 39 fa\tcmp\tr10d, edi\n\
              14000280a: 44 8d 9f ff bf ff ff\tlea\tr11d, [rdi - 0x4001]\n\
              140002811: 41 81 fb ff c0 ff ff\tcmp\tr11d, 0xffffc0ff\n\
              140002818: 44 8d 9b ff bf ff ff\tlea\tr11d, [rbx - 0x4001]\n\
              14000281f: 41 81 fb 9f c0 ff ff\tcmp\tr11d, 0xffffc09f\n\
              140002826: 4d 85 db\ttest\tr11, r11\n\
              140002829: 41 f6 c3 07\ttest\tr11b, 0x7\n\
              14000282d: 48 01 c8\tadd\trax, rcx\n\
              140002830: 41 39 d8\tcmp\tr8d, ebx\n\
              140002833: 49 0f af da\timul\trbx, r10\n\
              140002837: 4c 8d 34 9d 00 00 00 00\tlea\tr14, [4*rbx]\n\
              14000283b: 49 39 ce\tcmp\tr14, rcx\n\
              14000283e: 48 81 fb 00 00 00 04\tcmp\trbx, 0x4000000\n\
              14000283e: 48 39 f9\tcmp\trcx, rdi\n\
              140002841: 41 89 04 93\tmov\tdword ptr [r11 + 4*rdx], eax\n\
              140002845: c3\tret\n\
              140002a00: 0f 01 11\tlgdt\t[rcx]\n\
              140002a03: 6a 08\tpush\t0x8\n\
              140002a05: 48 8d 05 03 00 00 00\tlea\trax, [rip + 0x3]\n\
              140002a0c: 50\tpush\trax\n\
              140002a0d: 48 cb\tretfq\n\
              140002a0f: 66 b8 10 00\tmov\tax, 0x10\n\
              140002a13: 66 8e d8\tmov\tds, ax\n\
              140002a16: 66 8e c0\tmov\tes, ax\n\
              140002a19: 66 8e d0\tmov\tss, ax\n\
              140002a1c: 31 c0\txor\teax, eax\n\
              140002a1e: 66 8e e0\tmov\tfs, ax\n\
              140002a21: 66 8e e8\tmov\tgs, ax\n\
              140002a24: 0f 00 d0\tlldt\tax\n\
              140002a27: 0f 00 da\tltr\tdx\n\
              140002a2a: c3\tret\n"
        );
        let p11b_rep = verify_micro_asmrefine_str(z3_path, &mref_p11b_full, mref_p11b_map, false)
            .map_err(|e| format!("FAIL [Phase 11B Micro-asmrefine clean control]: {e}"))?;
        if !(p11b_rep.run_domain_proved
            && p11b_rep.write_frame_proved
            && p11b_rep.blit_span_proved
            && p11b_rep.gdt_reload_proved)
        {
            return Err(format!("FAIL [Phase 11B Micro-asmrefine clean flags]: {p11b_rep:?}"));
        }
        // G5c-N21: Tampering IBPB MSR `0x49` -> `0x48` in `run_prod_domain_once` MUST be caught by Z3 (`sat`)!
        let mref_n21 = mref_p11b_full.replace(
            "14000261d: b9 49 00 00 00\tmov\tecx, 0x49\n",
            "14000261d: b9 48 00 00 00\tmov\tecx, 0x48\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n21, mref_p11b_map, false).is_ok() {
            return Err("FAIL [G5c-N21 Micro-asmrefine]: wrong IBPB MSR 0x48 in run_prod_domain_once was NOT caught by Z3!".into());
        }
        // G5c-N22: Relaxing `byte_off` bound `0xff9` -> `0x1001` (admitting aligned `off = 4096`, writing 8B past 4 KiB frame!) MUST be caught by Z3 (`sat`)!
        let mref_n22 = mref_p11b_full.replace(
            "14000270f: 49 81 f8 f9 0f 00 00\tcmp\tr8, 0xff9\n",
            "14000270f: 49 81 f8 01 10 00 00\tcmp\tr8, 0x1001\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n22, mref_p11b_map, false).is_ok() {
            return Err("FAIL [G5c-N22 Micro-asmrefine]: out-of-frame offset 0x1001 in write_prod_frame_u64 was NOT caught by Z3!".into());
        }
        // G5c-N23: Weakening fb_size scale `[4*rbx]` (4 B/px) -> `[2*rbx]` (2 B/px) in `blit_gop_span_checked` MUST be caught by Z3 (`sat`)!
        let mref_n23 = mref_p11b_full.replace(
            "140002837: 4c 8d 34 9d 00 00 00 00\tlea\tr14, [4*rbx]\n",
            "140002837: 4c 8d 34 5d 00 00 00 00\tlea\tr14, [2*rbx]\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n23, mref_p11b_map, false).is_ok() {
            return Err("FAIL [G5c-N23 Micro-asmrefine]: half-size fb check (2 B/px) in blit_gop_span_checked was NOT caught by Z3!".into());
        }
        // G5c-N23b: Relaxing 256 MiB active vsize cap `0x4000000` (64M px) -> `0x8000000` (128M px = 512 MiB) MUST be caught by Z3 (`sat`)!
        let mref_n23b = mref_p11b_full.replace(
            "14000283e: 48 81 fb 00 00 00 04\tcmp\trbx, 0x4000000\n",
            "14000283e: 48 81 fb 00 00 00 08\tcmp\trbx, 0x8000000\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n23b, mref_p11b_map, false).is_ok() {
            return Err("FAIL [G5c-N23b Micro-asmrefine]: relaxed 512 MiB vsize cap in blit_gop_span_checked was NOT caught by Z3!".into());
        }
        // G5c-N24: Tampering GDT CS selector `push 0x8` (RPL=0) -> `push 0xb` (RPL=3!) in `l0_reload_gdt_and_tss` MUST be caught by Z3 (`sat`)!
        let mref_n24 = mref_p11b_full.replace(
            "140002a03: 6a 08\tpush\t0x8\n",
            "140002a03: 6a 0b\tpush\t0xb\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n24, mref_p11b_map, false).is_ok() {
            return Err("FAIL [G5c-N24 Micro-asmrefine]: RPL=3 CS selector 0xb in l0_reload_gdt_and_tss was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N21/N22/N23/N24] Z3 QF_BV proved Phase 11B controls unsat and rejected wrong IBPB MSR, frame OOB 0x1001, 2B/px fb check, & RPL=3 CS.");

        // Phase 11C Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N25a`, `G5c-N25b`)!
        let mref_p11c_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       stub_1400                  0000000140001400 f\n",
            " 0001:00002c00       _RNvNtCs0_10kernel_hal9prod_kpti25flip_prod_surface_ring_ro 0000000140002c00 f\n",
            " 0001:00002d00       end_sentinel               0000000140002d00 f\n",
        );
        let mref_p11c_full = format!(
            "{mref_p11b_full}\
              140002c00: 56\tpush\trsi\n\
              140002c01: 57\tpush\trdi\n\
              140002c02: 48 83 ec 28\tsub\trsp, 0x28\n\
              140002c06: 48 83 f1 03\txor\trcx, 0x3\n\
              140002c0a: 48 83 f2 05\txor\trdx, 0x5\n\
              140002c0e: 31 c0\txor\teax, eax\n\
              140002c10: 48 09 ca\tor\trdx, rcx\n\
              140002c13: 0f 85 c9 00 00 00\tjne\t0x140002ce2\n\
              140002c19: 48 83 3d 00 00 00 00 00\tcmp\tqword ptr [rip + 0x100], 0x0 # 0x14010b010\n\
              140002c21: 0f 84 bb 00 00 00\tje\t0x140002ce2\n\
              140002c27: 48 83 3d 00 00 00 00 00\tcmp\tqword ptr [rip + 0x100], 0x0 # 0x140113010\n\
              140002c2f: 0f 84 ad 00 00 00\tje\t0x140002ce2\n\
              140002c35: 48 bf 00 00 00 00 80 00 00 00\tmovabs\trdi, 0x8000000000\n\
              140002c3f: 48 8d 35 ba 03 0f 00\tlea\trsi, [rip + 0xf03ba] # 0x1400f3000\n\
              140002c46: ba 00 c0 00 00\tmov\tedx, 0xc000\n\
              140002c4b: 48 89 f1\tmov\trcx, rsi\n\
              140002c4e: e8 00 00 00 00\tcall\t0x140001000\n\
              140002c53: 48 8d 0d a6 43 0e 00\tlea\trcx, [rip + 0xe43a6] # 0x1400e7000\n\
              140002c5a: 48 ba 25 00 00 00 00 00 00 80\tmovabs\trdx, -0x7fffffffffffffdb\n\
              140002c64: 48 01 ca\tadd\trdx, rcx\n\
              140002c67: 45 31 c0\txor\tr8d, r8d\n\
              140002c6a: 49 b9 67 00 00 00 00 00 00 80\tmovabs\tr9, -0x7fffffffffffff99\n\
              140002c74: 4c 8d 15 85 c3 0f 00\tlea\tr10, [rip + 0xfc385] # 0x1400ff000\n\
              140002c7b: 49 89 f3\tmov\tr11, rsi\n\
              140002c80: 31 c0\txor\teax, eax\n\
              140002c82: 48 39 f9\tcmp\trcx, rdi\n\
              140002c85: 73 5b\tjae\t0x140002ce2\n\
              140002c87: 49 39 fb\tcmp\tr11, rdi\n\
              140002c8a: 73 56\tjae\t0x140002ce2\n\
              140002c8c: 48 89 f0\tmov\trax, rsi\n\
              140002c8f: 4c 09 c8\tor\trax, r9\n\
              140002c92: 4b 89 94 c2 80 f0 00 00\tmov\tqword ptr [r10 + 8*r8 + 0xf080], rdx\n\
              140002c9a: 4b 89 94 c2 80 70 01 00\tmov\tqword ptr [r10 + 8*r8 + 0x17080], rdx\n\
              140002ca2: 4b 89 84 c2 00 71 01 00\tmov\tqword ptr [r10 + 8*r8 + 0x17100], rax\n\
              140002caa: 49 ff c0\tinc\tr8\n\
              140002cad: 48 81 c6 00 10 00 00\tadd\trsi, 0x1000\n\
              140002cb4: 49 81 c3 00 10 00 00\tadd\tr11, 0x1000\n\
              140002cbb: 48 81 c2 00 10 00 00\tadd\trdx, 0x1000\n\
              140002cc2: 48 81 c1 00 10 00 00\tadd\trcx, 0x1000\n\
              140002cc9: 49 83 f8 0c\tcmp\tr8, 0xc\n\
              140002ccd: 75 b1\tjne\t0x140002c80\n\
              140002ccf: 0f 20 d8\tmov\trax, cr3\n\
              140002cd2: 0f 22 d8\tmov\tcr3, rax\n\
              140002cd5: 48 c7 05 00 00 00 00 00 00 00 00\tmov\tqword ptr [rip + 0x100], 0x0 # 0x14018f000\n\
              140002ce0: b0 01\tmov\tal, 0x1\n\
              140002ce2: 48 83 c4 28\tadd\trsp, 0x28\n\
              140002ce6: 5f\tpop\trdi\n\
              140002ce7: 5e\tpop\trsi\n\
              140002ce8: c3\tret\n"
        );
        let p11c_rep = verify_micro_asmrefine_str(z3_path, &mref_p11c_full, mref_p11c_map, false)
            .map_err(|e| format!("FAIL [Phase 11C Micro-asmrefine clean control]: {e}"))?;
        if !p11c_rep.flip_ring_ro_proved {
            return Err(format!("FAIL [Phase 11C Micro-asmrefine clean flag]: {p11c_rep:?}"));
        }
        // G5c-N25a: Admitting Dom 6 (WM!) instead of Dom 5 (`xor rdx, 0x5` -> `0x6`) MUST be caught by Z3 (`sat`)!
        let mref_n25a = mref_p11c_full.replace(
            "140002c0a: 48 83 f2 05\txor\trdx, 0x5\n",
            "140002c0a: 48 83 f2 06\txor\trdx, 0x6\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n25a, mref_p11c_map, false).is_ok() {
            return Err("FAIL [G5c-N25a Micro-asmrefine]: Dom 6 WM pixel leak in flip_prod_surface_ring_ro was NOT caught by Z3!".into());
        }
        // G5c-N25b: Making the 12-page shared surface writable (`0x25` -> `0x27`, U_RW instead of U_RO) MUST be caught by Z3 (`sat`)!
        let mref_n25b = mref_p11c_full.replace(
            "140002c5a: 48 ba 25 00 00 00 00 00 00 80\tmovabs\trdx, -0x7fffffffffffffdb\n",
            "140002c5a: 48 ba 27 00 00 00 00 00 00 80\tmovabs\trdx, -0x7fffffffffffffd9\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n25b, mref_p11c_map, false).is_ok() {
            return Err("FAIL [G5c-N25b Micro-asmrefine]: writable U_RW shared ring PTE in flip_prod_surface_ring_ro was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N25a/N25b] Z3 QF_BV proved 12-page flip_prod_surface_ring_ro unsat and rejected Dom6 WM leak & writable U_RW shared ring PTE.");

        // Phase 12C Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N26`, `G5c-N27a/b`, `G5c-N28`, `G5c-N29`)!
        let mref_p12c_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       stub_1400                  0000000140001400 f\n",
            " 0001:0000dd60       hal_explicit_zero          000000014000ed60 f\n",
            " 0001:0000df70       stub_ef70                  000000014000ef70 f\n",
            " 0001:00020570       _RNvNtCs0_10kernel_hal9prod_kpti19read_prod_frame_u64 0000000140021570 f\n",
            " 0001:000205c0       stub_215c0                 00000001400215c0 f\n",
            " 0001:00020940       _RNvNtCs0_10kernel_hal9prod_kpti22audit_prod_domain_pml4 0000000140021940 f\n",
            " 0001:00020950       stub_21950                 0000000140021950 f\n",
            " 0001:00020d00       _RNvNtCs0_10kernel_hal9prod_kpti24map_prod_surface_ring_d3 0000000140021d00 f\n",
            " 0001:00020e80       stub_21e80                 0000000140021e80 f\n",
            " 0001:00021bc0       _RNvNtCs0_10kernel_hal9prod_kpti34finish_and_unmap_prod_surface_ring 0000000140022bc0 f\n",
            " 0001:00021cf0       end_sentinel               0000000140022cf0 f\n",
        );
        let mref_p12c_base = mref_clean_disasm
            .replace("  140001000: c3\tret\n", "")
            .replace("call\t0x140001000", "call\t0x14000ed60");
        let mref_p12c_full = format!(
            "{mref_p12c_base}\
              14000ed60: 50\tpush\trax\n\
              14000ed61: 48 85 c9\ttest\trcx, rcx\n\
              14000ed64: 74 2f\tje\t0x14000ed95\n\
              14000ed66: 48 85 d2\ttest\trdx, rdx\n\
              14000ed69: 74 2a\tje\t0x14000ed95\n\
              14000ed6b: 45 31 c0\txor\tr8d, r8d\n\
              14000ed6e: 48 89 e0\tmov\trax, rsp\n\
              14000ed80: 42 c6 04 01 00\tmov\tbyte ptr [rcx + r8], 0x0\n\
              14000ed85: 49 ff c0\tinc\tr8\n\
              14000ed88: 4c 89 04 24\tmov\tqword ptr [rsp], r8\n\
              14000ed8c: 4c 8b 04 24\tmov\tr8, qword ptr [rsp]\n\
              14000ed90: 49 39 d0\tcmp\tr8, rdx\n\
              14000ed93: 72 eb\tjb\t0x14000ed80\n\
              14000ed95: 58\tpop\trax\n\
              14000ed96: c3\tret\n\
              140021570: 48 83 f9 10\tcmp\trcx, 0x10\n\
              140021574: 0f 93 c0\tsetae\tal\n\
              140021577: 48 83 fa 04\tcmp\trdx, 0x4\n\
              14002157b: 41 0f 93 c1\tsetae\tr9b\n\
              14002157f: 41 08 c1\tor\tr9b, al\n\
              140021582: 49 81 f8 f9 0f 00 00\tcmp\tr8, 0xff9\n\
              140021589: 0f 93 c0\tsetae\tal\n\
              14002158c: 41 f6 c0 07\ttest\tr8b, 0x7\n\
              140021590: 41 0f 95 c2\tsetne\tr10b\n\
              140021594: 41 08 c2\tor\tr10b, al\n\
              140021597: 45 08 ca\tor\tr10b, r9b\n\
              14002159a: 75 1f\tjne\t0x1400215bb\n\
              14002159c: 48 c1 e1 0e\tshl\trcx, 0xe\n\
              1400215a0: 48 8d 05 59 ca 11 00\tlea\trax, [rip + 0x11ca59] # 0x14013e000\n\
              1400215a7: 48 01 c8\tadd\trax, rcx\n\
              1400215aa: 48 c1 e2 0c\tshl\trdx, 0xc\n\
              1400215ae: 48 01 c2\tadd\trdx, rax\n\
              1400215b1: 49 8b 14 10\tmov\trdx, qword ptr [r8 + rdx]\n\
              1400215b5: b8 01 00 00 00\tmov\teax, 0x1\n\
              1400215ba: c3\tret\n\
              1400215bb: 31 c0\txor\teax, eax\n\
              1400215bd: c3\tret\n\
              140021940: c3\tret\n\
              140021d00: 56\tpush\trsi\n\
              140021d01: 48 83 ec 20\tsub\trsp, 0x20\n\
              140021d05: 48 83 3d 03 83 0e 00 00\tcmp\tqword ptr [rip + 0xe8303], 0x0 # 0x14010a010\n\
              140021d0d: 0f 84 5e 01 00 00\tje\t0x140021e71\n\
              140021d13: 48 8d 35 e6 42 0c 00\tlea\trsi, [rip + 0xc42e6] # 0x1400e6000\n\
              140021d1a: ba 00 c0 00 00\tmov\tedx, 0xc000\n\
              140021d1f: 48 89 f1\tmov\trcx, rsi\n\
              140021d22: e8 39 d0 fe ff\tcall\t0x14000ed60\n\
              140021d27: 48 89 f0\tmov\trax, rsi\n\
              140021d2a: 48 c1 e8 27\tshr\trax, 0x27\n\
              140021d2e: 0f 85 3d 01 00 00\tjne\t0x140021e71\n\
              140021d34: 48 b9 00 00 00 00 80 00 00 00\tmovabs\trcx, 0x8000000000\n\
              140021d3e: 48 b8 67 00 00 00 00 00 00 80\tmovabs\trax, -0x7fffffffffffff99\n\
              140021d48: 48 09 c6\tor\trsi, rax\n\
              140021d4b: 48 89 35 2e b3 0e 00\tmov\tqword ptr [rip + 0xeb32e], rsi # 0x14010d080\n\
              140021d52: 48 8d 15 a7 52 0c 00\tlea\trdx, [rip + 0xc52a7] # 0x1400e7000\n\
              140021d59: 48 39 ca\tcmp\trdx, rcx\n\
              140021d5c: 0f 83 0f 01 00 00\tjae\t0x140021e71\n\
              140021d62: 48 09 c2\tor\trdx, rax\n\
              140021d65: 48 89 15 1c b3 0e 00\tmov\tqword ptr [rip + 0xeb31c], rdx # 0x14010d088\n\
              140021d6c: 48 8d 15 8d 62 0c 00\tlea\trdx, [rip + 0xc628d] # 0x1400e8000\n\
              140021d73: 48 39 ca\tcmp\trdx, rcx\n\
              140021d76: 0f 83 f5 00 00 00\tjae\t0x140021e71\n\
              140021d7c: 48 09 c2\tor\trdx, rax\n\
              140021d7f: 48 89 15 0a b3 0e 00\tmov\tqword ptr [rip + 0xeb30a], rdx # 0x14010d090\n\
              140021d86: 48 8d 15 73 72 0c 00\tlea\trdx, [rip + 0xc7273] # 0x1400e9000\n\
              140021d8d: 48 39 ca\tcmp\trdx, rcx\n\
              140021d90: 0f 83 db 00 00 00\tjae\t0x140021e71\n\
              140021d96: 48 09 c2\tor\trdx, rax\n\
              140021d99: 48 89 15 f8 b2 0e 00\tmov\tqword ptr [rip + 0xeb2f8], rdx # 0x14010d098\n\
              140021da0: 48 8d 15 59 82 0c 00\tlea\trdx, [rip + 0xc8259] # 0x1400ea000\n\
              140021da7: 48 39 ca\tcmp\trdx, rcx\n\
              140021daa: 0f 83 c1 00 00 00\tjae\t0x140021e71\n\
              140021db0: 48 09 c2\tor\trdx, rax\n\
              140021db3: 48 89 15 e6 b2 0e 00\tmov\tqword ptr [rip + 0xeb2e6], rdx # 0x14010d0a0\n\
              140021dba: 48 8d 15 3f 92 0c 00\tlea\trdx, [rip + 0xc923f] # 0x1400eb000\n\
              140021dc1: 48 39 ca\tcmp\trdx, rcx\n\
              140021dc4: 0f 83 a7 00 00 00\tjae\t0x140021e71\n\
              140021dca: 48 09 c2\tor\trdx, rax\n\
              140021dcd: 48 89 15 d4 b2 0e 00\tmov\tqword ptr [rip + 0xeb2d4], rdx # 0x14010d0a8\n\
              140021dd4: 48 8d 15 25 a2 0c 00\tlea\trdx, [rip + 0xca225] # 0x1400ec000\n\
              140021ddb: 48 39 ca\tcmp\trdx, rcx\n\
              140021dde: 0f 83 8d 00 00 00\tjae\t0x140021e71\n\
              140021de4: 48 09 c2\tor\trdx, rax\n\
              140021de7: 48 89 15 c2 b2 0e 00\tmov\tqword ptr [rip + 0xeb2c2], rdx # 0x14010d0b0\n\
              140021dee: 48 8d 15 0b b2 0c 00\tlea\trdx, [rip + 0xcb20b] # 0x1400ed000\n\
              140021df5: 48 39 ca\tcmp\trdx, rcx\n\
              140021df8: 73 77\tjae\t0x140021e71\n\
              140021dfa: 48 09 c2\tor\trdx, rax\n\
              140021dfd: 48 89 15 b4 b2 0e 00\tmov\tqword ptr [rip + 0xeb2b4], rdx # 0x14010d0b8\n\
              140021e04: 48 8d 15 f5 c1 0c 00\tlea\trdx, [rip + 0xcc1f5] # 0x1400ee000\n\
              140021e0b: 48 39 ca\tcmp\trdx, rcx\n\
              140021e0e: 73 61\tjae\t0x140021e71\n\
              140021e10: 48 09 c2\tor\trdx, rax\n\
              140021e13: 48 89 15 a6 b2 0e 00\tmov\tqword ptr [rip + 0xeb2a6], rdx # 0x14010d0c0\n\
              140021e1a: 48 8d 15 df d1 0c 00\tlea\trdx, [rip + 0xcd1df] # 0x1400ef000\n\
              140021e21: 48 39 ca\tcmp\trdx, rcx\n\
              140021e24: 73 4b\tjae\t0x140021e71\n\
              140021e26: 48 09 c2\tor\trdx, rax\n\
              140021e29: 48 89 15 98 b2 0e 00\tmov\tqword ptr [rip + 0xeb298], rdx # 0x14010d0c8\n\
              140021e30: 48 8d 15 c9 e1 0c 00\tlea\trdx, [rip + 0xce1c9] # 0x1400f0000\n\
              140021e37: 48 39 ca\tcmp\trdx, rcx\n\
              140021e3a: 73 35\tjae\t0x140021e71\n\
              140021e3c: 48 09 c2\tor\trdx, rax\n\
              140021e3f: 48 89 15 8a b2 0e 00\tmov\tqword ptr [rip + 0xeb28a], rdx # 0x14010d0d0\n\
              140021e46: 48 8d 15 b3 f1 0c 00\tlea\trdx, [rip + 0xcf1b3] # 0x1400f1000\n\
              140021e4d: 48 39 ca\tcmp\trdx, rcx\n\
              140021e50: 73 1f\tjae\t0x140021e71\n\
              140021e52: 48 09 c2\tor\trdx, rax\n\
              140021e55: 48 89 15 7c b2 0e 00\tmov\tqword ptr [rip + 0xeb27c], rdx # 0x14010d0d8\n\
              140021e5c: 0f 20 d8\tmov\trax, cr3\n\
              140021e5f: 0f 22 d8\tmov\tcr3, rax\n\
              140021e62: 48 c7 05 93 c1 16 00 00 00 00 00\tmov\tqword ptr [rip + 0x16c193], 0x0 # 0x14018e000\n\
              140021e6d: b0 01\tmov\tal, 0x1\n\
              140021e6f: eb 02\tjmp\t0x140021e73\n\
              140021e71: 31 c0\txor\teax, eax\n\
              140021e73: 48 83 c4 20\tadd\trsp, 0x20\n\
              140021e77: 5e\tpop\trsi\n\
              140021e78: c3\tret\n\
              140022bc0: 48 83 ec 28\tsub\trsp, 0x28\n\
              140022bc4: 45 84 c0\ttest\tr8b, r8b\n\
              140022bc7: 0f 84 a7 00 00 00\tje\t0x140022c74\n\
              140022bcd: 48 81 fa 00 18 00 00\tcmp\trdx, 0x1800\n\
              140022bd4: 41 b8 00 18 00 00\tmov\tr8d, 0x1800\n\
              140022bda: 4c 0f 42 c2\tcmovb\tr8, rdx\n\
              140022bde: 48 85 d2\ttest\trdx, rdx\n\
              140022be1: 0f 84 8d 00 00 00\tje\t0x140022c74\n\
              140022be7: 44 89 c0\tmov\teax, r8d\n\
              140022bea: 83 e0 03\tand\teax, 0x3\n\
              140022bed: 48 83 fa 04\tcmp\trdx, 0x4\n\
              140022bf1: 73 04\tjae\t0x140022bf7\n\
              140022bf3: 31 d2\txor\tedx, edx\n\
              140022bf5: eb 4d\tjmp\t0x140022c44\n\
              140022bf7: 41 81 e0 fc 1f 00 00\tand\tr8d, 0x1ffc\n\
              140022bfe: 31 d2\txor\tedx, edx\n\
              140022c00: 4c 8d 0d f9 f3 0c 00\tlea\tr9, [rip + 0xcf3f9] # 0x1400f2000\n\
              140022c07: 66 0f 1f 84 00 00 00 00 00\tnop\tword ptr [rax + rax]\n\
              140022c10: 4d 8b 14 d1\tmov\tr10, qword ptr [r9 + 8*rdx]\n\
              140022c14: 4c 89 14 d1\tmov\tqword ptr [rcx + 8*rdx], r10\n\
              140022c36: 48 83 c2 04\tadd\trdx, 0x4\n\
              140022c3a: 49 39 d0\tcmp\tr8, rdx\n\
              140022c3d: 75 d1\tjne\t0x140022c10\n\
              140022c3f: 48 85 c0\ttest\trax, rax\n\
              140022c42: 74 30\tje\t0x140022c74\n\
              140022c44: 48 8d 0c d1\tlea\trcx, [rcx + 8*rdx]\n\
              140022c48: 48 c1 e2 03\tshl\trdx, 0x3\n\
              140022c4c: 45 31 c0\txor\tr8d, r8d\n\
              140022c4f: 4c 8d 0d aa f3 0c 00\tlea\tr9, [rip + 0xcf3aa] # 0x1400f2000\n\
              140022c56: 66 2e 0f 1f 84 00 00 00 00 00\tnop\tword ptr cs:[rax + rax]\n\
              140022c60: 4e 8d 14 c2\tlea\tr10, [rdx + 8*r8]\n\
              140022c64: 4f 8b 14 11\tmov\tr10, qword ptr [r9 + r10]\n\
              140022c68: 4e 89 14 c1\tmov\tqword ptr [rcx + 8*r8], r10\n\
              140022c6c: 49 ff c0\tinc\tr8\n\
              140022c6f: 4c 39 c0\tcmp\trax, r8\n\
              140022c72: 75 ec\tjne\t0x140022c60\n\
              140022c74: 48 8d 0d 05 a4 0e 00\tlea\trcx, [rip + 0xea405] # 0x14010d080\n\
              140022c7b: ba e0 00 00 00\tmov\tedx, 0xe0\n\
              140022c80: e8 db c0 fe ff\tcall\t0x14000ed60\n\
              140022c85: 48 8d 0d f4 23 0f 00\tlea\trcx, [rip + 0xf23f4] # 0x140115080\n\
              140022c8c: ba e0 00 00 00\tmov\tedx, 0xe0\n\
              140022c91: e8 ca c0 fe ff\tcall\t0x14000ed60\n\
              140022c96: 48 8d 0d 63 33 0c 00\tlea\trcx, [rip + 0xc3363] # 0x1400e6000\n\
              140022c9d: ba 00 c0 00 00\tmov\tedx, 0xc000\n\
              140022ca2: e8 b9 c0 fe ff\tcall\t0x14000ed60\n\
              140022ca7: 48 8d 0d 52 f3 0c 00\tlea\trcx, [rip + 0xcf352] # 0x1400f2000\n\
              140022cae: ba 00 c0 00 00\tmov\tedx, 0xc000\n\
              140022cb3: e8 a8 c0 fe ff\tcall\t0x14000ed60\n\
              140022cb8: 0f 20 d8\tmov\trax, cr3\n\
              140022cbb: 0f 22 d8\tmov\tcr3, rax\n\
              140022cbe: 48 c7 05 37 b3 16 00 00 00 00 00\tmov\tqword ptr [rip + 0x16b337], 0x0 # 0x14018e000\n\
              140022cc9: b9 03 00 00 00\tmov\tecx, 0x3\n\
              140022cce: 31 d2\txor\tedx, edx\n\
              140022cd0: e8 6b ec ff ff\tcall\t0x140021940\n\
              140022cd5: 84 c0\ttest\tal, al\n\
              140022cd7: 74 10\tje\t0x140022ce9\n\
              140022cd9: b9 05 00 00 00\tmov\tecx, 0x5\n\
              140022cde: 31 d2\txor\tedx, edx\n\
              140022ce0: 48 83 c4 28\tadd\trsp, 0x28\n\
              140022ce4: e9 57 ec ff ff\tjmp\t0x140021940\n\
              140022ce9: 31 c0\txor\teax, eax\n\
              140022ceb: 48 83 c4 28\tadd\trsp, 0x28\n\
              140022cef: c3\tret\n"
        );
        let p12c_rep = verify_micro_asmrefine_str(z3_path, &mref_p12c_full, mref_p12c_map, false)
            .map_err(|e| format!("FAIL [Phase 12C Micro-asmrefine clean control]: {e}"))?;
        if !p12c_rep.map_ring_d3_proved
            || !p12c_rep.finish_ring_proved
            || !p12c_rep.read_frame_proved
            || !p12c_rep.explicit_zero_proved
        {
            return Err(format!("FAIL [Phase 12C Micro-asmrefine clean flags]: {p12c_rep:?}"));
        }
        // G5c-N26: Dropping XD bit on `map_prod_surface_ring_d3` PTE (`-0x7fffffffffffff99` -> `0x67`, U_RWX!) MUST be caught!
        let mref_n26 = mref_p12c_full.replace(
            "140021d3e: 48 b8 67 00 00 00 00 00 00 80\tmovabs\trax, -0x7fffffffffffff99\n",
            "140021d3e: 48 b8 67 00 00 00 00 00 00 00\tmovabs\trax, 0x67\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n26, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N26 Micro-asmrefine]: executable U_RWX PTE in map_prod_surface_ring_d3 was NOT caught by Z3!".into());
        }
        // G5c-N27a: Truncating `PROD_SURF_D5` scrub (`0xc000` -> `0xb000`) in `finish_and_unmap_prod_surface_ring` MUST be caught!
        let mref_n27a = mref_p12c_full.replace(
            "140022cae: ba 00 c0 00 00\tmov\tedx, 0xc000\n",
            "140022cae: ba 00 b0 00 00\tmov\tedx, 0xb000\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n27a, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N27a Micro-asmrefine]: truncated PROD_SURF_D5 scrub 0xb000 in finish_and_unmap_prod_surface_ring was NOT caught by Z3!".into());
        }
        // G5c-N27b: Truncating `Dom 5` PTE unmap (`0xe0` -> `0x60`) in `finish_and_unmap_prod_surface_ring` MUST be caught!
        let mref_n27b = mref_p12c_full.replace(
            "140022c8c: ba e0 00 00 00\tmov\tedx, 0xe0\n",
            "140022c8c: ba 60 00 00 00\tmov\tedx, 0x60\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n27b, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N27b Micro-asmrefine]: truncated Dom5 PTE unmap 0x60 in finish_and_unmap_prod_surface_ring was NOT caught by Z3!".into());
        }
        // G5c-N28: Relaxing `byte_off` bound (`0xff9` -> `0x1001`) in `read_prod_frame_u64` MUST be caught!
        let mref_n28 = mref_p12c_full.replace(
            "140021582: 49 81 f8 f9 0f 00 00\tcmp\tr8, 0xff9\n",
            "140021582: 49 81 f8 01 10 00 00\tcmp\tr8, 0x1001\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n28, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N28 Micro-asmrefine]: OOB read bound 0x1001 in read_prod_frame_u64 was NOT caught by Z3!".into());
        }
        // G5c-N29a: Tampering `hal_explicit_zero` store (`0x0` -> `0x1`) MUST be caught by Z3 (`sat`)!
        let mref_n29a = mref_p12c_full.replace(
            "14000ed80: 42 c6 04 01 00\tmov\tbyte ptr [rcx + r8], 0x0\n",
            "14000ed80: 42 c6 04 01 01\tmov\tbyte ptr [rcx + r8], 0x1\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n29a, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N29a Micro-asmrefine]: non-zero store 0x1 in hal_explicit_zero was NOT caught!".into());
        }
        // G5c-N29b: Striding loop counter by +2 (skipping odd bytes!) MUST be caught by Z3 (`sat`)!
        let mref_n29b = mref_p12c_full.replace(
            "14000ed85: 49 ff c0\tinc\tr8\n",
            "14000ed85: 49 83 c0 02\tadd\tr8, 0x2\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n29b, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N29b Micro-asmrefine]: stride-2 skip bug in hal_explicit_zero was NOT caught!".into());
        }
        // G5c-N29c: Dropping null-pointer early exit guard MUST be caught by Z3 (`sat`)!
        let mref_n29c = mref_p12c_full.replace(
            "14000ed64: 74 2f\tje\t0x14000ed95\n",
            "14000ed64: 90\tnop\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n29c, mref_p12c_map, false).is_ok() {
            return Err("FAIL [G5c-N29c Micro-asmrefine]: dropped null-ptr guard in hal_explicit_zero was NOT caught!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N26/N27a/N27b/N28/N29a-c] Z3 QF_BV proved Phase 12C/15C controls unsat and rejected U_RWX PTE, truncated D5/PT scrub, OOB frame read, & non-zero/stride-2/unguarded explicit_zero.");

        // Phase 13B Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N30`, `G5c-N31`, `G5c-N32`, `G5c-N33`)!
        let mref_p13b_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       memset                     0000000140001400 f\n",
            " 0001:00004000       _RNvCs0_10hw_seal_v219vtd_caps_parse_pure 0000000140004000 f\n",
            " 0001:00004010       _RNvNtCs0_10kernel_hal5iommu16vtd_gcmd_op_wait 0000000140004010 f\n",
            " 0001:00004020       _RNvNtCs0_10kernel_hal5iommu17vtd_gcmd_bit_wait 0000000140004020 f\n",
            " 0001:00004030       _RNvCs0_10hw_seal_v226vtd_aligned_4k_or_tag_pure 0000000140004030 f\n",
            " 0001:00004040       _RNvNtCs0_10kernel_hal5iommu20vtd_wait_bit63_clear 0000000140004040 f\n",
            " 0001:00004050       _RNvNtCs0_10kernel_hal5iommu14vtd_zero_pages 0000000140004050 f\n",
            " 0001:00004060       _RNvNtCs0_10kernel_hal5iommu17vtd_clflush_pages 0000000140004060 f\n",
            " 0001:00004070       _RNvCs0_10hw_seal_v221vtd_qi_wait_desc_pure 0000000140004070 f\n",
            " 0001:00004080       _RNvCs0_10hw_seal_v223vtd_gsts_sealed_ok_pure 0000000140004080 f\n",
            " 0001:00004090       _RNvNtCs0_10kernel_hal3cpu10fatal_halt 0000000140004090 f\n",
            " 0001:000040a0       _RNvCs0_10hw_seal_v222pci_ecam_cfg_addr_pure 00000001400040a0 f\n",
            " 0001:000040b0       _RNvCs0_11pci_seal_v222classify_pci_func_pure 00000001400040b0 f\n",
            " 0001:000040c0       _RNvCs0_10hw_seal_v233vtd_dmar_bus0_scope_contains_pure 00000001400040c0 f\n",
            " 0001:000040d0       _RNvNtCs0_10kernel_hal3pci18pci_quarantine_bme 00000001400040d0 f\n",
            " 0001:000040e0       _RNvNtCs0_10kernel_hal3cpu10serial_str 00000001400040e0 f\n",
            " 0001:000040f0       _RNvNtCs0_10kernel_hal3pci18validate_nvme_bar0 00000001400040f0 f\n",
            " 0001:00004100       _RNvNtCs0_10kernel_hal3pci15command_matches 0000000140004100 f\n",
            " 0001:00004110       _RNvNtCs0_10kernel_hal6paging17split_range_to_4k 0000000140004110 f\n",
            " 0001:00004120       _RNvNtCs0_10kernel_hal3pci21pci_set_nvme_bar_ptes 0000000140004120 f\n",
            " 0001:00004130       _RNvNtCs0_10kernel_hal4nvme7quiesce 0000000140004130 f\n",
            " 0001:00004138       _RNvNtCs0_10kernel_hal3pci12nvme_pick_ok 0000000140004138 f\n",
            " 0001:00004140       _RNvNtCs0_10kernel_hal3pci7parents 0000000140004140 f\n",
            " 0001:00004150       _RNvNtCs0_10kernel_hal3pci13pci_walk_caps 0000000140004150 f\n",
            " 0001:00004160       _RNvNtCs0_10kernel_hal3pci13clear_checked 0000000140004160 f\n",
            " 0001:00004170       _RNvNtCs0_10kernel_hal6paging22check_cr3_link_or_halt 0000000140004170 f\n",
            " 0001:00004180       _RNvNtCs0_10kernel_hal6paging22check_cr3_leaf_or_halt 0000000140004180 f\n",
            " 0001:00004190       _RNvNtCs0_10kernel_hal6paging27assert_kernel_page_unmapped 0000000140004190 f\n",
            " 0001:000041a0       _RNvNtCs0_10kernel_hal6paging27assert_pages_unmapped_slice 00000001400041a0 f\n",
            " 0001:000041b0       _RNvNtCs0_10kernel_hal6paging22assert_pages_sro_slice 00000001400041b0 f\n",
            " 0001:000041c0       _RNvNtCs0_10kernel_hal5iommu17vtd_ro_page_addrs 00000001400041c0 f\n",
            " 0001:000041d0       _RNvNtCs0_10kernel_hal6paging22assert_kernel_page_sro 00000001400041d0 f\n",
            " 0001:000041e0       _RNvCs0_10hw_seal_v234validate_kernel_sweep_summary_pure 00000001400041e0 f\n",
            " 0001:00005000       _RNvNtCs0_10kernel_hal5iommu17seal_one_vtd_unit 0000000140005000 f\n",
            " 0001:00005200       _RNvNtCs0_10kernel_hal3pci33early_clear_pci_bme_with_readback 0000000140005200 f\n",
            " 0001:00005400       _RNvNtCs0_10kernel_hal3pci23seal_pci_and_unmap_ecam 0000000140005400 f\n",
            " 0001:00005600       _RNvNtCs0_10kernel_hal6paging23sweep_kernel_cr3_common 0000000140005600 f\n",
            " 0001:00005800       end_sentinel               0000000140005800 f\n",
        );
        let mref_p13b_full = format!(
            "{mref_clean_disasm}\
              140005000: e8 00 00 00 00\tcall\t0x140004000\n\
              140005005: c7 47 38 00 00 00 80\tmov\tdword ptr [rdi + 0x38], 0x80000000\n\
              14000500c: c7 47 34 7f 00 00 00\tmov\tdword ptr [rdi + 0x34], 0x7f\n\
              140005013: 48 f7 47 20 00 0c 00 00\ttest\tqword ptr [rdi + 0x20], 0xc00\n\
              14000501b: b2 04\tmov\tdl, 0x4\n\
              14000501d: 41 b8 00 00 00 02\tmov\tr8d, 0x2000000\n\
              140005023: 45 31 c9\txor\tr9d, r9d\n\
              140005026: e8 00 00 00 00\tcall\t0x140004010\n\
              14000502b: b2 03\tmov\tdl, 0x3\n\
              14000502d: 41 b8 00 00 00 04\tmov\tr8d, 0x4000000\n\
              140005033: 45 31 c9\txor\tr9d, r9d\n\
              140005036: e8 00 00 00 00\tcall\t0x140004010\n\
              14000503b: 48 89 57 20\tmov\tqword ptr [rdi + 0x20], rdx\n\
              14000503f: ba 00 00 00 40\tmov\tedx, 0x40000000\n\
              140005044: 41 b0 01\tmov\tr8b, 0x1\n\
              140005047: e8 00 00 00 00\tcall\t0x140004020\n\
              14000504c: 48 b8 00 00 00 00 00 00 00 a0\tmovabs\trax, -0x6000000000000000\n\
              140005056: 48 89 47 28\tmov\tqword ptr [rdi + 0x28], rax\n\
              14000505a: e8 00 00 00 00\tcall\t0x140004040\n\
              14000505f: 48 b8 00 00 00 00 00 00 03 90\tmovabs\trax, -0x6ffd000000000000\n\
              140005069: 48 89 44 3a 08\tmov\tqword ptr [rdx + rdi + 0x8], rax\n\
              14000506e: e8 00 00 00 00\tcall\t0x140004040\n\
              140005073: b2 01\tmov\tdl, 0x1\n\
              140005075: 41 b8 00 00 00 80\tmov\tr8d, 0x80000000\n\
              14000507b: 41 b1 01\tmov\tr9b, 0x1\n\
              14000507e: e8 00 00 00 00\tcall\t0x140004010\n\
              140005083: e8 00 00 00 00\tcall\t0x140004050\n\
              140005088: 48 c7 87 88 00 00 00 00 00 00 00\tmov\tqword ptr [rdi + 0x88], 0x0\n\
              140005093: b2 02\tmov\tdl, 0x2\n\
              140005095: 41 b8 00 00 00 04\tmov\tr8d, 0x4000000\n\
              14000509b: 41 b1 01\tmov\tr9b, 0x1\n\
              14000509e: e8 00 00 00 00\tcall\t0x140004010\n\
              1400050a3: ba 07 00 00 00\tmov\tedx, 0x7\n\
              1400050a8: e8 00 00 00 00\tcall\t0x140004030\n\
              1400050ad: ba 00 00 00 01\tmov\tedx, 0x1000000\n\
              1400050b2: 41 b0 01\tmov\tr8b, 0x1\n\
              1400050b5: e8 00 00 00 00\tcall\t0x140004020\n\
              1400050ba: 41 b8 78 56 34 12\tmov\tr8d, 0x12345678\n\
              1400050c0: e8 00 00 00 00\tcall\t0x140004070\n\
              1400050c5: 48 c7 03 04 00 00 00\tmov\tqword ptr [rbx], 0x4\n\
              1400050cc: f7 47 34 70 00 00 00\ttest\tdword ptr [rdi + 0x34], 0x70\n\
              1400050d3: b2 05\tmov\tdl, 0x5\n\
              1400050d5: 41 b8 00 00 00 02\tmov\tr8d, 0x2000000\n\
              1400050db: 41 b1 01\tmov\tr9b, 0x1\n\
              1400050de: e8 00 00 00 00\tcall\t0x140004010\n\
              1400050e3: e8 00 00 00 00\tcall\t0x140004080\n\
              1400050e8: 25 00 00 80 02\tand\teax, 0x2800000\n\
              1400050ed: 3d 00 00 00 02\tcmp\teax, 0x2000000\n\
              1400050f2: c3\tret\n\
              1400050f3: e8 00 00 00 00\tcall\t0x140004090\n\
              1400050f8: 0f 0b\tud2\n\
              140005200: 48 b8 00 00 00 00 f7 ff ff ff\tmovabs\trax, -0x900000000\n\
              14000520a: 48 81 ff 00 01 00 00\tcmp\trdi, 0x100\n\
              140005211: e8 00 00 00 00\tcall\t0x1400040a0\n\
              140005216: e8 00 00 00 00\tcall\t0x1400040b0\n\
              14000521b: e8 00 00 00 00\tcall\t0x1400040c0\n\
              140005220: e8 00 00 00 00\tcall\t0x1400040d0\n\
              140005225: e8 00 00 00 00\tcall\t0x1400040f0\n\
              14000522a: 66 41 b8 04 00\tmov\tr8w, 0x4\n\
              14000522f: 45 31 c9\txor\tr9d, r9d\n\
              140005232: e8 00 00 00 00\tcall\t0x140004100\n\
              140005237: 25 f8 fa ff ff\tand\teax, 0xfffffaf8\n\
              14000523c: 0d 02 04 00 00\tor\teax, 0x402\n\
              140005241: 66 41 b8 07 01\tmov\tr8w, 0x107\n\
              140005246: 66 41 b9 02 00\tmov\tr9w, 0x2\n\
              14000524b: e8 00 00 00 00\tcall\t0x140004100\n\
              140005250: e8 00 00 00 00\tcall\t0x140004130\n\
              140005255: 83 7c 24 40 01\tcmp\tdword ptr [rsp + 0x40], 0x1\n\
              14000525a: c3\tret\n\
              14000525b: e8 00 00 00 00\tcall\t0x140004090\n\
              140005260: 0f 0b\tud2\n\
              140005400: 48 be 00 00 00 00 f7 ff ff ff\tmovabs\trsi, -0x900000000\n\
              14000540a: e8 00 00 00 00\tcall\t0x1400040a0\n\
              14000540f: e8 00 00 00 00\tcall\t0x1400040b0\n\
              140005414: e8 00 00 00 00\tcall\t0x1400040d0\n\
              140005419: 66 ba 00 01\tmov\tdx, 0x100\n\
              14000541d: e8 00 00 00 00\tcall\t0x140004160\n\
              140005422: 66 ba 02 00\tmov\tdx, 0x2\n\
              140005426: e8 00 00 00 00\tcall\t0x140004160\n\
              14000542b: e8 00 00 00 00\tcall\t0x140004150\n\
              140005430: 25 f8 fa ff ff\tand\teax, 0xfffffaf8\n\
              140005435: 0d 06 04 00 00\tor\teax, 0x406\n\
              14000543a: 66 41 b8 07 01\tmov\tr8w, 0x107\n\
              14000543f: 66 41 b9 06 00\tmov\tr9w, 0x6\n\
              140005444: e8 00 00 00 00\tcall\t0x140004100\n\
              140005449: 66 83 61 04 fb\tand\tword ptr [rcx + 0x4], -0x5\n\
              14000544e: f6 c1 04\ttest\tcl, 0x4\n\
              140005451: 48 25 00 00 e0 ff\tand\trax, -0x200000\n\
              140005457: 48 81 c7 00 00 00 10\tadd\trdi, 0x10000000\n\
              14000545e: 48 05 00 00 20 00\tadd\trax, 0x200000\n\
              140005464: 48 83 fa 24\tcmp\trdx, 0x24\n\
              140005468: 49 c7 04 10 00 00 00 00\tmov\tqword ptr [r8 + rdx], 0x0\n\
              140005470: 0f 20 d8\tmov\trax, cr3\n\
              140005473: 0f 22 d8\tmov\tcr3, rax\n\
              140005476: c3\tret\n\
              140005477: e8 00 00 00 00\tcall\t0x140004090\n\
              14000547c: 0f 0b\tud2\n\
              140005600: 49 bd 00 f0 ff ff ff ff 0f 00\tmovabs\tr13, 0xffffffffff000\n\
              14000560a: 0f 20 d8\tmov\trax, cr3\n\
              14000560d: 48 81 fe 00 02 00 00\tcmp\trsi, 0x200\n\
              140005614: e8 00 00 00 00\tcall\t0x140004170\n\
              140005619: 48 c1 e6 27\tshl\trsi, 0x27\n\
              14000561d: 48 81 fe 00 02 00 00\tcmp\trsi, 0x200\n\
              140005624: e8 00 00 00 00\tcall\t0x140004170\n\
              140005629: 48 c1 e6 1e\tshl\trsi, 0x1e\n\
              14000562d: 49 81 fc 00 02 00 00\tcmp\tr12, 0x200\n\
              140005634: 49 c1 e7 15\tshl\tr15, 0x15\n\
              140005638: e8 00 00 00 00\tcall\t0x140004180\n\
              14000563d: e8 00 00 00 00\tcall\t0x140004170\n\
              140005642: 48 81 fd 00 02 00 00\tcmp\trbp, 0x200\n\
              140005649: 48 c1 e2 0c\tshl\trdx, 0xc\n\
              14000564d: 80 38 02\tcmp\tbyte ptr [rax], 0x2\n\
              140005650: e8 00 00 00 00\tcall\t0x140004180\n\
              140005655: 48 81 e6 00 00 e0 ff\tand\trsi, -0x200000\n\
              14000565c: 48 81 c7 00 00 00 10\tadd\trdi, 0x10000000\n\
              140005663: e8 00 00 00 00\tcall\t0x140004190\n\
              140005668: 48 81 c6 00 00 20 00\tadd\trsi, 0x200000\n\
              14000566f: e8 00 00 00 00\tcall\t0x1400041a0\n\
              140005674: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              14000567a: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              140005680: 48 f7 00 01 00 00 00\ttest\tqword ptr [rax], 0x1\n\
              140005687: e8 00 00 00 00\tcall\t0x1400041b0\n\
              14000568c: e8 00 00 00 00\tcall\t0x1400041c0\n\
              140005691: e8 00 00 00 00\tcall\t0x1400041d0\n\
              140005696: e8 00 00 00 00\tcall\t0x1400041d0\n\
              14000569b: 48 81 ff 00 40 02 00\tcmp\trdi, 0x24000\n\
              1400056a2: 48 c7 44 24 20 24 00 00 00\tmov\tqword ptr [rsp + 0x20], 0x24\n\
              1400056ab: 41 b9 27 00 00 00\tmov\tr9d, 0x27\n\
              1400056b1: e8 00 00 00 00\tcall\t0x1400041e0\n\
              1400056b6: c3\tret\n\
              1400056b7: e8 00 00 00 00\tcall\t0x140004090\n\
              1400056bc: 0f 0b\tud2\n"
        );
        let p13b_rep = verify_micro_asmrefine_str(z3_path, &mref_p13b_full, mref_p13b_map, false)
            .map_err(|e| format!("FAIL [Phase 13B Micro-asmrefine clean control]: {e}"))?;
        if !p13b_rep.seal_vtd_unit_proved
            || !p13b_rep.early_pci_bme_proved
            || !p13b_rep.seal_pci_ecam_proved
            || !p13b_rep.sweep_cr3_proved
        {
            return Err(format!("FAIL [Phase 13B Micro-asmrefine clean flags]: {p13b_rep:?}"));
        }
        // G5c-N30: Dropping CFIS=0 check (`0x2800000` -> `0x2000000`) in `seal_one_vtd_unit` MUST be caught by Z3 (`sat`)!
        let mref_n30 = mref_p13b_full.replace(
            "1400050e8: 25 00 00 80 02\tand\teax, 0x2800000\n",
            "1400050e8: 25 00 00 00 02\tand\teax, 0x2000000\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n30, mref_p13b_map, false).is_ok() {
            return Err("FAIL [G5c-N30 Micro-asmrefine]: dropped CFIS=0 check in seal_one_vtd_unit was NOT caught by Z3!".into());
        }
        // G5c-N31: Enabling BME (`0x402` -> `0x406`) BEFORE VT-d in `early_clear_pci_bme_with_readback` MUST be caught by Z3 (`sat`)!
        let mref_n31 = mref_p13b_full.replace(
            "14000523c: 0d 02 04 00 00\tor\teax, 0x402\n",
            "14000523c: 0d 06 04 00 00\tor\teax, 0x406\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n31, mref_p13b_map, false).is_ok() {
            return Err("FAIL [G5c-N31 Micro-asmrefine]: pre-VT-d BME=1 in early_clear_pci_bme_with_readback was NOT caught by Z3!".into());
        }
        // G5c-N32: Shrinking ECAM unmap window (`0x10000000` -> `0x8000000`) in `seal_pci_and_unmap_ecam` MUST be caught by Z3 (`sat`)!
        let mref_n32 = mref_p13b_full.replace(
            "140005457: 48 81 c7 00 00 00 10\tadd\trdi, 0x10000000\n",
            "140005457: 48 81 c7 00 00 00 08\tadd\trdi, 0x8000000\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n32, mref_p13b_map, false).is_ok() {
            return Err("FAIL [G5c-N32 Micro-asmrefine]: half-unmapped 128MiB ECAM in seal_pci_and_unmap_ecam was NOT caught by Z3!".into());
        }
        // G5c-N33: Weakening NULL guard page 0 Present test (`0x1` -> `0x2`) in `sweep_kernel_cr3_common` MUST be caught by Z3 (`sat`)!
        let mref_n33 = mref_p13b_full.replace(
            "140005680: 48 f7 00 01 00 00 00\ttest\tqword ptr [rax], 0x1\n",
            "140005680: 48 f7 00 02 00 00 00\ttest\tqword ptr [rax], 0x2\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n33, mref_p13b_map, false).is_ok() {
            return Err("FAIL [G5c-N33 Micro-asmrefine]: weakened NULL page Present check in sweep_kernel_cr3_common was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N30/N31/N32/N33] Z3 QF_BV proved Phase 13B silicon-seal controls unsat and rejected CFIS=1 bypass, pre-VT-d BME=1, half-unmapped ECAM, & weakened NULL-guard check.");

        // Phase 14B Z3 `QF_BV` `Micro-asmrefine` positive + negative controls (`G5c-N34`, `G5c-N35`, `G5c-N36`, `G5c-N37`, `G5c-N38`)!
        let mref_p14b_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00004000       _RNvCs0_10hw_seal_v227compute_gop_split_plan_pure 0000000140004000 f\n",
            " 0001:00004010       _RNvNtCs0_10kernel_hal6paging19encode_link_or_halt 0000000140004010 f\n",
            " 0001:00004020       _RNvNtCs0_10kernel_hal6paging10fill_pd_2m 0000000140004020 f\n",
            " 0001:00004030       _RNvNtCs0_10kernel_hal6paging20split_ranges_or_halt 0000000140004030 f\n",
            " 0001:00004040       _RNvNtCs0_10kernel_hal6paging21write_4k_leaf_or_halt 0000000140004040 f\n",
            " 0001:00004050       _RNvNtCs0_10kernel_hal6paging14unmap_4k_range 0000000140004050 f\n",
            " 0001:00004060       _RNvNtCs0_10kernel_hal6paging15ensure_split_pt 0000000140004060 f\n",
            " 0001:00004070       _RNvNtCs0_10kernel_hal6paging21write_4k_leaves_slice 0000000140004070 f\n",
            " 0001:00004080       _RNvNtCs0_10kernel_hal6paging27audit_cap_pt_critical_pages 0000000140004080 f\n",
            " 0001:00004090       _RNvNtCs0_10kernel_hal6paging18audit_leaf_or_halt 0000000140004090 f\n",
            " 0001:000040a0       _RNvCs0_10hw_seal_v233validate_stack_below_low_gib_pure 00000001400040a0 f\n",
            " 0001:000040b0       _RNvNtCs0_10kernel_hal3cpu10fatal_halt 00000001400040b0 f\n",
            " 0001:000040c0       _RNvNtCs0_10kernel_hal3pci33early_clear_pci_bme_with_readback 00000001400040c0 f\n",
            " 0001:000040d0       _RNvCs0_10hw_seal_v224admit_dmar_topology_pure 00000001400040d0 f\n",
            " 0001:000040e0       _RNvNtCs0_10kernel_hal5iommu14vtd_zero_pages 00000001400040e0 f\n",
            " 0001:000040f0       _RNvNtCs0_10kernel_hal5iommu17vtd_clflush_pages 00000001400040f0 f\n",
            " 0001:00004100       _RNvCs0_10hw_seal_v226select_igpu_drhd_base_pure 0000000140004100 f\n",
            " 0001:00004110       _RNvCs0_10hw_seal_v219vtd_caps_parse_pure 0000000140004110 f\n",
            " 0001:00004120       _RNvCs0_10hw_seal_v228decide_nvme_drhd_target_pure 0000000140004120 f\n",
            " 0001:00004130       _RNvNtCs0_10kernel_hal5iommu14seal_vtd_drhds 0000000140004130 f\n",
            " 0001:00004140       _RNvCs0_11pci_seal_v230validate_vtd_seal_summary_pure 0000000140004140 f\n",
            " 0001:00004150       _RNvNtCs0_10kernel_hal5iommu26vtd_seal_ro_and_unmap_dmar 0000000140004150 f\n",
            " 0001:00004160       _RNvNtCs0_10kernel_hal5iommu17vtd_ro_page_addrs 0000000140004160 f\n",
            " 0001:00004170       _RNvCs0_10hw_seal_v227compute_nvme_slpt_plan_pure 0000000140004170 f\n",
            " 0001:00004180       _RNvCs0_10hw_seal_v226vtd_aligned_4k_or_tag_pure 0000000140004180 f\n",
            " 0001:00004190       _RNvCs0_10hw_seal_v222vtd_context_entry_pure 0000000140004190 f\n",
            " 0001:000041a0       _RNvCs0_10hw_seal_v223vtd_nvme_slpt_link_pure 00000001400041a0 f\n",
            " 0001:000041b0       _RNvCs0_10hw_seal_v223is_nvme_l1_wo_slot_pure 00000001400041b0 f\n",
            " 0001:000041c0       _RNvCs0_10hw_seal_v221vtd_nvme_l1_leaf_pure 00000001400041c0 f\n",
            " 0001:000041d0       _RNvCs0_10hw_seal_v226vtd_nvme_slpt_leaf_2m_pure 00000001400041d0 f\n",
            " 0001:000041e0       _RNvCs0_10hw_seal_v229vtd_requester_pair_audit_pure 00000001400041e0 f\n",
            " 0001:000041f0       _RNvCs0_10hw_seal_v224vtd_nvme_audit_link_pure 00000001400041f0 f\n",
            " 0001:00004200       _RNvCs0_10hw_seal_v224vtd_nvme_audit_leaf_pure 0000000140004200 f\n",
            " 0001:00004210       _RNvNtCs0_4core6option13unwrap_failed 0000000140004210 f\n",
            " 0001:00004220       _RNvNtCs0_10kernel_hal5iommu28vtd_encode_slpt_link_or_halt 0000000140004220 f\n",
            " 0001:00004230       _RNvCs0_10hw_seal_v227align_2m_range_checked_pure 0000000140004230 f\n",
            " 0001:00004240       _RNvNtCs0_10kernel_hal5iommu27check_igpu_range_exclusions 0000000140004240 f\n",
            " 0001:00004250       _RNvNtCs0_10kernel_hal5iommu19map_igpu_slpt_range 0000000140004250 f\n",
            " 0001:00004260       _RNvCs0_10hw_seal_v226validate_igpu_rmrr_2m_pure 0000000140004260 f\n",
            " 0001:00004270       _RNvNtCs0_10kernel_hal4uefi22is_uefi_reserved_range 0000000140004270 f\n",
            " 0001:00004280       _RNvCs0_10hw_seal_v224pci_legacy_cap_step_pure 0000000140004280 f\n",
            " 0001:00004290       _RNvNtCs0_10kernel_hal3pci13clear_checked 0000000140004290 f\n",
            " 0001:000042a0       _RNvCs0_10hw_seal_v221pci_ext_cap_step_pure 00000001400042a0 f\n",
            " 0001:00006000       _RNvNtCs0_10kernel_hal6paging24setup_m2b_paging_and_pat 0000000140006000 f\n",
            " 0001:00006200       _RNvNtCs0_10kernel_hal5iommu34seal_intel_vtd_and_unmap_dmar_into 0000000140006200 f\n",
            " 0001:00006400       _RNvNtCs0_10kernel_hal5iommu11nvme_tables 0000000140006400 f\n",
            " 0001:00006600       _RNvNtCs0_10kernel_hal5iommu25build_and_audit_igpu_slpt 0000000140006600 f\n",
            " 0001:00006800       _RNvNtCs0_10kernel_hal3pci13pci_walk_caps 0000000140006800 f\n",
            " 0001:00006a00       end_sentinel               0000000140006a00 f\n",
        );
        let mref_p14b_full = format!(
            "{mref_clean_disasm}\
              140006000: 0f 20 e0\tmov\trax, cr4\n\
              140006003: 48 25 7f ff ff ff\tand\trax, -0x81\n\
              140006009: 0f 22 e0\tmov\tcr4, rax\n\
              14000600c: 0f 09\twbinvd\n\
              14000600e: 0f 09\twbinvd\n\
              140006010: b9 77 02 00 00\tmov\tecx, 0x277\n\
              140006015: b8 06 01 07 00\tmov\teax, 0x70106\n\
              14000601a: ba 06 04 07 00\tmov\tedx, 0x70406\n\
              14000601f: 0f 30\twrmsr\n\
              140006021: 0f 09\twbinvd\n\
              140006023: 0f 09\twbinvd\n\
              140006025: 0f 32\trdmsr\n\
              140006027: 48 b9 06 01 07 00 06 04 07 00\tmovabs\trcx, 0x7040600070106\n\
              140006031: 41 b9 24 00 00 00\tmov\tr9d, 0x24\n\
              140006037: e8 00 00 00 00\tcall\t0x140004000\n\
              14000603c: 48 83 fe 24\tcmp\trsi, 0x24\n\
              140006040: 41 bc 00 00 d4 fe\tmov\tr12d, 0xfed40000\n\
              140006046: 48 c7 84 24 50 01 00 00 00 50 00 00\tmov\tqword ptr [rsp + 0x150], 0x5000\n\
              140006052: b2 02\tmov\tdl, 0x2\n\
              140006054: 41 b0 02\tmov\tr8b, 0x2\n\
              140006057: e8 00 00 00 00\tcall\t0x140004040\n\
              14000605c: e8 00 00 00 00\tcall\t0x140004060\n\
              140006061: 48 c7 02 00 00 00 00\tmov\tqword ptr [rdx], 0x0\n\
              140006068: e8 00 00 00 00\tcall\t0x140004070\n\
              14000606d: e8 00 00 00 00\tcall\t0x140004080\n\
              140006072: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              140006078: 41 81 e0 81 00 00 00\tand\tr8d, 0x81\n\
              14000607f: 81 e2 81 00 00 00\tand\tedx, 0x81\n\
              140006085: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              14000608b: 81 e1 81 00 00 00\tand\tecx, 0x81\n\
              140006091: 49 81 fd 00 02 00 00\tcmp\tr13, 0x200\n\
              140006098: 48 81 fb 00 02 00 00\tcmp\trbx, 0x200\n\
              14000609f: 49 81 ff 00 02 00 00\tcmp\tr15, 0x200\n\
              1400060a6: e8 00 00 00 00\tcall\t0x140004090\n\
              1400060ab: e8 00 00 00 00\tcall\t0x140004090\n\
              1400060b0: ba 24 00 00 00\tmov\tedx, 0x24\n\
              1400060b5: e8 00 00 00 00\tcall\t0x1400040a0\n\
              1400060ba: 0f 20 e0\tmov\trax, cr4\n\
              1400060bd: 48 25 7f ff ff ff\tand\trax, -0x81\n\
              1400060c3: 0f 22 e0\tmov\tcr4, rax\n\
              1400060c6: 0f 22 d8\tmov\tcr3, rax\n\
              1400060c9: 0f 20 c0\tmov\trax, cr0\n\
              1400060cc: 48 0d 00 00 01 00\tor\trax, 0x10000\n\
              1400060d2: 0f 22 c0\tmov\tcr0, rax\n\
              1400060d5: a9 00 00 01 00\ttest\teax, 0x10000\n\
              1400060da: b9 80 00 00 c0\tmov\tecx, 0xc0000080\n\
              1400060df: 0f 32\trdmsr\n\
              1400060e1: a9 00 08 00 00\ttest\teax, 0x800\n\
              1400060e6: c3\tret\n\
              1400060e7: e8 00 00 00 00\tcall\t0x1400040b0\n\
              1400060ec: 0f 0b\tud2\n\
              140006200: e8 00 00 00 00\tcall\t0x1400040c0\n\
              140006205: e8 00 00 00 00\tcall\t0x1400040d0\n\
              14000620a: ba 02 00 00 00\tmov\tedx, 0x2\n\
              14000620f: e8 00 00 00 00\tcall\t0x1400040e0\n\
              140006214: 48 83 3c c6 00\tcmp\tqword ptr [rsi + 8*rax], 0x0\n\
              140006219: 49 83 3c c7 00\tcmp\tqword ptr [r15 + 8*rax], 0x0\n\
              14000621e: 48 83 7c c6 08 00\tcmp\tqword ptr [rsi + 8*rax + 0x8], 0x0\n\
              140006224: 49 83 7c c7 08 00\tcmp\tqword ptr [r15 + 8*rax + 0x8], 0x0\n\
              14000622a: 48 3d 00 02 00 00\tcmp\trax, 0x200\n\
              140006230: ba 02 00 00 00\tmov\tedx, 0x2\n\
              140006235: e8 00 00 00 00\tcall\t0x1400040f0\n\
              14000623a: e8 00 00 00 00\tcall\t0x140006600\n\
              14000623f: e8 00 00 00 00\tcall\t0x140006400\n\
              140006244: e8 00 00 00 00\tcall\t0x140004130\n\
              140006249: e8 00 00 00 00\tcall\t0x140004140\n\
              14000624e: c7 46 34 7f 00 00 00\tmov\tdword ptr [rsi + 0x34], 0x7f\n\
              140006255: 48 3d 80 c3 c9 01\tcmp\trax, 0x1c9c380\n\
              14000625b: 40 f6 c7 7f\ttest\tdil, 0x7f\n\
              14000625f: e8 00 00 00 00\tcall\t0x140004150\n\
              140006264: c3\tret\n\
              140006265: e8 00 00 00 00\tcall\t0x1400040b0\n\
              14000626a: 0f 0b\tud2\n\
              140006400: e8 00 00 00 00\tcall\t0x140004160\n\
              140006405: ba 07 00 00 00\tmov\tedx, 0x7\n\
              14000640a: e8 00 00 00 00\tcall\t0x1400040e0\n\
              14000640f: e8 00 00 00 00\tcall\t0x140004170\n\
              140006414: ba 01 00 00 00\tmov\tedx, 0x1\n\
              140006419: e8 00 00 00 00\tcall\t0x140004180\n\
              14000641e: 66 41 b8 02 00\tmov\tr8w, 0x2\n\
              140006423: e8 00 00 00 00\tcall\t0x140004190\n\
              140006428: e8 00 00 00 00\tcall\t0x1400041a0\n\
              14000642d: e8 00 00 00 00\tcall\t0x1400041a0\n\
              140006432: e8 00 00 00 00\tcall\t0x1400041b0\n\
              140006437: e8 00 00 00 00\tcall\t0x1400041c0\n\
              14000643c: 48 83 fe 15\tcmp\trsi, 0x15\n\
              140006440: e8 00 00 00 00\tcall\t0x1400041d0\n\
              140006445: 66 c7 44 24 48 02 00\tmov\tword ptr [rsp + 0x48], 0x2\n\
              14000644c: e8 00 00 00 00\tcall\t0x1400041e0\n\
              140006451: 49 81 ff 00 01 00 00\tcmp\tr15, 0x100\n\
              140006458: e8 00 00 00 00\tcall\t0x1400041f0\n\
              14000645d: e8 00 00 00 00\tcall\t0x1400041f0\n\
              140006462: e8 00 00 00 00\tcall\t0x140004200\n\
              140006467: e8 00 00 00 00\tcall\t0x140004200\n\
              14000646c: 48 81 fd 00 02 00 00\tcmp\trbp, 0x200\n\
              140006473: ba 07 00 00 00\tmov\tedx, 0x7\n\
              140006478: e8 00 00 00 00\tcall\t0x1400040f0\n\
              14000647d: 0f ae f0\tmfence\n\
              140006480: b8 01 00 00 00\tmov\teax, 0x1\n\
              140006485: c3\tret\n\
              140006486: e8 00 00 00 00\tcall\t0x140004210\n\
              14000648b: 0f 0b\tud2\n\
              140006600: 48 81 e9 00 00 01 00\tsub\trcx, 0x10000\n\
              140006607: 48 05 00 00 01 00\tadd\trax, 0x10000\n\
              14000660d: e8 00 00 00 00\tcall\t0x140004160\n\
              140006612: ba 08 00 00 00\tmov\tedx, 0x8\n\
              140006617: e8 00 00 00 00\tcall\t0x1400040e0\n\
              14000661c: 49 81 e4 00 f0 ff ff\tand\tr12, -0x1000\n\
              140006623: e8 00 00 00 00\tcall\t0x140004230\n\
              140006628: e8 00 00 00 00\tcall\t0x140004240\n\
              14000662d: 45 31 c0\txor\tr8d, r8d\n\
              140006630: e8 00 00 00 00\tcall\t0x140004250\n\
              140006635: e8 00 00 00 00\tcall\t0x140004260\n\
              14000663a: e8 00 00 00 00\tcall\t0x140004270\n\
              14000663f: e8 00 00 00 00\tcall\t0x140004240\n\
              140006644: 41 b0 01\tmov\tr8b, 0x1\n\
              140006647: e8 00 00 00 00\tcall\t0x140004250\n\
              14000664c: ba 01 00 00 00\tmov\tedx, 0x1\n\
              140006651: e8 00 00 00 00\tcall\t0x140004180\n\
              140006656: 66 41 b8 01 00\tmov\tr8w, 0x1\n\
              14000665b: e8 00 00 00 00\tcall\t0x140004190\n\
              140006660: 66 c7 44 24 48 01 00\tmov\tword ptr [rsp + 0x48], 0x1\n\
              140006667: 31 d2\txor\tedx, edx\n\
              140006669: 41 b0 10\tmov\tr8b, 0x10\n\
              14000666c: e8 00 00 00 00\tcall\t0x1400041e0\n\
              140006671: 49 81 ff 00 01 00 00\tcmp\tr15, 0x100\n\
              140006678: ba 08 00 00 00\tmov\tedx, 0x8\n\
              14000667d: e8 00 00 00 00\tcall\t0x1400040f0\n\
              140006682: c3\tret\n\
              140006683: e8 00 00 00 00\tcall\t0x1400040b0\n\
              140006688: 0f 0b\tud2\n\
              140006800: a8 10\ttest\tal, 0x10\n\
              140006802: 41 83 e4 fc\tand\tr12d, -0x4\n\
              140006806: 41 83 f8 11\tcmp\tr8d, 0x11\n\
              14000680a: b9 20 00 03 00\tmov\tecx, 0x30020\n\
              14000680f: 44 0f a3 c1\tbt\tecx, r8d\n\
              140006813: e8 00 00 00 00\tcall\t0x140004280\n\
              140006818: 66 41 85 44 1c 02\ttest\tword ptr [r12 + rbx + 0x2], ax\n\
              14000681e: e8 00 00 00 00\tcall\t0x140004290\n\
              140006823: 66 ba 07 00\tmov\tdx, 0x7\n\
              140006827: e8 00 00 00 00\tcall\t0x140004290\n\
              14000682c: 83 ff 2f\tcmp\tedi, 0x2f\n\
              14000682f: 41 be 00 01 00 00\tmov\tr14d, 0x100\n\
              140006835: 41 f6 c6 03\ttest\tr14b, 0x3\n\
              140006839: 83 fd 2f\tcmp\tebp, 0x2f\n\
              14000683c: e8 00 00 00 00\tcall\t0x1400042a0\n\
              140006841: 41 f7 d1\tnot\tr9d\n\
              140006844: 45 21 c8\tand\tr8d, r9d\n\
              140006847: 66 44 89 04 0a\tmov\tword ptr [rdx + rcx], r8w\n\
              14000684c: 41 83 f8 0f\tcmp\tr8d, 0xf\n\
              140006850: 41 83 f8 13\tcmp\tr8d, 0x13\n\
              140006854: 41 83 f8 1b\tcmp\tr8d, 0x1b\n\
              140006858: 66 85 04 0a\ttest\tword ptr [rdx + rcx], ax\n\
              14000685c: 48 81 f9 f9 0e 00 00\tcmp\trcx, 0xef9\n\
              140006863: 83 fd 30\tcmp\tebp, 0x30\n\
              140006866: c3\tret\n"
        );
        let p14b_rep = verify_micro_asmrefine_str(z3_path, &mref_p14b_full, mref_p14b_map, false)
            .map_err(|e| format!("FAIL [Phase 14B Micro-asmrefine clean control]: {e}"))?;
        if !p14b_rep.setup_paging_proved
            || !p14b_rep.seal_vtd_dmar_proved
            || !p14b_rep.nvme_tables_proved
            || !p14b_rep.igpu_slpt_proved
            || !p14b_rep.pci_walk_caps_proved
        {
            return Err(format!("FAIL [Phase 14B Micro-asmrefine clean flags]: {p14b_rep:?}"));
        }
        // G5c-N34: Dropping CR0.WP (`0x10000` -> `0x0`) in `setup_m2b_paging_and_pat` MUST be caught by Z3 (`sat`)!
        let mref_n34 = mref_p14b_full.replace(
            "1400060cc: 48 0d 00 00 01 00\tor\trax, 0x10000\n",
            "1400060cc: 48 0d 00 00 00 00\tor\trax, 0x0\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n34, mref_p14b_map, false).is_ok() {
            return Err("FAIL [G5c-N34 Micro-asmrefine]: dropped CR0.WP in setup_m2b_paging_and_pat was NOT caught by Z3!".into());
        }
        // G5c-N35: Ignoring post-seal VT-d FSTS fault check (`0x7f` -> `0x0`) in `seal_intel_vtd_and_unmap_dmar_into` MUST be caught by Z3 (`sat`)!
        let mref_n35 = mref_p14b_full.replace(
            "14000625b: 40 f6 c7 7f\ttest\tdil, 0x7f\n",
            "14000625b: 40 f6 c7 00\ttest\tdil, 0x0\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n35, mref_p14b_map, false).is_ok() {
            return Err("FAIL [G5c-N35 Micro-asmrefine]: dropped post-seal FSTS fault check in seal_intel_vtd_and_unmap_dmar_into was NOT caught by Z3!".into());
        }
        // G5c-N36: Truncating 256-slot requester audit (`0x100` -> `0x80`) in `nvme_tables` MUST be caught by Z3 (`sat`)!
        let mref_n36 = mref_p14b_full.replace(
            "140006451: 49 81 ff 00 01 00 00\tcmp\tr15, 0x100\n",
            "140006451: 49 81 ff 80 00 00 00\tcmp\tr15, 0x80\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n36, mref_p14b_map, false).is_ok() {
            return Err("FAIL [G5c-N36 Micro-asmrefine]: half-audited 128-slot context table in nvme_tables was NOT caught by Z3!".into());
        }
        // G5c-N37: Making iGPU framebuffer DMA-writable (`xor r8d, r8d` -> `mov r8b, 0x1`) in `build_and_audit_igpu_slpt` MUST be caught by Z3 (`sat`)!
        let mref_n37 = mref_p14b_full.replace(
            "14000662d: 45 31 c0\txor\tr8d, r8d\n",
            "14000662d: 41 b0 01\tmov\tr8b, 0x1\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n37, mref_p14b_map, false).is_ok() {
            return Err("FAIL [G5c-N37 Micro-asmrefine]: writable iGPU framebuffer in build_and_audit_igpu_slpt was NOT caught by Z3!".into());
        }
        // G5c-N38: Dropping MSI-X bit 17 (`0x30020` -> `0x10020`) in `pci_walk_caps` MUST be caught by Z3 (`sat`)!
        let mref_n38 = mref_p14b_full.replace(
            "14000680a: b9 20 00 03 00\tmov\tecx, 0x30020\n",
            "14000680a: b9 20 00 01 00\tmov\tecx, 0x10020\n",
        );
        if verify_micro_asmrefine_str(z3_path, &mref_n38, mref_p14b_map, false).is_ok() {
            return Err("FAIL [G5c-N38 Micro-asmrefine]: dropped MSI-X capability check in pci_walk_caps was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N34/N35/N36/N37/N38] Z3 QF_BV proved Phase 14B paging/VT-d/PCI controls unsat and rejected dropped CR0.WP, ignored FSTS fault, half-audited NVMe context, writable iGPU FB, & dropped MSI-X cap.");

        // Wave-3 Z3 `QF_BV` `Micro-asmrefine` `.kpti` positive + negative controls (`G5c-N39`, `G5c-N40`)!
        let mref_kpti_map = concat!(
            "Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0005:00000000       __kpti_start               0000000140002000 f\n",
            " 0005:00000010       kpti_prod_run_user         0000000140002010 f\n",
            " 0005:00000100       isr_prod_syscall           0000000140002100 f\n",
            " 0005:00000110       isr_spurious               0000000140002110 f\n",
            " 0005:00000130       kpti_isr_common            0000000140002130 f\n",
            " 0005:00000400       __kpti_end                 0000000140002400 f\n",
        );
        let mref_kpti_good = format!(
            "{}\n{}",
            mref_clean_disasm,
            concat!(
                "140002000: b8 07 00 00 00\tmov\teax, 0x7\n",
                "140002005: 31 d2\txor\tedx, edx\n",
                "140002007: 49 0f ae 2a\txrstor64\t[r10]\n",
                "14000200b: c3\tret\n",
                "140002010: fa\tcli\n",
                "140002011: 53\tpush\trbx\n",
                "140002012: 55\tpush\trbp\n",
                "140002013: 57\tpush\trdi\n",
                "140002014: 56\tpush\trsi\n",
                "140002015: 41 54\tpush\tr12\n",
                "140002017: 41 55\tpush\tr13\n",
                "140002019: 41 56\tpush\tr14\n",
                "14000201b: 41 57\tpush\tr15\n",
                "14000201d: 49 89 22\tmov\tqword ptr [r10], rsp\n",
                "140002020: 49 89 4a 08\tmov\tqword ptr [r10 + 0x8], rcx\n",
                "140002024: 49 c7 42 18 01 00 00 00\tmov\tqword ptr [r10 + 0x18], 0x1\n",
                "14000202c: 49 8d a2 00 10 00 00\tlea\trsp, [r10 + 0x1000]\n",
                "140002033: 6a 2b\tpush\t0x2b\n",
                "140002035: ff 71 10\tpush\tqword ptr [rcx + 0x10]\n",
                "140002038: 48 8b 41 18\tmov\trax, qword ptr [rcx + 0x18]\n",
                "14000203c: 25 d5 0c 00 00\tand\teax, 0xcd5\n",
                "140002041: 0d 02 02 00 00\tor\teax, 0x202\n",
                "140002046: 50\tpush\trax\n",
                "140002047: 6a 33\tpush\t0x33\n",
                "140002049: ff 71 08\tpush\tqword ptr [rcx + 0x8]\n",
                "14000204c: 4c 8b 51 20\tmov\tr10, qword ptr [rcx + 0x20]\n",
                "140002050: e8 ab ff ff ff\tcall\t0x140002000\n",
                "140002055: 31 c0\txor\teax, eax\n",
                "140002057: 66 8e d8\tmov\tds, ax\n",
                "14000205a: 66 8e c0\tmov\tes, ax\n",
                "14000205d: 66 8e e0\tmov\tfs, ax\n",
                "140002060: 66 8e e8\tmov\tgs, ax\n",
                "140002063: ff 71 30\tpush\tqword ptr [rcx + 0x30]\n",
                "140002066: ff 71 40\tpush\tqword ptr [rcx + 0x40]\n",
                "140002069: 48 8b 01\tmov\trax, qword ptr [rcx]\n",
                "14000206c: 48 f7 41 28 01 00 00 00\ttest\tqword ptr [rcx + 0x28], 0x1\n",
                "140002074: 74 0e\tje\t0x140002084\n",
                "140002076: 0f 22 d8\tmov\tcr3, rax\n",
                "140002079: 59\tpop\trcx\n",
                "14000207a: 58\tpop\trax\n",
                "14000207b: 0f 00 2d 00 00 00 00\tverw\tword ptr [rip + 0x0]\n",
                "140002082: 48 cf\tiretq\n",
                "140002084: 0f 22 d8\tmov\tcr3, rax\n",
                "140002087: 59\tpop\trcx\n",
                "140002088: 58\tpop\trax\n",
                "140002089: 48 cf\tiretq\n",
                "140002100: fc\tcld\n",
                "140002101: 0f 01 ca\tclac\n",
                "140002104: 6a 00\tpush\t0x0\n",
                "140002106: 68 80 00 00 00\tpush\t0x80\n",
                "14000210b: eb 23\tjmp\t0x140002130\n",
                "140002110: fc\tcld\n",
                "140002111: 0f 01 ca\tclac\n",
                "140002114: 48 f7 44 24 08 03 00 00 00\ttest\tqword ptr [rsp + 0x8], 0x3\n",
                "14000211d: 74 07\tje\t0x140002126\n",
                "14000211f: 0f 00 2d 00 00 00 00\tverw\tword ptr [rip + 0x0]\n",
                "140002126: 48 cf\tiretq\n",
                "140002130: 48 f7 44 24 18 03 00 00 00\ttest\tqword ptr [rsp + 0x18], 0x3\n",
                "140002139: 0f 84 c1 00 00 00\tje\t0x140002200\n",
                "14000213f: 49 8b 82 80 01 00 00\tmov\trax, qword ptr [r10 + 0x180]\n",
                "140002146: 0f 22 d8\tmov\tcr3, rax\n",
                "140002149: 48 83 f8 02\tcmp\trax, 0x2\n",
                "14000214d: 48 83 f8 08\tcmp\trax, 0x8\n",
                "140002151: 48 83 f8 12\tcmp\trax, 0x12\n",
                "140002155: b8 07 00 00 00\tmov\teax, 0x7\n",
                "14000215a: 31 d2\txor\tedx, edx\n",
                "14000215c: 49 0f ae 22\txsave64\t[r10]\n",
                "140002160: e8 9b fe ff ff\tcall\t0x140002000\n",
                "140002165: 31 c0\txor\teax, eax\n",
                "140002167: 49 8d ba 80 0f 00 00\tlea\trdi, [r10 + 0xf80]\n",
                "14000216e: b9 10 00 00 00\tmov\tecx, 0x10\n",
                "140002173: f3 48 ab\trep\tstosq\tqword ptr es:[rdi], rax\n",
                "140002176: 49 8b 22\tmov\trsp, qword ptr [r10]\n",
                "140002179: 49 c7 02 00 00 00 00\tmov\tqword ptr [r10], 0x0\n",
                "140002180: 49 c7 42 08 00 00 00 00\tmov\tqword ptr [r10 + 0x8], 0x0\n",
                "140002188: 49 c7 42 18 00 00 00 00\tmov\tqword ptr [r10 + 0x18], 0x0\n",
                "140002190: 31 d2\txor\tedx, edx\n",
                "140002192: 45 31 c0\txor\tr8d, r8d\n",
                "140002195: 45 31 c9\txor\tr9d, r9d\n",
                "140002198: 45 31 d2\txor\tr10d, r10d\n",
                "14000219b: 45 31 db\txor\tr11d, r11d\n",
                "14000219e: b9 10 00 00 00\tmov\tecx, 0x10\n",
                "1400021a3: e8 07 00 00 00\tcall\t0x1400021af\n",
                "1400021a8: f3 90\tpause\n",
                "1400021aa: 0f ae e8\tlfence\n",
                "1400021ad: eb f9\tjmp\t0x1400021a8\n",
                "1400021af: e8 07 00 00 00\tcall\t0x1400021bb\n",
                "1400021b4: f3 90\tpause\n",
                "1400021b6: 0f ae e8\tlfence\n",
                "1400021b9: eb f9\tjmp\t0x1400021b4\n",
                "1400021bb: 48 83 c4 10\tadd\trsp, 0x10\n",
                "1400021bf: ff c9\tdec\tecx\n",
                "1400021c1: 75 e0\tjne\t0x1400021a3\n",
                "1400021c3: 0f ae e8\tlfence\n",
                "1400021c6: 41 5f\tpop\tr15\n",
                "1400021c8: 41 5e\tpop\tr14\n",
                "1400021ca: 41 5d\tpop\tr13\n",
                "1400021cc: 41 5c\tpop\tr12\n",
                "1400021ce: 5e\tpop\trsi\n",
                "1400021cf: 5f\tpop\trdi\n",
                "1400021d0: 5d\tpop\trbp\n",
                "1400021d1: 5b\tpop\trbx\n",
                "1400021d2: c3\tret\n",
                "140002200: 48 cf\tiretq\n",
            )
        );
        let kpti_pos = verify_micro_asmrefine_str(z3_path, &mref_kpti_good, mref_kpti_map, false)?;
        if !kpti_pos.kpti_prod_run_user_proved || !kpti_pos.kpti_isr_common_proved {
            return Err(format!("FAIL [G5c-P35/36 Micro-asmrefine]: .kpti positive control failed: {kpti_pos:?}"));
        }
        // G5c-N39: Allowing Ring-3 IOPL=3 (`and eax, 0xcd5` -> `0x3cd5`) OR Ring-0 CS (`push 0x33` -> `0x08`) MUST be caught by Z3 (`sat`)!
        let mref_n39_iopl = mref_kpti_good.replacen("and\teax, 0xcd5", "and\teax, 0x3cd5", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n39_iopl, mref_kpti_map, false).is_ok() {
            return Err("FAIL [G5c-N39a Micro-asmrefine]: Ring-3 IOPL=3 leak in kpti_prod_run_user was NOT caught by Z3!".into());
        }
        let mref_n39_cs = mref_kpti_good.replacen("push\t0x33", "push\t0x08", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n39_cs, mref_kpti_map, false).is_ok() {
            return Err("FAIL [G5c-N39b Micro-asmrefine]: Ring-0 CS=0x08 in kpti_prod_run_user was NOT caught by Z3!".into());
        }
        // G5c-N40: Dropping `clac` from ISR stub OR weakening RSB stuff (`0x10` -> `0x4`) MUST be caught by Z3 (`sat`)!
        let mref_n40_clac = mref_kpti_good.replacen("140002101: 0f 01 ca\tclac", "140002101: 90\tnop", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n40_clac, mref_kpti_map, false).is_ok() {
            return Err("FAIL [G5c-N40a Micro-asmrefine]: dropped `clac` in ISR stub was NOT caught by Z3!".into());
        }
        let mref_n40_rsb = mref_kpti_good.replacen("14000219e: b9 10 00 00 00\tmov\tecx, 0x10", "14000219e: b9 04 00 00 00\tmov\tecx, 0x4", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n40_rsb, mref_kpti_map, false).is_ok() {
            return Err("FAIL [G5c-N40b Micro-asmrefine]: 8-entry partial RSB stuff in kpti_isr_common was NOT caught by Z3!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N39/N40] Z3 QF_BV proved .kpti Ring-3/Ring-0 transitions unsat and rejected IOPL=3 leak, Ring-0 CS=0x08, dropped ISR `clac`, & partial RSB stuff.");

        // G5c-P37 / N41a / N41b: Phase 18C `Poly1305State::finalize` branchless CT positive + negative controls!
        let mref_poly_map = concat!(
            " Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       _RNvMNtCs1234_13aead_chacha2013Poly1305State8finalize 0000000140001400 f\n",
            " 0001:00001500       after_poly                 0000000140001500 f\n",
        );
        let mref_poly_good = format!(
            "{mref_clean_disasm}\n{}",
            concat!(
                "140001400: 8b 01\tmov\teax, dword ptr [rcx]\n",
                "140001402: 8b 51 04\tmov\tedx, dword ptr [rcx + 4]\n",
                "140001405: 8b 49 08\tmov\tecx, dword ptr [rcx + 8]\n",
                "140001408: 41 89 c0\tmov\tr8d, eax\n",
                "14000140b: 41 c1 e8 1a\tshr\tr8d, 0x1a\n",
                "14000140f: 25 ff ff ff 03\tand\teax, 0x3ffffff\n",
                "140001414: 44 01 c2\tadd\tedx, r8d\n",
                "140001417: 89 d1\tmov\tecx, edx\n",
                "140001419: c1 e9 1a\tshr\tecx, 0x1a\n",
                "14000141c: 81 e2 ff ff ff 03\tand\tedx, 0x3ffffff\n",
                "140001422: 8d 44 00 05\tlea\teax, [rax + 5]\n",
                "140001426: 89 c8\tmov\teax, ecx\n",
                "140001428: c1 e8 02\tshr\teax, 0x2\n",
                "14000142b: 83 e8 01\tsub\teax, 0x1\n",
                "14000142e: f7 d0\tnot\teax\n",
                "140001430: 21 c2\tand\tedx, eax\n",
                "140001432: 09 c8\tor\teax, ecx\n",
                "140001434: c3\tret\n",
            )
        );
        let poly_pos = verify_micro_asmrefine_str(z3_path, &mref_poly_good, mref_poly_map, false)?;
        if !poly_pos.poly1305_finalize_proved {
            return Err(format!("FAIL [G5c-P37 Micro-asmrefine]: Poly1305State::finalize positive control failed: {poly_pos:?}"));
        }
        let mref_n41_je = mref_poly_good.replacen("140001432: 09 c8\tor\teax, ecx", "140001432: 74 02\tje\t0x140001436", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n41_je, mref_poly_map, false).is_ok() {
            return Err("FAIL [G5c-N41a Micro-asmrefine]: conditional branch `je` in Poly1305State::finalize was NOT caught!".into());
        }
        let mref_n41_ud2 = mref_poly_good.replacen("140001432: 09 c8\tor\teax, ecx", "140001432: 0f 0b\tud2\t", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n41_ud2, mref_poly_map, false).is_ok() {
            return Err("FAIL [G5c-N41b Micro-asmrefine]: overflow trap `ud2` in Poly1305State::finalize was NOT caught!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N41] Z3 QF_BV proved Poly1305State::finalize branchless CT unsat and rejected `je` branch & `ud2` overflow trap.");

        // Phase 18D Proof #38 (`stage_prod_domain_mp`) positive control + 3 Z3 negative mutants (`G5c-N42a/b/c`)
        // plus Ring-3 bundle disassembler negative controls (`P18D-N1..N4`)!
        let mref_mp_map = concat!(
            " Preferred load address is 0000000140000000\n",
            " 0001:00001000       hal_explicit_zero          0000000140001000 f\n",
            " 0001:00001100       hal_scrub_stack_below      0000000140001100 f\n",
            " 0001:00001200       ct_eq_32                   0000000140001200 f\n",
            " 0001:00001300       ct_eq_16                   0000000140001300 f\n",
            " 0001:00001400       memset                     0000000140001400 f\n",
            " 0001:00001420       _RNvCs1_10hw_seal_v228parse_and_validate_r3b1_pure 0000000140001420 f\n",
            " 0001:00001430       _RNvCs1_10hw_seal_v227r3_mp_dom_arena_bounds_pure 0000000140001430 f\n",
            " 0001:00001440       _RNvNtCs1_10kernel_hal9prod_kpti20scrub_prod_mp_domain 0000000140001440 f\n",
            " 0001:00001460       _RNvNtCs1_10kernel_hal9prod_kpti20map_mp_segment_pages 0000000140001460 f\n",
            " 0001:000014a0       _RNvNtCs1_10kernel_hal9prod_kpti25audit_prod_mp_domain_pml4 00000001400014a0 f\n",
            " 0001:00001500       _RNvNtCs1_10kernel_hal9prod_kpti21reset_prod_xsave_area 0000000140001500 f\n",
            " 0001:00001600       _RNvNtCs1_10kernel_hal9prod_kpti20stage_prod_domain_mp 0000000140001600 f\n",
            " 0001:00001800       after_stage_mp             0000000140001800 f\n",
        );
        let mref_mp_good = format!(
            "{mref_clean_disasm}\n{}",
            concat!(
                "140001500: 56\tpush\trsi\n",
                "140001501: 57\tpush\trdi\n",
                "140001502: 53\tpush\trbx\n",
                "140001503: 48 83 ec 20\tsub\trsp, 0x20\n",
                "140001507: 48 89 cf\tmov\trdi, rcx\n",
                "14000150a: 48 c1 e7 0c\tshl\trdi, 0xc\n",
                "14000150e: 48 8d 1d eb ea 13 00\tlea\trbx, [rip + 0x13eaeb] # 0x140140000\n",
                "140001515: 48 8d 34 3b\tlea\trsi, [rbx + rdi]\n",
                "140001519: ba 00 10 00 00\tmov\tedx, 0x1000\n",
                "14000151e: 48 89 f1\tmov\trcx, rsi\n",
                "140001521: e8 da fa ff ff\tcall\t0x140001000\n",
                "140001526: 66 c7 04 1f 7f 03\tmov\tword ptr [rdi + rbx], 0x37f\n",
                "14000152c: c7 44 1f 18 c0 9f 00 00\tmov\tdword ptr [rdi + rbx + 0x18], 0x9fc0\n",
                "140001534: 48 c7 84 1f 00 02 00 00 07 00 00 00\tmov\tqword ptr [rdi + rbx + 0x200], 0x7\n",
                "140001540: 48 c7 84 1f 08 02 00 00 00 00 00 00\tmov\tqword ptr [rdi + rbx + 0x208], 0x0\n",
                "14000154c: 31 c0\txor\teax, eax\n",
                "14000154e: 48 8d 0d 00 10 00 00\tlea\trcx, [rip + 0x1000] # 0x140002555\n",
                "140001555: 48 83 f8 19\tcmp\trax, 0x19\n",
                "140001559: 77 09\tja\t0x140001564\n",
                "14000155b: 48 63 14 81\tmovsxd\trdx, dword ptr [rcx + 4*rax]\n",
                "14000155f: 48 01 ca\tadd\trdx, rcx\n",
                "140001562: ff e2\tjmp\trdx\n",
                "140001564: 48 3d 00 02 00 00\tcmp\trax, 0x200\n",
                "14000156a: 75 04\tjne\t0x140001570\n",
                "14000156c: b2 07\tmov\tdl, 0x7\n",
                "14000156e: eb 12\tjmp\t0x140001582\n",
                "140001570: 31 d2\txor\tedx, edx\n",
                "140001572: b2 7f\tmov\tdl, 0x7f\n",
                "140001574: b2 03\tmov\tdl, 0x3\n",
                "140001576: b2 c0\tmov\tdl, -0x40\n",
                "140001578: b2 9f\tmov\tdl, -0x61\n",
                "140001582: 44 0f b6 04 06\tmovzx\tr8d, byte ptr [rsi + rax]\n",
                "140001587: 41 38 d0\tcmp\tr8b, dl\n",
                "14000158a: 75 0c\tjne\t0x140001598\n",
                "14000158c: 48 3d 3f 03 00 00\tcmp\trax, 0x33f\n",
                "140001592: 48 8d 40 01\tlea\trax, [rax + 0x1]\n",
                "140001596: 75 bd\tjne\t0x140001555\n",
                "140001598: 41 38 d0\tcmp\tr8b, dl\n",
                "14000159b: 0f 94 c0\tsete\tal\n",
                "14000159e: 48 83 c4 20\tadd\trsp, 0x20\n",
                "1400015a2: 5b\tpop\trbx\n",
                "1400015a3: 5f\tpop\trdi\n",
                "1400015a4: 5e\tpop\trsi\n",
                "1400015a5: c3\tret\n",
                "140001600: 48 8d 47 f0\tlea\trax, [rdi - 0x10]\n",
                "140001604: 48 83 f8 f2\tcmp\trax, -0xe\n",
                "140001608: 0f 82 80 00 00 00\tjb\t0x14000168e\n",
                "14000160e: e8 0d fe ff ff\tcall\t0x140001420\n",
                "140001610: e8 1b fe ff ff\tcall\t0x140001430\n",
                "140001613: e8 28 fe ff ff\tcall\t0x140001440\n",
                "140001618: e8 e3 fd ff ff\tcall\t0x140001400\n",
                "14000161d: e8 3e fe ff ff\tcall\t0x140001460\n",
                "140001622: 41 80 f9 06\tcmp\tr9b, 0x6\n",
                "140001626: 72 f5\tjb\t0x14000161d\n",
                "140001628: 49 8d 86 27 30 00 00\tlea\trax, [r14 + 0x3027]\n",
                "14000162f: 49 89 86 00 20 00 00\tmov\tqword ptr [r14 + 0x2000], rax\n",
                "140001636: 48 83 c8 27\tor\trax, 0x27\n",
                "14000163a: 49 89 86 00 10 00 00\tmov\tqword ptr [r14 + 0x1000], rax\n",
                "140001641: 48 83 c8 27\tor\trax, 0x27\n",
                "140001645: 49 89 46 10\tmov\tqword ptr [r14 + 0x10], rax\n",
                "140001649: 0f 20 d8\tmov\trax, cr3\n",
                "14000164c: 0f 22 d8\tmov\tcr3, rax\n",
                "14000164f: e8 ac fe ff ff\tcall\t0x140001500\n",
                "140001654: e8 47 fe ff ff\tcall\t0x1400014a0\n",
                "140001659: 48 c7 41 18 02 02 00 00\tmov\tqword ptr [rcx + 0x18], 0x202\n",
                "140001661: 40 b5 01\tmov\tbpl, 0x1\n",
                "140001664: eb 05\tjmp\t0x14000166b\n",
                "140001666: e8 d5 fd ff ff\tcall\t0x140001440\n",
                "14000166b: c3\tret\n",
            )
        );
        let mp_pos = verify_micro_asmrefine_str(z3_path, &mref_mp_good, mref_mp_map, false)?;
        if !mp_pos.stage_domain_mp_proved {
            return Err(format!("FAIL [G5c-P38 Micro-asmrefine]: stage_prod_domain_mp positive control failed: {mp_pos:?}"));
        }
        let mref_n42_no_audit = mref_mp_good.replacen("140001654: e8 47 fe ff ff\tcall\t0x1400014a0\n", "", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n42_no_audit, mref_mp_map, false).is_ok() {
            return Err("FAIL [G5c-N42a Micro-asmrefine]: omitted audit_prod_mp_domain_pml4 was NOT caught!".into());
        }
        let mref_n42_dom1 = mref_mp_good.replacen("140001604: 48 83 f8 f2\tcmp\trax, -0xe", "140001604: 48 83 f8 f1\tcmp\trax, -0xf", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n42_dom1, mref_mp_map, false).is_ok() {
            return Err("FAIL [G5c-N42b Micro-asmrefine]: weakened dom<2 guard allowing Dom 1 Factotum was NOT caught by Z3!".into());
        }
        let mref_n42_nocr3 = mref_mp_good.replacen("14000164c: 0f 22 d8\tmov\tcr3, rax\n", "", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n42_nocr3, mref_mp_map, false).is_ok() {
            return Err("FAIL [G5c-N42c Micro-asmrefine]: missing CR3 TLB flush in stage_prod_domain_mp was NOT caught!".into());
        }
        let mref_n42_no_arena = mref_mp_good.replacen("140001610: e8 1b fe ff ff\tcall\t0x140001430\n", "", 1);
        if verify_micro_asmrefine_str(z3_path, &mref_n42_no_arena, mref_mp_map, false).is_ok() {
            return Err("FAIL [G5c-N42d Micro-asmrefine]: omitted r3_mp_dom_arena_bounds_pure in stage_prod_domain_mp was NOT caught!".into());
        }
        println!("  PASS [Micro-asmrefine G5c-N42] Z3 QF_BV proved stage_prod_domain_mp unsat and rejected omitted audit, weakened Dom 1 guard, omitted CR3 flush, & omitted arena bounds check.");

        let r3_good = "100001000: 31 c0\txor\teax, eax\n100001002: cd 80\tint\t0x80\n";
        let r3_cnt = crate::gates::audit_r3_bundle_disasm_str(r3_good)?;
        if r3_cnt != 2 {
            return Err(format!("FAIL [P18D-P0]: expected 2 audited R3 insns, got {r3_cnt}"));
        }
        for (tag, bad) in [
            ("P18D-N1(SIMD)", "100001000: 66 0f 6f c1\tmovdqa\txmm0, xmm1\n100001004: cd 80\tint\t0x80\n"),
            ("P18D-N2(priv)", "100001000: 0f 30\twrmsr\t\n100001002: cd 80\tint\t0x80\n"),
            ("P18D-N3(chkstk)", "0000000100001000 <__chkstk>:\n100001000: cd 80\tint\t0x80\n"),
            ("P18D-N4(no_int80)", "100001000: 31 c0\txor\teax, eax\n100001002: c3\tret\n"),
        ] {
            if crate::gates::audit_r3_bundle_disasm_str(bad).is_ok() {
                return Err(format!("FAIL [{tag}]: Ring-3 bundle disasm audit failed to reject bad payload!"));
            }
        }
        println!("  PASS [P18D-N1..N4] Ring-3 bundle auditor accepted clean int 0x80 payload and rejected SIMD, wrmsr, __chkstk, and missing int 0x80.");

        // Real .efi compilation for Gate 5 SSE plant & Gate 6 .pdata ceiling plant
        let efi_src = tdir.join("efi_test.rs");
        fs::write(
            &efi_src,
            concat!(
                "#![no_std]\n#![no_main]\n",
                "#[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! { loop {} }\n",
                "#[allow(suspicious_runtime_symbol_definitions)]\n#[no_mangle]\n",
                "pub unsafe extern \"C\" fn memset(dst: *mut u8, val: i32, n: usize) -> *mut u8 {\n",
                "    let mut i = 0; while i < n { *dst.add(i) = val as u8; i += 1; } dst\n}\n",
                "#[inline(never)]\nfn work(x: u64) -> u64 {\n",
                "    let mut buf = [0u64; 64];\n",
                "    buf[(x & 63) as usize] = x.wrapping_add(1);\n",
                "    core::hint::black_box(&buf);\n    buf[0]\n}\n",
                "#[no_mangle]\npub extern \"efiapi\" fn efi_main(_h: usize, _st: usize) -> usize { work(3) as usize }\n"
            ),
        )
        .map_err(|e| e.to_string())?;

        let sysroot_str = lock.sysroot_dir.to_string_lossy().into_owned();
        let base_args: Vec<String> = [
            "--sysroot", sysroot_str.as_str(),
            "--edition", "2021",
            "--target", "x86_64-pc-windows-msvc",
            "-C", "panic=abort",
            "-C", "overflow-checks=on",
            "-C", "opt-level=2",
            "-C", "linker=rust-lld",
            "-C", "linker-flavor=lld-link",
            "-C", "link-arg=/subsystem:efi_application",
            "-C", "link-arg=/entry:efi_main",
            "-C", "link-arg=/nodefaultlib",
            "-C", "link-arg=/Brepro",
            "-C", "link-arg=/DEBUG:NONE",
        ]
        .iter()
        .map(|s| (*s).to_string())
        .collect();

        // (a) SSE-leaking .efi MUST be caught by Gate 5
        let sse_efi = tdir.join("sse_plant.efi");
        let mut sse_args = base_args.clone();
        sse_args.push(efi_src.to_string_lossy().into_owned());
        sse_args.push("-o".into());
        sse_args.push(sse_efi.to_string_lossy().into_owned());
        let p_sse = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &sse_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if p_sse.exit_code != Some(0) {
            return Err(format!("failed building sse_plant.efi: {}", p_sse.stderr));
        }
        let sse_audit = audit_efi_disasm(lock, &sse_efi, 0, false)?;
        if sse_audit.simd_hits.is_empty() {
            return Err("FAIL [Gate 5 SSE .efi plant]: got 0 hits!".into());
        }

        // (b) Clean -sse,-sse2 .efi MUST pass Gate 5, Gate 5b, and Gate 6 (and fail Gate 6 at 256B ceiling)
        let clean_efi = tdir.join("clean.efi");
        let mut clean_args = base_args;
        clean_args.extend(
            [
                "-C", "target-feature=-sse,-sse2",
                "-C", "no-vectorize-loops",
                "-C", "no-vectorize-slp",
            ]
            .iter()
            .map(|s| (*s).to_string()),
        );
        let clean_map = tdir.join("clean.map");
        clean_args.extend(["-C".into(), format!("link-arg=/map:{}", clean_map.display())]);
        clean_args.push(efi_src.to_string_lossy().into_owned());
        clean_args.push("-o".into());
        clean_args.push(clean_efi.to_string_lossy().into_owned());
        let p_cln = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &clean_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if p_cln.exit_code != Some(0) {
            return Err(format!("failed building clean.efi: {}", p_cln.stderr));
        }
        let clean_audit = audit_efi_disasm(lock, &clean_efi, 0, false)?;
        if !clean_audit.simd_hits.is_empty() || !clean_audit.banned_priv_hits.is_empty() {
            return Err(format!("FAIL [Gate 5/5b clean.efi]: {clean_audit:?}"));
        }
        let st_ok = inspect_efi_stack(&clean_efi, 4096)?;
        let st_fail = inspect_efi_stack(&clean_efi, 256)?;
        let map = fs::read_to_string(&clean_map).map_err(|e| e.to_string())?;
        let frames = crate::gates::largest_frames(&st_ok, &map)?;
        if !matches!(frames.first(), Some((_, bytes, name)) if *bytes >= 512 && name.contains("work")) {
            return Err(format!("FAIL [Gate 6a]: expected work's 512-byte array in {frames:?}"));
        }
        // A nearby symbol is insufficient when the function start is missing.
        let missing = map.lines().filter(|l| !l.contains("work")).collect::<Vec<_>>().join("\n");
        if crate::gates::largest_frames(&st_ok, &missing).is_ok() {
            return Err("FAIL [Gate 6a]: accepted missing function symbol".into());
        }
        if !st_ok.violations.is_empty() || st_ok.entry_count == 0 || st_fail.violations.is_empty() {
            return Err(format!("FAIL [Gate 6 .pdata]: ok={st_ok:?} fail={st_fail:?}"));
        }
        // Gate 6b static full-call-graph stack reachability positive + negative controls:
        // (1) Real `clean.efi`: `efi_main -> work` cumulative depth >= 520B (rejected at 500B).
        let cg_clean_ok = inspect_efi_callgraph_stack(
            lock, &clean_efi, &clean_map, &st_ok, "efi_main", None, 4096, 4096, true,
        )?;
        let cg_clean_fail = inspect_efi_callgraph_stack(
            lock, &clean_efi, &clean_map, &st_ok, "efi_main", None, 500, 500, true,
        )?;
        if !cg_clean_ok.violations.is_empty()
            || cg_clean_ok.max_non_panic_bytes < 520
            || cg_clean_fail.violations.is_empty()
        {
            return Err(format!(
                "FAIL [Gate 6b clean.efi]: ok={cg_clean_ok:?} fail={cg_clean_fail:?}"
            ));
        }
        // (2) Synthetic cumulative-overflow negative control: 3 frames each 3000B (<= 4096B individually!)
        //     chained `fn_a -> fn_b -> fn_c` = 3000 + 8 + 3000 + 8 + 3000 = 9016B > 8600B MUST FAIL!
        let cg_map = concat!(
            " Preferred load address is 0000000140000000\n",
            " 0001:00000000       fn_a                       0000000140001000     a.o\n",
            " 0001:00000020       fn_b                       0000000140001020     b.o\n",
            " 0001:00000040       fn_c                       0000000140001040     c.o\n",
        );
        let cg_ranges = &[(0x1000u32, 0x1020u32, 3000u32), (0x1020, 0x1040, 3000), (0x1040, 0x1060, 3000)];
        let cg_dis_chain = concat!(
            "140001000: e8 1b 00 00 00\tcall\t0x140001020\n",
            "140001005: c3\tret\n",
            "140001020: e8 1b 00 00 00\tcall\t0x140001040\n",
            "140001025: c3\tret\n",
            "140001040: c3\tret\n",
        );
        let cg_chain_over = inspect_callgraph_stack_str(cg_ranges, cg_dis_chain, cg_map, "fn_a", None, 8600, 12288, true)?;
        if cg_chain_over.max_non_panic_bytes != 9016 || cg_chain_over.violations.is_empty() {
            return Err(format!("FAIL [Gate 6b cumulative plant]: {cg_chain_over:?}"));
        }
        // (3) Synthetic recursion-cycle negative control: `fn_a -> fn_b -> fn_a` MUST FAIL!
        let cg_dis_cycle = concat!(
            "140001000: e8 1b 00 00 00\tcall\t0x140001020\n",
            "140001005: c3\tret\n",
            "140001020: e8 db ff ff ff\tcall\t0x140001000\n",
            "140001025: c3\tret\n",
        );
        let cg_cycle = inspect_callgraph_stack_str(cg_ranges, cg_dis_cycle, cg_map, "fn_a", None, 16384, 16384, true)?;
        if cg_cycle.cycles.is_empty() || cg_cycle.violations.is_empty() {
            return Err(format!("FAIL [Gate 6b cycle plant]: {cg_cycle:?}"));
        }
        println!(
            "PASS [7/8 Gates 5, 5b & 6/6b] Caught {} SSE ops + 8 hardened SIMD/x87 + 6 banned priv + >4KB .kpti; clean.efi 0 hits, {} .pdata fn (max={}B, call-graph={}B), rejected 256B single + 9016B chain + cycle plants.",
            sse_audit.simd_hits.len(),
            st_ok.entry_count,
            st_ok.max_single_frame_bytes,
            cg_clean_ok.max_non_panic_bytes
        );
    }

    // -----------------------------------------------------------------------
    // 8. Rule E8 Wall Negative Control (`rustc -F unsafe-code` + Gate 2)
    // -----------------------------------------------------------------------
    {
        let e8_src = tdir.join("e8_plant.rs");
        let bad_core = "#![no_std]
pub fn sneak(p: *const u64) -> u64 { unsafe { *p } }
";
        fs::write(&e8_src, bad_core).map_err(|e| e.to_string())?;
        let empty_allow: BTreeSet<&str> = BTreeSet::new();
        let (tv, _) = scan_trust_str("e8_plant.rs", bad_core, true, true, &empty_allow);
        if tv.is_empty() {
            return Err("FAIL [Rule E8 Gate 2 plant]: unsafe in safe core was NOT caught!".into());
        }
        let e8_out = tdir.join("libe8_plant.rlib");
        let e8_args: Vec<String> = vec![
            "--sysroot".into(), lock.sysroot_dir.to_string_lossy().into_owned(),
            "--edition".into(), "2021".into(),
            "--crate-type=rlib".into(),
            "-F".into(), "unsafe-code".into(),
            e8_src.to_string_lossy().into_owned(),
            "-o".into(), e8_out.to_string_lossy().into_owned(),
        ];
        let p_e8 = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &e8_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if p_e8.timed_out || p_e8.exit_code == Some(0) || !p_e8.stderr.contains("unsafe") {
            return Err(format!(
                "FAIL [Rule E8 rustc -F unsafe-code plant]: timed_out={} exit={:?} stderr={}",
                p_e8.timed_out, p_e8.exit_code, p_e8.stderr
            ));
        }
        println!(
            "PASS [8/9 Rule E8 Wall Negative Control] Both `rustc -F unsafe-code` and Gate 2 rejected planted `unsafe` in safe core."
        );
    }

    // -----------------------------------------------------------------------
    Ok(())
}

fn real_mutations(lock: &ToolLock, root: &Path, tdir: &Path,
    snapshots: Option<SnapshotReceivers>) -> Result<(),String> {
    let (base12_rx, wave3_rx, witness_rx) = match snapshots {
        Some(rx) => (Some(rx.base12), Some(rx.wave3), Some(rx.witness)),
        None => (None, None, None),
    };
    // 9. Gate 2b — Real OS-Crate Anti-Vacuity Canary & Real Spec-Mutation Suite
    // -----------------------------------------------------------------------
    {
        let mut_dir = tdir.join("gate2b");
        fs::create_dir_all(&mut_dir).map_err(|e| e.to_string())?;
        let verified_dir = root.join("verified");

        let base_crates: [(&str, usize, &[&str]); 40] = [
            ("boot_guards", floor("boot_guards")?, &[]),
            ("ptable", floor("ptable")?, &[]),
            ("slots", floor("slots")?, &[]),
            ("cap_pt", floor("cap_pt")?, &[]),
            ("vtd", floor("vtd")?, &[]),
            ("sha256", floor("sha256")?, &[]),
            ("validator", floor("validator")?, &["sha256"]),
            ("sched", floor("sched")?, &["sha256", "validator"]),
            ("sys_gov", floor("sys_gov")?, &["cap_pt", "sha256", "validator", "sched"]),
            ("block_ir", floor("block_ir")?, &[]),
            ("block_emit", floor("block_emit")?, &["block_ir", "validator"]),
            ("system_isolation", floor("system_isolation")?, &["cap_pt", "sha256", "validator", "sched", "sys_gov", "block_ir", "block_emit"]),
            ("beat_pub_v2_geom", floor("beat_pub_v2_geom")?, GEOM_V2_DEPS),
            ("beat_pub_v2", floor("beat_pub_v2")?, PUB_V2_DEPS),
            ("validator_v2", floor("validator_v2")?, VALIDATOR_V2_DEPS),
            ("block_ir_v3", floor("block_ir_v3")?, &["block_ir_v1"]),
            ("block_emit_v3_isa", floor("block_emit_v3_isa")?, ISA_V3_DEPS),
            ("block_emit_v3_ops", floor("block_emit_v3_ops")?, OPS_V3_DEPS),
            ("block_emit_v3_ctrl", floor("block_emit_v3_ctrl")?, CTRL_V3_DEPS),
            ("block_emit_v3_sem", floor("block_emit_v3_sem")?, SEM_V3_DEPS),
            ("v1l_cache_audit_v2", floor("v1l_cache_audit_v2")?, CACHE_V2_DEPS),
            ("system_isolation_v2", floor("system_isolation_v2")?, SYS_V2_DEPS),
            ("huge_pool", floor("huge_pool")?, &[]),
            ("nvme_ro", floor("nvme_ro")?, &["huge_pool"]),
            ("vtd_nvme", floor("vtd_nvme")?, &["vtd","huge_pool"]),
            ("sha256_stream", floor("sha256_stream")?, &["sha256"]),
            ("airlock_pack", floor("airlock_pack")?, &["sha256","sha256_stream","huge_pool"]),
            ("term_grid", floor("term_grid")?, &[]),
            ("kbd_ps2", floor("kbd_ps2")?, &[]),
            ("term_dirty", floor("term_dirty")?, &["term_grid"]),
            ("term_fb", floor("term_fb")?, &["term_grid", "term_dirty"]),
            ("cfnt_cov", floor("cfnt_cov")?, &[]),
            ("ui_view_proj", floor("ui_view_proj")?, &[]),
            ("aux_ps2", floor("aux_ps2")?, &[]),
            ("auth_fsm", floor("auth_fsm")?, &[]),
            ("membrane_cap", floor("membrane_cap")?, &[]),
            ("noninterference_lock", floor("noninterference_lock")?, &[]),
            ("shadow_fb", floor("shadow_fb")?, &[]),
            ("app_foundation_v1", floor("app_foundation_v1")?, &[]),
            ("app_edit_v1", floor("app_edit_v1")?, &["app_foundation_v1"]),
        ];
        // Base12 is the early handoff. The Base14 canary plus the two extracted crates also needs these dependencies.
        // and overlapped runs. Only the former needs to produce these artifacts.
        let v1_crates: [(&str, usize, &[&str]); 11] = [
            ("block_ir_v1", floor("block_ir_v1")?, &[]),
            ("block_ir_v2", floor("block_ir_v2")?, &["block_ir_v1"]),
            ("beat_pub", floor("beat_pub")?, &["cap_pt"]),
            ("block_rewrite_v1", floor("block_rewrite_v1")?, &["block_ir_v1"]),
            ("block_algebra_v1", floor("block_algebra_v1")?, &["block_ir_v1"]),
            ("block_emit_v1", floor("block_emit_v1")?, &["block_ir_v1", "sha256", "validator"]),
            ("block_emit_v2_isa", floor("block_emit_v2_isa")?, ISA_V2_DEPS),
            ("block_emit_v2_ops", floor("block_emit_v2_ops")?, OPS_V2_DEPS),
            ("block_q16_v2", floor("block_q16_v2")?, &["block_ir_v1"]),
            ("block_rewrite_v2", floor("block_rewrite_v2")?, RW2_DEPS),
            ("system_isolation_v1", floor("system_isolation_v1")?, SYS_V1_DEPS),
        ];

        // In Lane 4 (`verify-step`), receive read-only pinned Base12 from sole producer Lane 3
        // (NEVER touching `out/ecs-cache`!). In standalone `self-test`, build/restore locally.
        let _base12_guard: Option<Arc<Base12Snapshot>>;
        let os_out: PathBuf;
        if let Some(rx) = base12_rx {
            let snap = rx
                .recv()
                .map_err(|_| "FAIL [Gate 2b Lane 4]: prove lane failed before publishing Base12 snapshot".to_string())?;
            if snap.crates.len() != 12 {
                return Err(format!(
                    "FAIL [Gate 2b Lane 4]: Base12 count {} != {}",
                    snap.crates.len(),
                    12
                ));
            }
            for ((exp_name, exp_floor, _), (got_name, got_v)) in base_crates[..12].iter().zip(snap.crates.iter()) {
                if got_name != exp_name || *got_v < *exp_floor {
                    return Err(format!(
                        "FAIL [Gate 2b Lane 4]: Base12 mismatch expected ({exp_name} >= {exp_floor}), got ({got_name} = {got_v})"
                    ));
                }
            }
            os_out = snap.dir.clone();
            _base12_guard = Some(snap);
        } else {
            let v2_crates: [(&str, usize, &[&str]); 19] = [
                ("nuc_policy_v2", floor("nuc_policy_v2")?, &[]),
                ("aead_chacha20", floor("aead_chacha20")?, &[]),
                ("argon2id_mem", floor("argon2id_mem")?, &[]),
                ("tpm2_aem", floor("tpm2_aem")?, &[]),
                ("lba_wall", floor("lba_wall")?, &[]),
                ("boot_parse_v2", floor("boot_parse_v2")?, &[]),
                ("pci_seal_v2", floor("pci_seal_v2")?, &[]),
                ("hw_seal_v2", floor("hw_seal_v2")?, &[]),
                ("nuc_cspace_v2", floor("nuc_cspace_v2")?, &["nuc_policy_v2"]),
                ("nuc_vspace_v2", floor("nuc_vspace_v2")?, &["nuc_policy_v2", "nuc_cspace_v2"]),
                ("nuc_ipc_sched_v2", floor("nuc_ipc_sched_v2")?, &["nuc_policy_v2", "nuc_cspace_v2"]),
                ("nuc_init_v2", floor("nuc_init_v2")?, &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2"]),
                ("nuc_syscall_v2", floor("nuc_syscall_v2")?, &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2"]),
                ("nuc_if_v2", floor("nuc_if_v2")?, &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2", "nuc_syscall_v2"]),
                ("prod_display_v2", floor("prod_display_v2")?, &["nuc_policy_v2"]),
                ("vtd_nvme_rw", floor("vtd_nvme_rw")?, &["vtd", "huge_pool"]),
                ("nvme_rw_walled", floor("nvme_rw_walled")?, &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"]),
                ("sys_theorem_v2", floor("sys_theorem_v2")?, SYS_THM_V2_DEPS),
                ("session_v2", floor("session_v2")?, SESSION_V2_DEPS),
            ];
            let ecs_cache = root.join("out").join("ecs-cache");
            let local_out = mut_dir.join("os_out");
            for (cname, min_v, deps) in base_crates[..12]
                .iter()
                .copied()
                .chain(v1_crates)
                .chain(base_crates[12..].iter().copied())
                .chain(v2_crates)
            {
                let imp: Vec<(String, PathBuf, Option<PathBuf>)> = deps
                    .iter()
                    .map(|d| {
                        (
                            (*d).to_string(),
                            local_out.join(format!("{d}.vir")),
                            Some(local_out.join(format!("lib{d}.rlib"))),
                        )
                    })
                    .collect();
                let threads = matches!(cname, "cfnt_cov" | "block_ir_v1" | "block_ir_v2" | "block_emit_v2_isa" | "block_emit_v2_ops" | "block_ir_v3" | "block_emit_v3_isa" | "block_emit_v3_ops" | "block_emit_v3_ctrl" | "block_emit_v3_sem" | "block_emit_v1" | "system_isolation_v1" | "block_q16_v2" | "block_rewrite_v2" | "beat_pub_v2_geom" | "beat_pub_v2" | "validator_v2" | "v1l_cache_audit_v2" | "system_isolation_v2")
                    .then_some(crate::DEFAULT_V1_THREADS);
                let rb = prove_verus_crate_ex(
                    lock,
                    "core",
                    cname,
                    &verified_dir.join(format!("{cname}.rs")),
                    &local_out,
                    &ecs_cache,
                    &imp,
                    true,
                    true,
                    min_v,
                    Duration::from_secs(120),
                    std::env::var_os("CREATEOS_FRESH_BUILD").is_none(),
                    true,
                    threads,
                )?;
                if !rb.ok {
                    return Err(format!("FAIL [Gate 2b real OS crate {cname}]: {}", rb.log));
                }
            }
            os_out = local_out;
            _base12_guard = None;
        }

        let canary_rs = mut_dir.join("g2b_real_canary.rs");
        fs::write(
            &canary_rs,
            concat!(
                "#![no_std]\n",
                "extern crate boot_guards;\n",
                "extern crate cap_pt;\n",
                "extern crate sha256;\n",
                "extern crate validator;\n",
                "extern crate sched;\n",
                "extern crate sys_gov;\n",
                "extern crate system_isolation;\n",
                "extern crate airlock_pack;\n",
                "extern crate term_grid;\n",
                "extern crate kbd_ps2;\n",
                "extern crate term_dirty;\n",
                "extern crate term_fb;\n",
                "extern crate cfnt_cov;\n",
                "extern crate ui_view_proj;\n",
                "extern crate aux_ps2;\n",
                "extern crate auth_fsm;\n",
                "extern crate membrane_cap;\n",
                "extern crate noninterference_lock;\n",
                "extern crate shadow_fb;\n",
                "extern crate app_foundation_v1;\n",
                "extern crate app_edit_v1;\n",
                "extern crate beat_pub_v2_geom;\n",
                "extern crate beat_pub_v2;\n",
                "extern crate validator_v2;\n",
                "extern crate v1l_cache_audit_v2;\n",
                "extern crate system_isolation_v2;\n",
                "extern crate block_ir_v2;\n",
                "extern crate block_emit_v2_isa;\n",
                "extern crate block_emit_v2_ops;\n",
                "extern crate block_ir_v3;\nextern crate block_emit_v3_isa;\nextern crate block_emit_v3_ops;\nextern crate block_emit_v3_ctrl;\nextern crate block_emit_v3_sem;\n",
                "use vstd::prelude::*;\n",
                "verus! {\n",
                "pub proof fn real_os_cross_crate_canary() {\n",
                "    airlock_pack::lemma_pack_canary();\n",
                "    term_grid::lemma_term_grid_non_vacuous();\n",
                "    kbd_ps2::lemma_kbd_ps2_non_vacuous();\n",
                "    term_dirty::lemma_term_dirty_non_vacuous();\n",
                "    term_fb::lemma_term_fb_non_vacuous();\n",
                "    cfnt_cov::lemma_cfnt_non_vacuous();\n",
                "    ui_view_proj::lemma_ui_view_proj_non_vacuous();\n",
                "    aux_ps2::lemma_aux_ps2_non_vacuous();\n",
                "    auth_fsm::lemma_auth_fsm_non_vacuous();\n",
                "    membrane_cap::lemma_membrane_cap_non_vacuous();\n",
                "    noninterference_lock::lemma_noninterference_lock_non_vacuous();\n",
                "    shadow_fb::lemma_shadow_fb_non_vacuous();\n",
                "    app_foundation_v1::lemma_app_foundation_v1_non_vacuous();\n",
                "    app_edit_v1::lemma_app_edit_v1_non_vacuous();\n",
                "    let _ = boot_guards::SPEC_CTRL_RRSBA_DIS_S;\n",
                "    let _ = cap_pt::PTE_XD;\n",
                "    let _ = sha256::MAX_SHA256_MSG_LEN;\n",
                "    let _ = sched::MAX_SCHED_DOMAINS;\n",
                "    let _ = sys_gov::MAX_GOV_DOMAINS;\n",
                "    let _ = system_isolation::MAX_SYS_DOMAINS;\n",
                "    let _ = beat_pub_v2_geom::V1L_BLOCKS;\n",
                "    let _ = beat_pub_v2::V1L_BLOCKS;\n",
                "    let _ = validator_v2::spec_decode_one_insn_v2(Seq::empty(), 0);\n",
                "    let _ = v1l_cache_audit_v2::DOM_V1_RO_OWNER;\n",
                "    let _ = system_isolation_v2::MAX_V1L_USER_REGIONS;\n",
                "    let _ = block_ir_v2::MAX_V1L_ROWS;\n",
                "    let _ = block_emit_v2_isa::BUDGET;\n",
                "    let _ = block_emit_v2_ops::ACTIVE_OFFSET;\n",
                "    let _ = block_ir_v3::WORDS; let _ = block_emit_v3_isa::BUDGET; let _ = block_emit_v3_ops::ACTIVE_OFFSET; let _ = block_emit_v3_ctrl::append; let _ = block_emit_v3_sem::SLOTS;\n",
                "    assert(false);\n",
                "}\n",
                "}\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        // Pin the complete transitive closure until both the Base14 check and
        // the executable witness have finished reading it.
        let mut complete: Option<Arc<ProofSnapshot>> = None;

        // 9b specs: 4 targeted real OS-crate spec mutants (each runs in its own private dir/cache in parallel!)
        let real_mutants: [(&str, &str, &str, &str, &[&str]); 4] = [
            (
                "mut_real_boot_guards_rrsba_bit5",
                "boot_guards.rs",
                "let b_rrsba: u64 = if has_rrsba_ctrl { SPEC_CTRL_RRSBA_DIS_S } else { 0u64 };",
                "let b_rrsba: u64 = if has_rrsba_ctrl { SPEC_CTRL_RRSBA_DIS_U } else { 0u64 };",
                &[],
            ),
            (
                "mut_real_cap_pt_wx_usercode",
                "cap_pt.rs",
                "FrameType::UserCode { dom: d } => {\n                if d == dom {\n                    Rights {\n                        present: true, user: true, writable: false, executable: true,\n                        pat_wc: false, pat_uc: false,\n                    }\n                } else {\n                    unmapped_rights()",
                "FrameType::UserCode { dom: d } => {\n                if d == dom {\n                    Rights {\n                        present: true, user: true, writable: true, executable: true,\n                        pat_wc: false, pat_uc: false,\n                    }\n                } else {\n                    unmapped_rights()",
                &[],
            ),
            (
                "mut_real_sched_drop_torn_barrier",
                "sched.rs",
                "if dep.running || dep.torn || dep.quarantined || !dep.has_committed || dep.clean_beat != self.current_beat {",
                "if dep.running || dep.quarantined || !dep.has_committed || dep.clean_beat != self.current_beat {",
                &["sha256", "validator"],
            ),
            (
                "mut_real_sched_drop_sha256_distinct",
                "sched.rs",
                "            || !swap_sha256.is_nonzero()\n            || swap_sha256.eq_digest(&e.admitted_sha256)",
                "            || !swap_sha256.is_nonzero()",
                &["sha256", "validator"],
            ),
        ];

        // Run Suite 9a (Base14 canary) + all 4 Suite 9b mutants in parallel against read-only `os_out`!
        let mut wave3 = None;
        let wit_exe = mut_dir.join("witness_exec.exe");
        // Compile the independent runtime witness while 9c is still proving.
        // Join every worker before executing it or releasing any snapshot.
        std::thread::scope(|s| -> Result<(), String> {
            let os_out_ref = &os_out;
            let mut_dir_ref = &mut_dir;
            let verified_dir_ref = &verified_dir;
            let canary_rs_ref = &canary_rs;
            let pinned = &mut complete;

            let wave3_guard = &mut wave3;
            let scoped = s.spawn(move || scoped_mutations(
                lock, verified_dir_ref, os_out_ref, mut_dir_ref, wave3_rx, wave3_guard,
            ));
            let h_canary = s.spawn(move || {
                if let Some(rx) = witness_rx {
                    let snap = rx.recv().map_err(|_| "Base14 proof snapshot unavailable")?;
                    for (name, min, _) in base_crates.iter().chain(v1_crates.iter()) {
                        if !snap.crates.iter().any(|(n,v)| n == name && v >= min) {
                            return Err(format!("Base14 missing or below floor: {name}"));
                        }
                    }
                    *pinned = Some(snap);
                }
                let dir = pinned.as_ref().map_or(os_out_ref.as_path(), |s| s.dir.as_path());
                let canary_imp: Vec<_> = base_crates.iter().chain(v1_crates.iter()).map(|(name,_,_)| (
                    (*name).to_string(), dir.join(format!("{name}.vir")),
                    Some(dir.join(format!("lib{name}.rlib"))),
                )).collect();
                let rc = prove_verus_crate_ex(
                    lock,
                    "core",
                    "g2b_real_canary",
                    canary_rs_ref,
                    &mut_dir_ref.join("canary_out"),
                    &mut_dir_ref.join("vcache"),
                    &canary_imp,
                    false,
                    false,
                    1,
                    Duration::from_secs(90),
                    false,
                    false,
                    None,
                )?;
                if !is_genuine_smt_rejection_for(&rc, Some("g2b_real_canary"), true) {
                    return Err(format!(
                        "FAIL [Gate 2b real OS cross-crate assert(false) canary]: ok={} errors={}\n{}",
                        rc.ok, rc.error_count, rc.log
                    ));
                }
                Ok(pinned.as_ref().map(|snap| snap.dir.clone()))
            });

            let mut mh = Vec::with_capacity(4);
            for (mname, src_file, needle, replacement, deps) in real_mutants {
                mh.push(s.spawn(move || {
                    let orig = fs::read_to_string(verified_dir_ref.join(src_file))
                        .map_err(|e| format!("failed reading verified/{src_file}: {e}"))?;
                    let orig_norm = orig.replace("\r\n", "\n");
                    let mutated = unique_patch(&orig_norm, needle, replacement)?;
                    let target = match mname {
                        "mut_real_boot_guards_rrsba_bit5" => "compute_spec_ctrl_mask",
                        "mut_real_cap_pt_wx_usercode" => "lemma_global_wx",
                        "mut_real_sched_drop_torn_barrier" => "can_dispatch",
                        "mut_real_sched_drop_sha256_distinct" => "readmit_after_live_swap",
                        _ => return Err("unknown mutant".into()),
                    };
                    let m_root = mut_dir_ref.join(mname);
                    fs::create_dir(&m_root).map_err(|e| e.to_string())?;
                    let mp = m_root.join(format!("{mname}.rs"));
                    fs::write(&mp, &mutated).map_err(|e| e.to_string())?;
                    let imp: Vec<(String, PathBuf, Option<PathBuf>)> = deps
                        .iter()
                        .map(|d| {
                            (
                                (*d).to_string(),
                                os_out_ref.join(format!("{d}.vir")),
                                Some(os_out_ref.join(format!("lib{d}.rlib"))),
                            )
                        })
                        .collect();
                    let rm = prove_verus_crate_ex(
                        lock,
                        "core",
                        mname,
                        &mp,
                        &m_root.join("out"),
                        &m_root.join("cache"),
                        &imp,
                        false,
                        false,
                        1,
                        Duration::from_secs(120),
                        false,
                        false,
                        None,
                    )?;
                    if !is_genuine_smt_rejection_for(&rm, None, false)
                        || !diagnostic_in(&rm.log, &mutated, target, &format!("{mname}.rs"))? {
                        return Err(format!(
                            "FAIL [Gate 2b real spec mutant {mname}]: NOT GENUINELY REJECTED BY SMT! ok={} errors={}\n{}",
                            rm.ok, rm.error_count, rm.log
                        ));
                    }
                    Ok(())
                }));
            }

            let linked = h_canary.join().map_err(|_| "Suite 9a canary thread panicked")??;
            for h in mh {
                h.join().map_err(|_| "Suite 9b mutant thread panicked")??;
            }
            let os_out = linked.as_deref().unwrap_or(os_out.as_path());
            let wit_rs = mut_dir.join("witness_exec.rs");
            let wit_src = r#"extern crate system_isolation;
extern crate system_isolation_v1;
extern crate system_isolation_v2;
extern crate block_ir_v2;
extern crate block_emit_v2_ops;
extern crate block_q16_v2;
extern crate block_rewrite_v2;
extern crate sys_gov;
extern crate sha256;
extern crate aead_chacha20;
extern crate argon2id_mem;
extern crate nvme_rw_walled;
extern crate validator;
extern crate validator_v2;
extern crate sched;
extern crate beat_pub_v2;

// Host receipt control. QEMU supplies the actual Ring-3 exhaustion flag
// and checks the pinned bytes separately during the mixed boot.
fn publication_controls() {
    use beat_pub_v2::*;
    let h = PoolGeom { base_pfn: 0x1004, blocks: 48, block_pages: 8 };
    let range = |j: u32| PageRange { elem: ElemType::U8, base_pfn: 0x1004 + 8*j, page_count: 1 };
    let mut p = PublisherV2::new(h, [0;16], 1, [range(0);16], [31;16]).ok().unwrap();
    let pin = p.pin_active().ok().unwrap();
    let mut carry = NO_CARRY;
    carry.count = 1;
    let mut lengths = [0;32];
    lengths[0] = 31;
    let mut d = AttemptDescriptorV2 { carry, beat_id: 1, program_ver: 1, program_digest: [0;32],
        base_version: 0, ro_mask: 0, rw_mask: 1,
        grant: AttemptPageGrantV2 { dom_id: 5, code_pfn: 0xff9, stack_pfn: 0x1001,
            ctx_pfn: 0x1002, scalar_out_pfn: 0x1003, ro_in: [range(0);16], ro_in_count: 0,
            rw_out: [range(1);16], rw_out_count: 1, declared_out_count: 1,
            expected_nrows: 0, region_lens: lengths } };
    let mut cap = p.begin_attempt_v2(d).ok().unwrap();
    assert!(cap.start_dispatch().is_ok());
    let r = cap.complete_and_revoke(ExitV2::Clean { nrows: 0, ncols: 1, scalar: 42 }, [31;16]);
    assert!(p.commit_attempt_v2(r) == Ok(PublishOutcomeV2::Published));
    assert!(p.read_active().out[1] == range(0));
    d.base_version = 1;
    d.carry.entries[0].src_out_idx = 1;
    d.grant.rw_out[0] = range(2);
    let ingress = p.begin_ingress_v2(d).ok().unwrap();
    assert!(p.commit_ingress_v2(ingress));
    assert!(matches!(p.begin_attempt_v2(d), Err(PubErrV2::BaseMismatch)));
    assert!(matches!(p.pin_active(), Err(PubErrV2::PinBusy)));
    let before = *p.read_active();
    let free = p.free_blocks();
    assert!(free == 46 && p.version() == 2 && before.out[1] == range(0));
    d.base_version = 2;
    d.beat_id = 2;
    d.grant.rw_out[0] = range(3);
    let mut cap = p.begin_attempt_v2(d).ok().unwrap();
    assert!(p.free_blocks() == free-1 && cap.start_dispatch().is_ok());
    let r = cap.complete_and_revoke(ExitV2::FuelExhausted, [0;16]);
    assert!(p.commit_attempt_v2(r) == Ok(PublishOutcomeV2::Withheld(WithholdReasonV2::FuelExhausted)));
    let after = p.read_active();
    assert!(p.version() == 2 && p.free_blocks() == free && after.cursor == before.cursor
        && after.blocks == before.blocks && after.out == before.out && after.lens == before.lens
        && after.nblocks == before.nblocks && after.scalar == before.scalar);
    println!("M50 host receipt Withheld(FuelExhausted) version=2 free=46 restored PASS");
    let old = p.read_pinned(&pin).unwrap();
    assert!(old.version == 0 && old.out[0] == range(0) && old.lens[0] == 31);
    assert!(p.unpin(pin).is_ok() && p.free_blocks() == free);
    println!("M51 host pinned frame across carry ingress withhold PASS");
}
fn main() {
    publication_controls();
    m41();
    m42();
    typed_cases();
    for g in 10..=20 {assert_eq!(run_ctrl(g),RESIDENT[g][0]);}
    control_checks();
    assert!(system_isolation_v1::witness::witness_f1_f2());
    assert!(system_isolation_v2::witness::witness_v1l_opt_4096(), "NV1");
    assert!(system_isolation_v2::witness::witness_v1l_n8(), "NV2");
    assert!(system_isolation_v2::witness::witness_v1l_negatives(), "NV3");
    assert!(system_isolation_v2::witness::witness_heterogeneous_v2(), "sparse RO/RW, abort, dynamic lengths");
    assert!(system_isolation_v2::f2_witness::witness_rewrite_v1l(), "V1L F2a/F2c");
    for n in [513, 4096] {
        assert!(system_isolation_v2::witness::witness_spec_published_v1l(n), "V1L F2b");
    }
    for mode in [false,true] {
        assert!(block_ir_v2::lemma_ir_v2_non_vacuous_grid(mode));
        assert!(block_ir_v2::lemma_ir_v2_non_vacuous_oob(mode));
    }
    assert!(block_ir_v2::lemma_ir_v2_non_vacuous_scan());
    assert!(block_ir_v2::lemma_ir_v2_non_vacuous_short_val());
    assert!(block_ir_v2::lemma_ir_v2_non_vacuous_compact());
    assert!(block_emit_v2_ops::s1_witness());
    assert!(block_q16_v2::q16_v2_witness());
    assert!(block_rewrite_v2::witness_copy_add_v2().is_ok());
    assert!(block_rewrite_v2::witness_q16_pow2_to_sar().is_ok());
    assert!(block_rewrite_v2::witness_q16_negpow2_rejects().is_err());
    // Phase 3 Track 2: FIPS 180-4 SHA-256 NIST vector verification at runtime
    assert!(sha256::verify_nist_sha256_vectors());
    // Phase 18C Crypto KATs: RFC 8439 A.3 Poly1305 2^130-5 boundary + OpenSSL 3.x Wycheproof ChaCha20-Poly1305
    // + OpenSSL 3.x Argon2id m=4096 KiB / t=3 / p=4 (segment_length=256) + Crockford Base32 Recovery Key!
    assert!(aead_chacha20::verify_poly1305_and_wycheproof_kats(), "Poly1305 2^130-5 / Wycheproof KAT failed");
    {
        let params = argon2id_mem::Argon2Params::new(4096, 3, 4, true).expect("4M Argon2id params");
        let mut mem = vec![0u64; 4096 * 128];
        let mut sr = [0u64; 128];
        let mut sz = [0u64; 128];
        let mut ab = [0u64; 128];
        let mut tag = [0u8; 32];
        assert!(argon2id_mem::argon2id_compute_full(
            &params,
            b"CreateOS-Argon2id-Seg256-Test",
            &[0x22u8; 16],
            b"",
            b"CreateOS-KAT-4M",
            &mut mem,
            &mut sr,
            &mut sz,
            &mut ab,
            &mut tag,
        ));
        let expected_4m: [u8; 32] = [
            0x67, 0x53, 0x76, 0xca, 0xe5, 0x2b, 0x7d, 0xfc,
            0xfc, 0x1a, 0x75, 0x73, 0x7a, 0x26, 0x7d, 0xbf,
            0xb7, 0xd7, 0xea, 0x87, 0xa1, 0x94, 0xec, 0x27,
            0x18, 0x14, 0x22, 0xc4, 0x09, 0x81, 0xf9, 0xb0,
        ];
        assert_eq!(tag, expected_4m, "OpenSSL 3.x Argon2id m=4096 KiB (seg=256) KAT mismatch");
        let rk_raw: [u8; 32] = [
            0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF,
            0xFE, 0xDC, 0xBA, 0x98, 0x76, 0x54, 0x32, 0x10,
            0x55, 0xAA, 0x33, 0xCC, 0xF0, 0x0F, 0x99, 0x66,
            0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xF1,
        ];
        let mut rk_txt = nvme_rw_walled::encode_recovery_key_v4(&rk_raw);
        assert_eq!(nvme_rw_walled::decode_recovery_key_v4(&rk_txt), Some(rk_raw));
        // Lowercase + 1-char tamper check
        rk_txt[0] = rk_txt[0].to_ascii_lowercase();
        assert_eq!(nvme_rw_walled::decode_recovery_key_v4(&rk_txt), Some(rk_raw));
        rk_txt[10] = if rk_txt[10] == b'0' { b'1' } else { b'0' };
        assert_eq!(nvme_rw_walled::decode_recovery_key_v4(&rk_txt), None);
        println!("P18C host crypto KATs (Poly1305 2^130-5 + Wycheproof + OpenSSL 4M Argon2id seg=256 + Crockford Base32 RK) PASS");
    }
    // Phase 3 Track 1: KernelSystemGovernor live registration, channel enforcement & SHA-256 swap check
    let mut ls0 = validator::LiveSwapSlot::new();
    let mut ls1 = validator::LiveSwapSlot::new();
    assert!(ls0.try_admit_and_swap(&[0x0F, 0x0B], 8, false).is_ok());
    assert!(ls1.try_admit_and_swap(&[0x90, 0x0F, 0x0B], 8, false).is_ok());
    let mut gov = sys_gov::KernelSystemGovernor::new(1000);
    assert!(gov.is_armed());
    assert!(matches!(gov.register_hw_domain(500, 1u64 << 1, 1u8 << 0, &ls0), Ok(0)));
    assert!(matches!(gov.register_hw_domain(500, 0, 1u8 << 2, &ls1), Err(sys_gov::GovErr::UnauthorizedChannel)));
    assert!(matches!(gov.register_hw_domain(500, 0, (1u8 << 0) | (1u8 << 1), &ls1), Ok(1)));
    assert_eq!(gov.begin_beat(), Some(1));
    assert!(!gov.can_dispatch(1));
    assert!(matches!(gov.start_hw_slot(0), Ok(500)));
    assert!(matches!(gov.finish_hw_slot(0, 10, 0, sched::SlotExitKind::CleanUd2), Ok(sched::SlotVerdict::CommittedClean)));
    assert!(gov.can_dispatch(1));
    // Phase 3 RT4-05 exec-to-proof T7 refinement coupling witness
    assert!(system_isolation::verify_governor_t7_coupling_witness());
    // Phase 2 non-vacuity 3-domain witness execution
    assert!(system_isolation::prove_three_domain_witness_non_vacuous());
    let mut s1 = system_isolation::build_witness_three_domain_system(0x1111).expect("s1");
    let mut s2 = system_isolation::build_witness_three_domain_system(0x9999).expect("s2");
    assert_eq!(s1.get_cell(2, 0), Some(0x1111));
    assert_eq!(s2.get_cell(2, 0), Some(0x9999));
    // Beat 1: Domain 2 commits cleanly in s1, faults (torn) in s2.
    assert_eq!(s1.begin_beat(), Some(1));
    assert_eq!(s2.begin_beat(), Some(1));
    assert!(s1.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s1.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s1.step_domain_exec(2, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(2, 999, 0, sched::SlotExitKind::Faulted).is_ok());
    assert_eq!(s1.get_cell(1, 0), Some(43));
    assert_eq!(s2.get_cell(1, 0), Some(43));
    // Reset torn Domain 2 in s2, then run Beat 2.
    assert!(s2.reset_torn_column(2));
    assert_eq!(s1.begin_beat(), Some(2));
    assert_eq!(s2.begin_beat(), Some(2));
    assert!(s1.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s1.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert_eq!(s1.get_cell(1, 0), Some(43));
    assert_eq!(s2.get_cell(1, 0), Some(43));

    // Daybreak #3 Finding #4 remediation test: checksum-valid MADTs of length 36..=43 MUST be rejected
    for short_len in 36usize..=43usize {
        assert!(!vtd::validate_madt_bounds(short_len), "MADT length {} must be rejected", short_len);
    }
    assert!(vtd::validate_madt_bounds(44));
    assert!(vtd::validate_madt_bounds(128));
    assert!(!vtd::validate_dmar_bounds(47));
    assert!(vtd::validate_dmar_bounds(48));
    assert!(!vtd::validate_mcfg_bounds(43));
    assert!(!vtd::validate_mcfg_bounds(50));
    assert!(vtd::validate_mcfg_bounds(60));

    // Daybreak #3 Finding #1 remediation test: DMAR topology requester-coverage admission
    let igpu = vtd::DmarDrhdDesc { reg_base: 0xfed9_0000, seg: 0, incl_all: false, igpu_only_scope: true, explicit_scope_covers_all_ecam: false };
    let all0 = vtd::DmarDrhdDesc { reg_base: 0xfed9_1000, seg: 0, incl_all: true, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    let exp_ok = vtd::DmarDrhdDesc { reg_base: 0xfed9_0000, seg: 0, incl_all: false, igpu_only_scope: false, explicit_scope_covers_all_ecam: true };
    let zero = vtd::DmarDrhdDesc { reg_base: 0, seg: 0, incl_all: false, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    let narrow_other = vtd::DmarDrhdDesc { reg_base: 0xfed9_2000, seg: 0, incl_all: false, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    let seg1_all = vtd::DmarDrhdDesc { reg_base: 0xfed9_1000, seg: 1, incl_all: true, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    // Valid bare-metal 2-unit topology (either order)
    assert!(vtd::admit_dmar_topology(2, igpu, all0, 0, false));
    assert!(vtd::admit_dmar_topology(2, all0, igpu, 0, false));
    // Valid QEMU 1-unit INCLUDE_PCI_ALL or exhaustively ECAM-verified explicit-scope topology
    assert!(vtd::admit_dmar_topology(1, all0, zero, 0, true));
    assert!(vtd::admit_dmar_topology(1, exp_ok, zero, 0, true));
    // Rejected: bare-metal 1-unit without iGPU DRHD or explicit-scope-only
    assert!(!vtd::admit_dmar_topology(1, all0, zero, 0, false));
    assert!(!vtd::admit_dmar_topology(1, exp_ok, zero, 0, false));
    // Rejected: narrow non-iGPU DRHD without INCLUDE_PCI_ALL / full ECAM coverage
    assert!(!vtd::admit_dmar_topology(1, narrow_other, zero, 0, true));
    assert!(!vtd::admit_dmar_topology(2, igpu, narrow_other, 0, false));
    // Bus-0 PCI Endpoint device-scope bitmap witness
    assert!(vtd::dmar_bus0_scope_contains(1u64 | (1u64 << 8), 0, 0, 0, 0, 1, 0));
    assert!(!vtd::dmar_bus0_scope_contains(1u64 | (1u64 << 8), 0, 0, 0, 0, 2, 0));
    assert!(!vtd::dmar_bus0_scope_contains(!0u64, !0u64, !0u64, !0u64, 1, 0, 0));
    // Rejected: non-zero DRHD segment or non-zero MCFG segment
    assert!(!vtd::admit_dmar_topology(2, igpu, seg1_all, 0, false));
    assert!(!vtd::admit_dmar_topology(2, igpu, all0, 1, false));
    // Rejected: duplicate register bases
    let all_dup = vtd::DmarDrhdDesc { reg_base: 0xfed9_0000, seg: 0, incl_all: true, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    assert!(!vtd::admit_dmar_topology(2, igpu, all_dup, 0, false));
}
"#;
            fs::write(&wit_rs, wit_src.to_owned() + &validator_cases(root)?).map_err(|e| e.to_string())?;
            let wit_args: Vec<String> = vec![
                "--sysroot".into(),
                lock.sysroot_dir.to_string_lossy().into_owned(),
                "--edition".into(),
                "2021".into(),
                "--extern".into(),
                format!("vtd={}", os_out.join("libvtd.rlib").display()),
                "-C".into(),
                "panic=abort".into(),
                "--extern".into(),
                format!("system_isolation={}", os_out.join("libsystem_isolation.rlib").display()),
                "--extern".into(),
                format!("beat_pub_v2={}", os_out.join("libbeat_pub_v2.rlib").display()),
                "--extern".into(),
                format!("block_ir_v3={}", os_out.join("libblock_ir_v3.rlib").display()),
                "--extern".into(),
                format!("block_emit_v3_isa={}", os_out.join("libblock_emit_v3_isa.rlib").display()),
                "--extern".into(),
                format!("block_emit_v3_ops={}", os_out.join("libblock_emit_v3_ops.rlib").display()),
                "--extern".into(),
                format!("block_emit_v3_ctrl={}", os_out.join("libblock_emit_v3_ctrl.rlib").display()),
                "--extern".into(),
                format!("block_emit_v3_sem={}", os_out.join("libblock_emit_v3_sem.rlib").display()),
                "--extern".into(),
                format!("block_emit_v2_ops={}", os_out.join("libblock_emit_v2_ops.rlib").display()),
                "--extern".into(),
                format!("block_ir_v2={}", os_out.join("libblock_ir_v2.rlib").display()),
                "--extern".into(),
                format!("block_q16_v2={}", os_out.join("libblock_q16_v2.rlib").display()),
                "--extern".into(),
                format!("block_rewrite_v2={}", os_out.join("libblock_rewrite_v2.rlib").display()),
                "--extern".into(),
                format!("system_isolation_v1={}", os_out.join("libsystem_isolation_v1.rlib").display()),
                "--extern".into(),
                format!("system_isolation_v2={}", os_out.join("libsystem_isolation_v2.rlib").display()),
                "--extern".into(),
                format!("sys_gov={}", os_out.join("libsys_gov.rlib").display()),
                "--extern".into(),
                format!("sha256={}", os_out.join("libsha256.rlib").display()),
                "--extern".into(),
                format!("aead_chacha20={}", os_out.join("libaead_chacha20.rlib").display()),
                "--extern".into(),
                format!("argon2id_mem={}", os_out.join("libargon2id_mem.rlib").display()),
                "--extern".into(),
                format!("nvme_rw_walled={}", os_out.join("libnvme_rw_walled.rlib").display()),
                "--extern".into(),
                format!("validator={}", os_out.join("libvalidator.rlib").display()),
                "--extern".into(),
                format!("validator_v2={}", os_out.join("libvalidator_v2.rlib").display()),
                "--extern".into(),
                format!("sched={}", os_out.join("libsched.rlib").display()),
                "-L".into(),
                format!("dependency={}", os_out.display()),
                "-L".into(),
                format!("dependency={}", lock.verus_core_dir.display()),
                wit_rs.to_string_lossy().into_owned(),
                "-o".into(),
                wit_exe.to_string_lossy().into_owned(),
            ];
            let wit_build = run_command_with_timeout(
                &lock.rustc_exe()?.path,
                &wit_args,
                None,
                &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
                Duration::from_secs(30),
            )?;
            if wit_build.exit_code != Some(0) {
                return Err(format!(
                    "FAIL [Gate 2b witness runner compile]: {}{}",
                    wit_build.stdout, wit_build.stderr
                ));
            }
            scoped.join().map_err(|_| "Suite 9c panicked")?
        })?;
        let wit_run = run_command_with_timeout(
            &wit_exe,
            &[],
            None,
            &[],
            Duration::from_secs(15),
        )?;
        if wit_run.exit_code != Some(0) {
            return Err(format!(
                "FAIL [Gate 2b witness runner exec]: {}{}",
                wit_run.stdout, wit_run.stderr
            ));
        }
        print!("{}", wit_run.stdout);
        println!("PASS IR V2 executable witnesses on core ABI: 4096/256/0 uniform and clustered, OOB and empty, Compact, Scan and short val. Beat 2 reread checked.");
        println!(
            "PASS [9/9 Gate 2b Real OS-Crate Anti-Vacuity, Spec-Mutation & Runtime Witness] Base14 cross-crate assert(false) canary + 4 OS-crate mutants (boot_guards RRSBA bit5, cap_pt W^X, sched torn-barrier, sched SHA-256 distinctness) rejected by Verus SMT + M1-M22 + M25-M29 + M30a/M30b/M30c + M31a/M31b + M32 + N2 + M41/M42 + M53a/M53b + M54a/M54b + M55a/M55b + M56a/M56b + M57 + M58a/M58b/M58c + M59a/M59b + M60a/M60b twins verified and mutants rejected + M23/M24 byte controls + S1 branchless Gather / Scatter and rejected cmp-jae control + SHA-256 NIST + KernelSystemGovernor + 3-domain + v1 F1/F2 + Q16 + rewrite v2 + V1L NV1/NV2/NV3 and F2a/F2c copy-add + F2b (513,4096) witnesses executed at runtime."
        );
    }

    Ok(())
}
