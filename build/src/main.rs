//! CreateOS v2 — Unified Pure-Rust + Verus Flat ECS Build & Release Engine
//!
//! Zero Python, zero external crates. Links directly against Verus-proved:
//!   - `ecs_graph`    (flat ECS reverse-index graph, Reader read-bound, DAG acyclicity, early cutoff)
//!   - `release_gate` (O(1) release Gate with unforgeable scoped Tickets & can_publish)
//!   - `cost_gate`    (overflow-safe R11 card x costs * margin budget gate)

extern crate cost_gate;
extern crate ecs_graph;
extern crate release_gate;
extern crate release_gate_v2;

mod floors;
mod gates;
mod json_lock;
mod qmp_oracle;
mod runner;
mod selftest;
mod sha256;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::{self, SyncSender};
use std::sync::Arc;
use std::time::{Duration, Instant};

const VALIDATOR_V2_DEPS: &[&str] = &["sha256", "validator"];
const ISA_V3_DEPS: &[&str] = &["sha256", "validator", "validator_v2"];
const OPS_V3_DEPS: &[&str] = &[
    "block_ir_v1", "sha256", "validator", "validator_v2", "block_ir_v3", "block_emit_v3_isa",
];
const CTRL_V3_DEPS: &[&str] = &[
    "block_ir_v1", "sha256", "validator", "validator_v2", "block_ir_v3", "block_emit_v3_isa",
    "block_emit_v3_ops",
];
const SEM_V3_DEPS: &[&str] = &[
    "block_ir_v1", "sha256", "validator", "validator_v2", "block_ir_v3", "block_emit_v3_isa",
    "block_emit_v3_ops", "block_emit_v3_ctrl",
];
const ISA_V2_DEPS: &[&str] = &["sha256", "validator"];
const OPS_V2_DEPS: &[&str] = &[
    "sha256", "validator", "block_ir_v1", "block_ir_v2", "block_emit_v1", "block_emit_v2_isa",
];
const RW2_DEPS: &[&str] = &["block_ir_v1", "block_rewrite_v1", "block_q16_v2"];
const SYS_V1_DEPS: &[&str] = &[
    "cap_pt", "sha256", "validator", "beat_pub", "block_ir_v1", "block_emit_v1", "block_rewrite_v1",
];
const GEOM_V2_DEPS: &[&str] = &["cap_pt", "beat_pub"];
const PUB_V2_DEPS: &[&str] = &["cap_pt", "beat_pub", "beat_pub_v2_geom"];
const CACHE_V2_DEPS: &[&str] = &[
    "cap_pt", "beat_pub", "beat_pub_v2_geom", "beat_pub_v2", "sha256", "validator", "validator_v2",
];
const SYS_V2_DEPS: &[&str] = &[
    "cap_pt", "sha256", "validator", "beat_pub", "block_ir_v1", "block_emit_v1", "block_rewrite_v1",
    "block_q16_v2", "block_rewrite_v2", "system_isolation_v1", "beat_pub_v2_geom", "beat_pub_v2", "validator_v2", "v1l_cache_audit_v2",
];
pub(crate) const SYS_THM_V2_DEPS: &[&str] = &[
    "nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2",
    "nuc_init_v2", "nuc_syscall_v2", "nuc_if_v2", "prod_display_v2",
    "sha256", "lba_wall", "vtd_nvme_rw", "aead_chacha20", "nvme_rw_walled",
    "tpm2_aem", "boot_parse_v2", "pci_seal_v2",
];
pub(crate) const SESSION_V2_DEPS: &[&str] = &[
    "nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2",
    "nuc_init_v2", "nuc_syscall_v2", "nuc_if_v2", "prod_display_v2",
    "sha256", "lba_wall", "vtd_nvme_rw", "aead_chacha20", "nvme_rw_walled",
    "tpm2_aem", "boot_parse_v2", "pci_seal_v2", "sys_theorem_v2",
    "auth_fsm", "kbd_ps2",
];
type OsCrate = (&'static str, PathBuf, usize, &'static [&'static str]);

/// Each reader holds the pins until its last compiler process has exited.
pub struct ProofSnapshot {
    pub dir: PathBuf,
    pub crates: Vec<(String, usize)>,
    pins: Vec<fs::File>,
}

// Base12 also carries the IR files, without changing the twelve-count check.
// Wave 2 includes all dependencies of wave 3, including their transitive imports.
type Base12Snapshot = ProofSnapshot;
type Wave2Snapshot = ProofSnapshot;

struct SnapshotSenders {
    base12: [SyncSender<Arc<Base12Snapshot>>; 2],
    wave2: Option<SyncSender<Arc<Wave2Snapshot>>>,
    wave3: [SyncSender<Arc<ProofSnapshot>>; 2],
    witness: SyncSender<Arc<ProofSnapshot>>,
}

impl Drop for ProofSnapshot {
    fn drop(&mut self) {
        self.pins.clear();
        let _ = fs::remove_dir_all(&self.dir);
    }
}

static SNAPSHOT_SEQ: AtomicU64 = AtomicU64::new(1);

fn publish_snapshot(
    label: &str, from: &Path, crates: Vec<(String, usize)>, extra: &[&str],
    lanes: &[SyncSender<Arc<ProofSnapshot>>], start: Option<Instant>,
) -> Result<(), String> {
    let seq = SNAPSHOT_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("createos-{label}-{}-{seq}", process::id()));
    fs::create_dir(&dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
    let mut snap = ProofSnapshot { dir, crates, pins: Vec::new() };
    for name in snap.crates.iter().map(|(n, _)| n.as_str()).chain(extra.iter().copied()) {
        for file in [format!("{name}.vir"), format!("lib{name}.rlib")] {
            let dst = snap.dir.join(&file);
            fs::copy(from.join(&file), &dst).map_err(|e| format!("copying {label} {file}: {e}"))?;
            snap.pins.push(open_share_read(&dst)?);
        }
    }
    let snap = Arc::new(snap);
    if let Some(t) = start {
        println!("  [prove] Published pinned {label} snapshot at {}ms", t.elapsed().as_millis());
    }
    for lane in lanes {
        // A seed lane without imports, or one using the other wave, drops its receiver.
        let _ = lane.send(Arc::clone(&snap));
    }
    Ok(())
}

fn open_share_read(path: &Path) -> Result<fs::File, String> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        opts.share_mode(1); // FILE_SHARE_READ
    }
    opts.open(path)
        .map_err(|e| format!("failed to pin read-only {}: {e}", path.display()))
}

use cost_gate::{verdict, OVER, UNKNOWN, WITHIN};
use ecs_graph::EcsGraph;
use release_gate::{can_publish, can_publish_with_oracle, Gate, Key, RuntimeOracleSuite};
use release_gate_v2::DualReleaseGate;

use crate::floors::floor;
use crate::gates::{
    audit_efi_disasm, audit_efi_secret_hygiene, check_map_no_cxx_frame_handler,
    check_no_verify_cfg_drift, check_prod_map_zero_bloat, inspect_efi_callgraph_stack,
    inspect_efi_stack,
    scan_gate8_totality_file, scan_trust_file, verify_micro_asmrefine,
};
use crate::json_lock::ToolLock;
use crate::qmp_oracle::run_qemu_with_host_oracle;
use crate::runner::{
    compile_rustc_with_depfile, is_genuine_smt_rejection_for, prove_verus_crate,
    prove_verus_crate_ex, run_command_with_timeout, ProcOutput,
};
use crate::selftest::{run_self_test, run_self_test_ex};
use crate::sha256::{digest_to_key, sha256_file, sha256_file_bytes, to_hex, Sha256};

fn collect_rs_recursive(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let mut entries: Vec<(PathBuf, bool)> = Vec::new();
    for ent_res in fs::read_dir(dir)
        .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?
    {
        let ent = ent_res.map_err(|e| format!("read_dir entry {} failed: {e}", dir.display()))?;
        let p = ent.path();
        let ft = ent
            .file_type()
            .map_err(|e| format!("file_type {} failed: {e}", p.display()))?;
        entries.push((p, ft.is_dir()));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (p, is_dir) in entries {
        if is_dir {
            collect_rs_recursive(&p, out)?;
        } else if p
            .extension()
            .and_then(|s| s.to_str())
            .map(|e| e.eq_ignore_ascii_case("rs"))
            .unwrap_or(false)
        {
            out.push(p);
        }
    }
    Ok(())
}

pub fn enforce_cost(
    label: &str,
    card: &Vec<u32>,
    costs: &Vec<u32>,
    margin_pct: u32,
    elapsed_ms: u64,
) -> Result<(), String> {
    let v = verdict(card, costs, margin_pct, elapsed_ms);
    let v_str = match v {
        WITHIN => "WITHIN",
        OVER => "OVER",
        UNKNOWN => "UNKNOWN",
        _ => "INVALID",
    };
    println!(
        "  COST GATE [{label}] (Verus cost_gate::verdict): elapsed={}ms margin={}% -> {}",
        elapsed_ms, margin_pct, v_str
    );
    match v {
        WITHIN => Ok(()),
        OVER => Err(format!("COST GATE {label}: OVER ({elapsed_ms} ms)")),
        UNKNOWN => Err(format!("COST GATE {label}: UNKNOWN ({elapsed_ms} ms)")),
        other => Err(format!("COST GATE {label}: INVALID ({other})")),
    }
}

pub fn run_parallel_batch(
    exe: &Path,
    tasks: &[(Vec<String>, Option<PathBuf>)],
    envs: &[(String, String)],
    timeout: Duration,
    max_parallel: usize,
) -> Result<(Vec<ProcOutput>, usize), String> {
    let cap = max_parallel.max(1);
    let active = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let mut all_out: Vec<ProcOutput> = Vec::with_capacity(tasks.len());
    for chunk in tasks.chunks(cap) {
        let chunk_res: Vec<Result<ProcOutput, String>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(chunk.len());
            for (args, cwd) in chunk {
                let active_ref = &active;
                let peak_ref = &peak;
                handles.push(s.spawn(move || {
                    let cur = active_ref.fetch_add(1, Ordering::SeqCst) + 1;
                    let mut prev = peak_ref.load(Ordering::SeqCst);
                    while cur > prev {
                        match peak_ref.compare_exchange_weak(
                            prev,
                            cur,
                            Ordering::SeqCst,
                            Ordering::SeqCst,
                        ) {
                            Ok(_) => break,
                            Err(actual) => prev = actual,
                        }
                    }
                    let env_refs: Vec<(&str, &str)> =
                        envs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
                    let res = run_command_with_timeout(
                        exe,
                        args,
                        cwd.as_deref(),
                        &env_refs,
                        timeout,
                    );
                    active_ref.fetch_sub(1, Ordering::SeqCst);
                    res
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_else(|_| Err("parallel worker panicked".into())))
                .collect()
        });
        for r in chunk_res {
            all_out.push(r?);
        }
    }
    Ok((all_out, peak.load(Ordering::SeqCst)))
}

fn find_repo_root() -> Result<PathBuf, String> {
    if let Ok(r) = env::var("CREATEOS_ROOT") {
        let p = PathBuf::from(r);
        if p.join("tools").join("tools.lock.json").exists() {
            return Ok(p);
        }
        return Err(format!(
            "CREATEOS_ROOT ({}) does not contain tools/tools.lock.json",
            p.display()
        ));
    }
    if let Ok(exe) = env::current_exe() {
        // out/build-engine/createos-build.exe -> repo root is parent^3
        if let Some(p3) = exe.parent().and_then(|p| p.parent()).and_then(|p| p.parent()) {
            if p3.join("tools").join("tools.lock.json").exists() {
                return Ok(p3.to_path_buf());
            }
        }
    }
    if let Ok(cwd) = env::current_dir() {
        let mut cur = cwd.as_path();
        loop {
            if cur.join("tools").join("tools.lock.json").exists() {
                return Ok(cur.to_path_buf());
            }
            match cur.parent() {
                Some(p) => cur = p,
                None => break,
            }
        }
    }
    Err("could not locate CreateOS v2 repository root (set CREATEOS_ROOT or run inside the repo)".into())
}

fn resolve_default_lock(root: &Path) -> PathBuf {
    if let Ok(p) = env::var("CREATEOS_TOOLS_LOCK") {
        if !p.is_empty() {
            return PathBuf::from(p);
        }
    }
    let local = root.join("tools").join("tools.lock.local.json");
    if local.exists() {
        return local;
    }
    root.join("tools").join("tools.lock.json")
}

fn compute_source_key(root: &Path, files: &[PathBuf]) -> Result<Key, String> {
    let mut h = Sha256::new();
    h.update(b"createos-v2-source-tree-v1\0");
    let mut sorted = files.to_vec();
    sorted.sort();
    for p in &sorted {
        let rel = p.strip_prefix(root).unwrap_or(p);
        let fh = sha256_file(p)
            .map_err(|e| format!("failed hashing {}: {e}", p.display()))?;
        h.update(rel.to_string_lossy().replace('\\', "/").as_bytes());
        h.update(b"=");
        h.update(fh.as_bytes());
        h.update(b"\0");
    }
    Ok(digest_to_key(&h.finalize()))
}

struct BuildMetrics {
    verus_executed: u32,
    verus_cached: u32,
    rustc_executed: u32,
    rustc_cached: u32,
    qemu_runs: u32,
    total_verified_items: usize,
    build_verified_items: usize,
}

fn run_qemu_with_cpu(
    lock: &ToolLock,
    out_dir: &Path,
    esp_subdir: &str,
    log_name: &str,
    cpu_model: &str,
    timeout: Duration,
) -> Result<(String, bool), String> {
    let esp_dir = out_dir.join(esp_subdir);
    let serial_log = out_dir.join(log_name);
    let _ = fs::remove_file(&serial_log);

    let args: Vec<String> = vec![
        "-machine".into(), "q35,kernel-irqchip=split".into(),
        "-device".into(), "intel-iommu".into(),
        "-cpu".into(), cpu_model.into(),
        "-m".into(), "256M".into(),
        "-drive".into(), format!("if=pflash,format=raw,readonly=on,file={}", lock.ovmf_fd()?.path.display()),
        "-drive".into(), format!("format=raw,file=fat:rw:{}", esp_dir.display()),
        "-serial".into(), format!("file:{}", serial_log.display()),
        "-display".into(), "none".into(),
        "-no-reboot".into(),
    ];

    let res = run_command_with_timeout(&lock.qemu_exe()?.path, &args, None, &[], timeout)?;
    let txt = fs::read_to_string(&serial_log).unwrap_or_default();
    let clean_exit = !res.timed_out && res.exit_code == Some(0);
    Ok((txt, clean_exit))
}

fn build_standalone_efi(
    lock: &ToolLock,
    root: &Path,
    out_dir: &Path,
    src_path: &Path,
    job_name: &str,
    esp_subdir: &str,
    cache_dir: &Path,
) -> Result<(PathBuf, PathBuf), String> {
    let esp_boot = out_dir.join(esp_subdir).join("EFI").join("BOOT");
    fs::create_dir_all(&esp_boot).map_err(|e| e.to_string())?;
    let efi_out = esp_boot.join("BOOTX64.EFI");
    let map_out = out_dir.join(format!("{job_name}.map"));
    let dep_out = out_dir.join(format!("{job_name}.d"));

    let args: Vec<String> = vec![
        "--edition".into(), "2021".into(),
        "--target".into(), "x86_64-pc-windows-msvc".into(),
        "-C".into(), "panic=abort".into(),
        "-C".into(), "overflow-checks=on".into(),
        "-C".into(), "opt-level=2".into(),
        "-C".into(), "target-feature=-sse,-sse2".into(),
        "-C".into(), "no-vectorize-loops".into(),
        "-C".into(), "no-vectorize-slp".into(),
        "-C".into(), format!("linker={}", lock.lld_exe()?.path.display()),
        "-C".into(), "link-self-contained=no".into(),
        "-C".into(), "linker-flavor=lld-link".into(),
        "-C".into(), "link-arg=/subsystem:efi_application".into(),
        "-C".into(), "link-arg=/entry:efi_main".into(),
        "-C".into(), "link-arg=/nodefaultlib".into(),
        "-C".into(), "link-arg=/Brepro".into(),
        "-C".into(), "link-arg=/DEBUG:NONE".into(),
        "-C".into(), format!("link-arg=/map:{}", map_out.display()),
    ];

    let outputs = vec![
        ("BOOTX64.EFI".into(), efi_out.clone()),
        (format!("{job_name}.map"), map_out.clone()),
    ];

    let res = compile_rustc_with_depfile(
        lock,
        root,
        job_name,
        src_path,
        &[],
        &args,
        &outputs,
        &dep_out,
        cache_dir,
        Duration::from_secs(60),
    )?;
    if !res.undeclared_reads.is_empty() {
        return Err(format!("R3 UNDECLARED READS in {job_name}: {:?}", res.undeclared_reads));
    }
    if !res.ok {
        return Err(format!("FAIL compiling {job_name}:\n{}", res.log));
    }
    Ok((efi_out, map_out))
}

fn run_probe_m1b(lock: &ToolLock, root: &Path, run_qemu: bool) -> Result<(), String> {
    let out_dir = root.join("out");
    let cache_dir = out_dir.join("ecs-cache");
    let src = root.join("probes").join("m1b_probe.rs");
    let (efi_out, map_out) = build_standalone_efi(
        lock, root, &out_dir, &src, "probe-m1b", "esp-m1b", &cache_dir,
    )?;
    let efi_sha = to_hex(&sha256_file_bytes(&efi_out).map_err(|e| e.to_string())?);
    let efi_sz = fs::metadata(&efi_out).map_err(|e| e.to_string())?.len();
    println!("Built M1b probe: {} ({efi_sz} bytes, sha256={efi_sha})", efi_out.display());

    let da = audit_efi_disasm(lock, &efi_out, 0, false)?;
    let st = inspect_efi_stack(&efi_out, 4096)?;
    check_map_no_cxx_frame_handler(&map_out)?;
    if !da.simd_hits.is_empty() || !da.banned_priv_hits.is_empty() || !st.violations.is_empty() {
        return Err(format!(
            "FAIL M1b binary gates: simd={:?} priv={:?} stack={:?}",
            da.simd_hits, da.banned_priv_hits, st.violations
        ));
    }
    println!(
        "PASS M1b Gates 5/5b/6: 0 SIMD/x87, 0 banned priv, {} .pdata fns, max={}B <= 4096B.",
        st.entry_count, st.max_single_frame_bytes
    );

    if run_qemu {
        let (serial, exited) = run_qemu_with_cpu(
            lock,
            &out_dir,
            "esp-m1b",
            "qemu-m1b-serial.log",
            "max",
            Duration::from_secs(30),
        )?;
        if !exited || !serial.contains("=== M1B SECURITY PROBE COMPLETE ===") || !serial.contains("FILE_WRITE: code=0") {
            return Err(format!("FAIL M1b QEMU (clean_exit={exited}):\n{serial}"));
        }
        println!("PASS M1b QEMU (exited={exited}, FILE_WRITE verified inside UEFI):");
        println!("{serial}");
    }
    Ok(())
}

fn run_spike_ring3(lock: &ToolLock, root: &Path, run_qemu: bool) -> Result<(), String> {
    let out_dir = root.join("out");
    let cache_dir = out_dir.join("ecs-cache");
    let src = root.join("probes").join("ring3_spike.rs");
    let (efi_out, map_out) = build_standalone_efi(
        lock, root, &out_dir, &src, "spike-ring3", "esp-ring3", &cache_dir,
    )?;
    let efi_sha = to_hex(&sha256_file_bytes(&efi_out).map_err(|e| e.to_string())?);
    let efi_sz = fs::metadata(&efi_out).map_err(|e| e.to_string())?.len();
    println!("Built Ring-3 KPTI spike: {} ({efi_sz} bytes, sha256={efi_sha})", efi_out.display());

    let da = audit_efi_disasm(lock, &efi_out, 0, false)?;
    let st = inspect_efi_stack(&efi_out, 4096)?;
    check_map_no_cxx_frame_handler(&map_out)?;
    if !da.simd_hits.is_empty() || !da.banned_priv_hits.is_empty() || !st.violations.is_empty() {
        return Err(format!(
            "FAIL Ring-3 spike binary gates: simd={:?} priv={:?} stack={:?}",
            da.simd_hits, da.banned_priv_hits, st.violations
        ));
    }
    let kpti_sz = da.kpti_vsize.unwrap_or(0);
    if kpti_sz == 0 || kpti_sz > 4096 {
        return Err(format!("FAIL Ring-3 spike: .kpti section missing or > 4096B (vsize={kpti_sz})"));
    }
    let census_str: Vec<String> = da.priv_census.iter().map(|(k, v)| format!("{k}={v}")).collect();
    println!(
        "PASS Ring-3 Spike Gates 5/5b/6: 0 SIMD/x87, 0 banned priv, .kpti={}B <= 4096B, {} .pdata fns (max={}B <= 4096B), census: {}.",
        kpti_sz, st.entry_count, st.max_single_frame_bytes, census_str.join(", ")
    );

    if run_qemu {
        let (serial, exited) = run_qemu_with_cpu(
            lock,
            &out_dir,
            "esp-ring3",
            "qemu-ring3-serial.log",
            "max",
            Duration::from_secs(30),
        )?;
        let required = [
            "R3_SPIKE_T1_GDT_KPTI: PASS",
            "R3_SPIKE_T2_EXIT_BY_FAULT: PASS",
            "R3_SPIKE_T3_DF_CLD_CLAC: PASS",
            "R3_SPIKE_T4_KREAD_PF: PASS",
            "R3_SPIKE_T5_PRIV_TSD_GP: PASS",
            "R3_SPIKE_T6_SSE_TRAP: PASS",
            "R3_SPIKE_T7_SYSCALL_UD: PASS",
            "R3_SPIKE_T8_PREEMPT_IDLE: PASS",
            "=== SPIKE_RING3_ALL_8_PASS ===",
        ];
        let missing: Vec<&str> = required.iter().copied().filter(|m| !serial.contains(m)).collect();
        if !exited || !missing.is_empty() {
            return Err(format!(
                "FAIL Ring-3 spike QEMU (clean_exit={exited}): missing {missing:?}\n{serial}"
            ));
        }
        println!("PASS Ring-3 Spike QEMU (exited={exited}, 8/8 checks verified):");
        println!("{serial}");
    }
    Ok(())
}

fn common_kernel_rustc_args() -> Vec<String> {
    vec![
        "--edition".into(), "2021".into(),
        "--target".into(), "x86_64-pc-windows-msvc".into(),
        "-C".into(), "panic=abort".into(),
        "-C".into(), "overflow-checks=on".into(),
        "-C".into(), "opt-level=2".into(),
        "-C".into(), "target-feature=-sse,-sse2".into(),
        "-C".into(), "no-vectorize-loops".into(),
        "-C".into(), "no-vectorize-slp".into(),
    ]
}

pub(crate) const BLANG_TEMPLATES: [&str; 6] = [
    "hello_v3.block",
    "sort4096_v3.block",
    "create_engine_v3.block",
    "fastcut_play_v3.block",
    "fast_search_v3.block",
    "soldiers_10k_v3.block",
];

// Check length-prefixed Rust symbols and exact demangled names. In
// particular assemble_into and s1_packed_with are legal.
fn check_blang_map(path: &Path) -> Result<(), String> {
    let map = fs::read_to_string(path).map_err(|e| e.to_string())?;
    if !["Preferred load address", "efi_main", ".text"]
        .iter()
        .all(|s| map.contains(s))
    {
        return Err(format!("L8 missing link map contents {}", path.display()));
    }
    let forbidden = [
        "block_ir",
        "block_emit",
        "block_emit_v1",
        "block_rewrite_v1",
        "block_rewrite_v2",
        "block_algebra_v1",
        "block_q16_v2",
        "block_ir_v2",
        "block_emit_v2_isa",
        "block_emit_v2_ops",
        "system_isolation_v1",
        "eval_sort",
        "eval_program_v3",
        "pack_program_v3",
        "pack_chunk_v3",
        "s1_packed",
        "assemble",
        "emit_v3",
    ];
    for line in map.lines() {
        let Some((section, offset)) = line
            .split_whitespace()
            .next()
            .and_then(|s| s.split_once(':'))
        else {
            continue;
        };
        if section.is_empty()
            || offset.is_empty()
            || !section
                .bytes()
                .chain(offset.bytes())
                .all(|b| b.is_ascii_hexdigit())
        {
            continue;
        }
        let has = |s: &str| {
            line.match_indices(s).any(|(i, _)| {
                let prefix = &line[..i];
                let digits = prefix.trim_end_matches(|c: char| c.is_ascii_digit());
                let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
                prefix[digits.len()..].parse::<usize>() == Ok(s.len())
                    || (!prefix.ends_with(ident) && !line[i + s.len()..].starts_with(ident))
                    || (prefix.ends_with("lib") && line[i + s.len()..].starts_with([':', '.']))
            })
        };
        if line.contains("__divti3") || line.contains("__chkstk") || line.contains("ntdll")
            || forbidden.iter().any(|n| has(n))
            || has("Tape") && (has("new") || has("finish"))
            || has("block_emit_v3_ctrl") && has("append")
        {
            return Err(format!("L8 forbidden symbol {}: {line}", path.display()));
        }
    }
    // A stale pre-14 map has no forbidden symbols either.
    for required in ["blang_v3_front", "pack_program_into", "pack_chunk_into"] {
        if !map.contains(required) {
            return Err(format!("L8 missing {required} in {}", path.display()));
        }
    }
    println!("PASS [L8] {} forbidden=0 __divti3=0", path.display());
    Ok(())
}

// COFF resolves even the host packers' references before discarding their
// COMDATs. Generate just the import declaration with the pinned linker.
// No CRT implementation is linked. A single live use must fail both the
// import-directory check below and the symbol gate, even on cache hits.
fn stack_probe_declaration(lock: &ToolLock, dir: &Path) -> Result<PathBuf, String> {
    let def = dir.join("dead-stack.def");
    let lib = dir.join("dead-stack.lib");
    fs::write(&def, b"LIBRARY ntdll.dll\nEXPORTS\n    __chkstk\n").map_err(|e| e.to_string())?;
    let args = vec!["-flavor".into(), "link".into(), "/lib".into(), "/machine:x64".into(),
        format!("/def:{}", def.display()), format!("/out:{}", lib.display())];
    let res = runner::run_command_with_timeout(&lock.lld_exe()?.path, &args, Some(dir),
        &[], Duration::from_secs(10))?;
    if res.timed_out || res.exit_code != Some(0)
        || sha256_file(&lib).map_err(|e| e.to_string())? != "a84c01a227d7ba417c2188a378854e0bba0a9d25988e6c8af1fa98cfc00bd55f" {
        return Err(format!("unexpected stack probe declaration {}", res.stderr));
    }
    Ok(lib)
}

fn check_no_imports(efi: &Path) -> Result<(), String> {
    let image = fs::read(efi).map_err(|e| e.to_string())?;
    let pe = image.get(60..64).ok_or("short DOS header")?;
    let pe = u32::from_le_bytes(pe.try_into().map_err(|_| "PE offset")?) as usize;
    let optional = pe + 24;
    let dirs = optional + 112;
    if image.get(pe..pe + 4) != Some(b"PE\0\0")
        || image.get(optional..optional + 2) != Some(&[11, 2])
        || image.get(dirs-4..dirs) != Some(&16u32.to_le_bytes())
        || [1, 11, 12, 13].iter().any(|&index| {
            let i = dirs + index * 8;
            image.get(i..i + 8) != Some(&[0; 8])
        }) {
        return Err(format!("not a freestanding PE32+ image: {}", efi.display()));
    }
    println!("PASS PE32+ imports=0 bound=0 IAT=0 delayed=0");
    Ok(())
}

fn build_kernel_variant(
    lock: &ToolLock,
    root: &Path,
    out_dir: &Path,
    rlibs: &BTreeMap<String, PathBuf>,
    esp_subdir: &str,
    extra_cfgs: &[&str],
    cache_dir: &Path,
    metrics: &mut BuildMetrics,
) -> Result<(PathBuf, PathBuf), String> {
    let hal_dir = root.join("kernel").join("hal").join("src");
    let core_dir = root.join("kernel").join("core").join("src");
    let hal_root = hal_dir.join("lib.rs");
    let core_root = core_dir.join("lib.rs");
    let kernel_src = root.join("kernel").join("src").join("main.rs");

    let mut hal_files = Vec::new();
    collect_rs_recursive(&hal_dir, &mut hal_files)?;
    let mut core_files = Vec::new();
    collect_rs_recursive(&core_dir, &mut core_files)?;

    let klib_dir = out_dir.join("kernel-libs").join(esp_subdir);
    fs::create_dir_all(&klib_dir).map_err(|e| e.to_string())?;
    let hal_rlib = klib_dir.join("libkernel_hal.rlib");
    let hal_dep = klib_dir.join("kernel_hal.d");
    let core_rlib = klib_dir.join("libkernel_core.rlib");
    let core_dep = klib_dir.join("kernel_core.d");

    // -----------------------------------------------------------------------
    // Layer 1: `kernel_hal` (rlib) — links ONLY Layer 0 Verus crates (NO kernel_core!)
    // -----------------------------------------------------------------------
    let mut hal_args = common_kernel_rustc_args();
    hal_args.push("--crate-type=rlib".into());
    hal_args.push("--crate-name=kernel_hal".into());
    let mut hal_inputs: Vec<PathBuf> = hal_files
        .iter()
        .filter(|p| *p != &hal_root)
        .cloned()
        .collect();
    for (cname, rpath) in rlibs {
        if !matches!(
            cname.as_str(),
            "block_ir_v3" | "block_emit_v3_ops" | "block_emit_v3_isa" |
            "auth_fsm" | "membrane_cap" | "noninterference_lock" | "shadow_fb" | "nuc_policy_v2" | "prod_display_v2" | "boot_parse_v2" | "pci_seal_v2" | "hw_seal_v2" |
            "aead_chacha20" | "argon2id_mem" | "tpm2_aem" | "lba_wall" | "vtd_nvme_rw" | "nvme_rw_walled" |
            "kbd_ps2" | "term_grid" | "term_dirty" | "term_fb" | "boot_guards" | "ptable" | "cap_pt" | "vtd" | "sha256" | "huge_pool" | "vtd_nvme" | "nvme_ro" | "sha256_stream" | "airlock_pack"
                | "validator" | "sched" | "sys_gov" | "beat_pub" | "beat_pub_v2_geom" | "beat_pub_v2" | "validator_v2" | "v1l_cache_audit_v2" | "system_isolation_v2"
        ) {
            continue;
        }
        hal_args.push("--extern".into());
        hal_args.push(format!("{cname}={}", rpath.display()));
        hal_inputs.push(rpath.clone());
    }
    for cfg in extra_cfgs {
        hal_args.push("--cfg".into());
        hal_args.push((*cfg).into());
    }
    hal_args.push("-L".into());
    hal_args.push(format!("dependency={}", lock.verus_core_dir.display()));
    hal_args.push("-L".into());
    hal_args.push(format!("dependency={}", out_dir.join("verified").display()));

    let hal_outputs = vec![("libkernel_hal.rlib".into(), hal_rlib.clone())];
    let hal_job = format!("kernel_hal:{esp_subdir}");
    let hal_res = compile_rustc_with_depfile(
        lock,
        root,
        &hal_job,
        &hal_root,
        &hal_inputs,
        &hal_args,
        &hal_outputs,
        &hal_dep,
        cache_dir,
        Duration::from_secs(60),
    )?;
    if !hal_res.undeclared_reads.is_empty() {
        return Err(format!(
            "R3 UNDECLARED READS in {hal_job}: {:?}",
            hal_res.undeclared_reads
        ));
    }
    if !hal_res.ok {
        return Err(format!("FAIL compiling {hal_job}:\n{}", hal_res.log));
    }
    if hal_res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }

    // -----------------------------------------------------------------------
    // Layer 2: `kernel_core` (rlib) — ENFORCED `-F unsafe-code` by rustc itself!
    // -----------------------------------------------------------------------
    let mut core_args = common_kernel_rustc_args();
    core_args.push("--crate-type=rlib".into());
    core_args.push("--crate-name=kernel_core".into());
    core_args.push("-F".into());
    core_args.push("unsafe-code".into());
    let mut core_inputs: Vec<PathBuf> = core_files
        .iter()
        .filter(|p| *p != &core_root)
        .cloned()
        .collect();
    for cname in ["auth_fsm", "membrane_cap", "noninterference_lock", "shadow_fb", "kbd_ps2", "aux_ps2", "term_grid", "term_dirty", "term_fb", "cfnt_cov", "ui_view_proj", "huge_pool", "vtd_nvme", "nvme_ro", "sha256_stream", "airlock_pack", "boot_guards", "slots", "sha256", "cap_pt", "validator", "sched", "beat_pub", "beat_pub_v2_geom", "beat_pub_v2", "block_ir_v1",
        "block_ir_v3", "block_emit_v3_isa", "block_emit_v3_ops", "block_emit_v3_ctrl", "block_emit_v3_sem"] {
        if let Some(rpath) = rlibs.get(cname) {
            core_args.push("--extern".into());
            core_args.push(format!("{cname}={}", rpath.display()));
            core_inputs.push(rpath.clone());
        }
    }
    for file in BLANG_TEMPLATES {
        core_inputs.push(root.join("blockc/examples").join(file));
    }
    core_args.push("--extern".into());
    core_args.push(format!("kernel_hal={}", hal_rlib.display()));
    core_inputs.push(hal_rlib.clone());
    for cfg in extra_cfgs {
        core_args.extend(["--cfg".into(), (*cfg).into()]);
    }
    core_args.push("-L".into());
    core_args.push(format!("dependency={}", lock.verus_core_dir.display()));
    core_args.push("-L".into());
    core_args.push(format!("dependency={}", out_dir.join("verified").display()));
    core_args.push("-L".into());
    core_args.push(format!("dependency={}", klib_dir.display()));

    let core_outputs = vec![("libkernel_core.rlib".into(), core_rlib.clone())];
    let core_job = format!("kernel_core:{esp_subdir}");
    let core_res = compile_rustc_with_depfile(
        lock,
        root,
        &core_job,
        &core_root,
        &core_inputs,
        &core_args,
        &core_outputs,
        &core_dep,
        cache_dir,
        Duration::from_secs(60),
    )?;
    if !core_res.undeclared_reads.is_empty() {
        return Err(format!(
            "R3 UNDECLARED READS in {core_job}: {:?}",
            core_res.undeclared_reads
        ));
    }
    if !core_res.ok {
        return Err(format!("FAIL compiling {core_job}:\n{}", core_res.log));
    }
    if core_res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }

    // -----------------------------------------------------------------------
    // Layer 3: `kernel` UEFI binary (`kernel/src/main.rs`, thin ~30-line entry)
    // -----------------------------------------------------------------------
    let esp_boot = out_dir.join(esp_subdir).join("EFI").join("BOOT");
    fs::create_dir_all(&esp_boot).map_err(|e| e.to_string())?;
    let efi_out = esp_boot.join("BOOTX64.EFI");
    let map_out = out_dir.join(format!("kernel-{esp_subdir}.map"));
    let dep_out = out_dir.join(format!("kernel-{esp_subdir}.d"));

    let mut args = common_kernel_rustc_args();
    args.extend([
        "-C".into(), format!("linker={}", lock.lld_exe()?.path.display()),
        "-C".into(), "linker-flavor=lld-link".into(),
        "-C".into(), "link-arg=/subsystem:efi_application".into(),
        "-C".into(), "link-arg=/entry:efi_main".into(),
        "-C".into(), "link-arg=/nodefaultlib".into(),
        "-C".into(), "link-arg=/Brepro".into(),
        "-C".into(), "link-arg=/DEBUG:NONE".into(),
        "-C".into(), format!("link-arg=/map:{}", map_out.display()),
    ]);

    let probe = stack_probe_declaration(lock, &klib_dir)?;
    args.push(format!("-Clink-arg={}", probe.display()));
    let mut extra_inputs: Vec<PathBuf> = vec![probe];
    args.push("--extern".into());
    args.push(format!("kernel_hal={}", hal_rlib.display()));
    extra_inputs.push(hal_rlib.clone());
    args.push("--extern".into());
    args.push(format!("kernel_core={}", core_rlib.display()));
    extra_inputs.push(core_rlib.clone());
    for rpath in rlibs.values() {
        extra_inputs.push(rpath.clone());
    }
    args.push("-L".into());
    args.push(format!("dependency={}", lock.verus_core_dir.display()));
    args.push("-L".into());
    args.push(format!("dependency={}", out_dir.join("verified").display()));
    args.push("-L".into());
    args.push(format!("dependency={}", klib_dir.display()));

    let outputs = vec![
        ("BOOTX64.EFI".into(), efi_out.clone()),
        (format!("kernel-{esp_subdir}.map"), map_out.clone()),
    ];

    let job_name = format!("kernel:{esp_subdir}");
    let res = compile_rustc_with_depfile(
        lock,
        root,
        &job_name,
        &kernel_src,
        &extra_inputs,
        &args,
        &outputs,
        &dep_out,
        cache_dir,
        Duration::from_secs(60),
    )?;

    if !res.undeclared_reads.is_empty() {
        return Err(format!(
            "R3 UNDECLARED READS in {job_name}: {:?}",
            res.undeclared_reads
        ));
    }
    if !res.ok {
        return Err(format!("FAIL compiling {job_name}:\n{}", res.log));
    }
    if res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }
    check_no_imports(&efi_out)?;
    check_blang_map(&map_out)?;
    Ok((efi_out, map_out))
}

/// Phase 18D/19A: Compiles one standalone unprivileged Ring-3 domain (`userspace/<dir_name>`)
/// with the exact locked `rustc` + `lld-link`, audits `0` imports / `0` `.reloc` / `0` W+X /
/// `0` SIMD / `0` Ring-0 privileged ops, and emits flat Verus-validated `R3B1` static rlib.
#[allow(clippy::too_many_arguments)]
fn build_r3_bundle(
    lock: &ToolLock,
    root: &Path,
    out_dir: &Path,
    cache_dir: &Path,
    metrics: &mut BuildMetrics,
    dir_name: &str,
    dom_tag: &str,
    entry_sym: &str,
    blob_crate: &str,
    static_name: &str,
    cmd_pages: u32,
    stk_pages: u32,
    out_pages: u32,
) -> Result<(PathBuf, gates::R3PackReport), String> {
    let r3_dir = root.join("userspace").join(dir_name).join("src");
    let r3_entry = r3_dir.join("main.rs");
    let mut r3_files = Vec::new();
    collect_rs_recursive(&r3_dir, &mut r3_files)?;
    let r3_inputs: Vec<PathBuf> = r3_files.into_iter().filter(|p| p != &r3_entry).collect();

    let out_r3 = out_dir.join("r3");
    fs::create_dir_all(&out_r3).map_err(|e| e.to_string())?;
    let r3_efi = out_r3.join(format!("{dir_name}.efi"));
    let r3_dep = out_r3.join(format!("{dir_name}.d"));
    let r3_bundle = out_r3.join(format!("{dir_name}.r3b"));

    let mut args = common_kernel_rustc_args();
    args.extend([
        "-C".into(), "opt-level=s".into(),
        "-C".into(), "codegen-units=1".into(),
        "-C".into(), format!("linker={}", lock.lld_exe()?.path.display()),
        "-C".into(), "linker-flavor=lld-link".into(),
        "-C".into(), "link-arg=/subsystem:efi_application".into(),
        "-C".into(), format!("link-arg=/entry:{entry_sym}"),
        "-C".into(), "link-arg=/nodefaultlib".into(),
        "-C".into(), "link-arg=/Brepro".into(),
        "-C".into(), "link-arg=/DEBUG:NONE".into(),
        "-C".into(), "link-arg=/FILEALIGN:4096".into(),
        "-C".into(), "link-arg=/FIXED".into(),
        "-C".into(), "link-arg=/DYNAMICBASE:NO".into(),
        "-C".into(), "link-arg=/OPT:REF".into(),
        "-C".into(), "link-arg=/OPT:ICF".into(),
        "-C".into(), "link-arg=/BASE:0x10000000000".into(),
    ]);

    let label = format!("{dir_name}:{dom_tag}");
    let outputs = vec![(format!("{dir_name}.efi"), r3_efi.clone())];
    let res = compile_rustc_with_depfile(
        lock,
        root,
        &label,
        &r3_entry,
        &r3_inputs,
        &args,
        &outputs,
        &r3_dep,
        cache_dir,
        Duration::from_secs(60),
    )?;
    if !res.undeclared_reads.is_empty() {
        return Err(format!("R3 UNDECLARED READS in {label}: {:?}", res.undeclared_reads));
    }
    if !res.ok {
        return Err(format!("FAIL compiling {label}:\n{}", res.log));
    }
    if res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }
    let (bytes, rep) = gates::pack_pe_to_r3b1(lock, &r3_efi, cmd_pages, stk_pages, out_pages)?;
    fs::write(&r3_bundle, &bytes)
        .map_err(|e| format!("failed writing {}: {e}", r3_bundle.display()))?;

    let blob_rs = out_r3.join(format!("{blob_crate}.rs"));
    let blob_rlib = out_r3.join(format!("lib{blob_crate}.rlib"));
    let blob_dep = out_r3.join(format!("{blob_crate}.d"));
    let mut rs_src = String::with_capacity(bytes.len() * 5 + 128);
    rs_src.push_str("#![no_std]\n#![forbid(unsafe_code)]\npub static ");
    rs_src.push_str(static_name);
    rs_src.push_str(": [u8; ");
    rs_src.push_str(&bytes.len().to_string());
    rs_src.push_str("] = [\n");
    for chunk in bytes.chunks(16) {
        rs_src.push_str("    ");
        for b in chunk {
            rs_src.push_str(&format!("0x{b:02x},"));
        }
        rs_src.push('\n');
    }
    rs_src.push_str("];\n");
    fs::write(&blob_rs, &rs_src)
        .map_err(|e| format!("failed writing {}: {e}", blob_rs.display()))?;

    let mut b_args = common_kernel_rustc_args();
    b_args.extend([
        "--crate-type=rlib".into(),
        format!("--crate-name={blob_crate}"),
        "-F".into(), "unsafe-code".into(),
    ]);
    let b_label = format!("{blob_crate}:{dom_tag}");
    let b_outputs = vec![(format!("lib{blob_crate}.rlib"), blob_rlib.clone())];
    let b_res = compile_rustc_with_depfile(
        lock,
        root,
        &b_label,
        &blob_rs,
        &[],
        &b_args,
        &b_outputs,
        &blob_dep,
        cache_dir,
        Duration::from_secs(30),
    )?;
    if !b_res.undeclared_reads.is_empty() || !b_res.ok {
        return Err(format!("FAIL compiling {b_label}: {:?}\n{}", b_res.undeclared_reads, b_res.log));
    }
    if b_res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }

    println!(
        "OK: Ring-3 {dom_tag} ({dir_name}) R3B1 packed (rx={}+{}p/{}B entry=+0x{:x}, ro={}+{}p/{}B, rw={}+{}p, cmd={}p, stk={}p, out={}p, pool={}/128p, {} insns, {} B total, 0 relocs, 0 imports, 0 SIMD/priv).",
        rep.rx_slot, rep.rx_pages, rep.rx_bytes, rep.entry_off,
        rep.ro_slot, rep.ro_pages, rep.ro_bytes,
        rep.rw_slot, rep.rw_pages,
        cmd_pages, rep.stk_pages, rep.out_pages, rep.total_pool_pages,
        rep.insn_count, rep.bundle_bytes
    );
    Ok((blob_rlib, rep))
}

/// Phase 0 Microkernel v2 Production Binary (`out/esp-prod/EFI/BOOT/BOOTX64.EFI`).
/// Links the EXACT already-compiled `libkernel_hal.rlib` from `esp` (zero verify/prod HAL drift!)
/// together with `#![forbid(unsafe_code)]` `kernel_prod_core` (`-F unsafe-code`) and thin `kernel/prod/src/main.rs`.
fn build_prod_kernel(
    lock: &ToolLock,
    root: &Path,
    out_dir: &Path,
    rlibs: &BTreeMap<String, PathBuf>,
    cache_dir: &Path,
    metrics: &mut BuildMetrics,
) -> Result<(PathBuf, PathBuf), String> {
    let shared_hal_rlib = out_dir.join("kernel-libs").join("esp").join("libkernel_hal.rlib");
    if !shared_hal_rlib.exists() {
        return Err(format!(
            "missing shared libkernel_hal.rlib for prod link: {}",
            shared_hal_rlib.display()
        ));
    }

    let (r3_lockart_blob_rlib, _r3_rep) = build_r3_bundle(
        lock, root, out_dir, cache_dir, metrics,
        "r3_lockart", "dom2", "lockart_entry", "r3_lockart_blob", "LOCKART_R3_BUNDLE",
        1, 2, 12,
    )?;
    let (r3_workspace_blob_rlib, _r3_ws_rep) = build_r3_bundle(
        lock, root, out_dir, cache_dir, metrics,
        "r3_workspace", "dom7", "workspace_entry", "r3_workspace_blob", "WORKSPACE_R3_BUNDLE",
        13, 2, 64,
    )?;
    let (r3_vaultfs_blob_rlib, _r3_vfs_rep) = build_r3_bundle(
        lock, root, out_dir, cache_dir, metrics,
        "r3_vaultfs", "dom8", "vaultfs_entry", "r3_vaultfs_blob", "VAULTFS_R3_BUNDLE",
        2, 2, 2,
    )?;

    let prod_core_dir = root.join("kernel").join("prod_core").join("src");
    let prod_core_root = prod_core_dir.join("lib.rs");
    let prod_entry_src = root.join("kernel").join("prod").join("src").join("main.rs");

    let mut prod_core_files = Vec::new();
    collect_rs_recursive(&prod_core_dir, &mut prod_core_files)?;

    let klib_dir = out_dir.join("kernel-libs").join("esp-prod");
    fs::create_dir_all(&klib_dir).map_err(|e| e.to_string())?;
    let prod_core_rlib = klib_dir.join("libkernel_prod_core.rlib");
    let prod_core_dep = klib_dir.join("kernel_prod_core.d");

    // Layer 2 Production Core (`kernel_prod_core`) — ENFORCED `-F unsafe-code`; links ONLY HAL + verified crates!
    // Use `opt-level=s` for Layer-2 orchestration/UI (keeps `kernel_hal` + all verified crypto crates at `opt-level=2`).
    let mut core_args = common_kernel_rustc_args();
    core_args.push("-C".into());
    core_args.push("opt-level=s".into());
    core_args.push("--crate-type=rlib".into());
    core_args.push("--crate-name=kernel_prod_core".into());
    core_args.push("-F".into());
    core_args.push("unsafe-code".into());
    let mut core_inputs: Vec<PathBuf> = prod_core_files
        .iter()
        .filter(|p| *p != &prod_core_root)
        .cloned()
        .collect();
    core_args.push("--extern".into());
    core_args.push(format!("r3_lockart_blob={}", r3_lockart_blob_rlib.display()));
    core_inputs.push(r3_lockart_blob_rlib.clone());
    core_args.push("--extern".into());
    core_args.push(format!("r3_workspace_blob={}", r3_workspace_blob_rlib.display()));
    core_inputs.push(r3_workspace_blob_rlib.clone());
    core_args.push("--extern".into());
    core_args.push(format!("r3_vaultfs_blob={}", r3_vaultfs_blob_rlib.display()));
    core_inputs.push(r3_vaultfs_blob_rlib.clone());
    for cname in [
        "boot_guards", "boot_parse_v2", "pci_seal_v2", "hw_seal_v2", "sha256",
        "nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2",
        "nuc_init_v2", "nuc_syscall_v2", "nuc_if_v2",
        "aead_chacha20", "argon2id_mem", "lba_wall", "vtd_nvme_rw", "nvme_rw_walled",
        "tpm2_aem", "prod_display_v2", "noninterference_lock", "sys_theorem_v2", "auth_fsm", "kbd_ps2", "aux_ps2", "session_v2",
        "app_foundation_v1", "app_edit_v1",
        "block_ir_v1", "block_emit_v1", "validator",
    ] {
        let rpath = rlibs
            .get(cname)
            .ok_or_else(|| format!("missing verified rlib `{cname}` for kernel_prod_core"))?;
        core_args.push("--extern".into());
        core_args.push(format!("{cname}={}", rpath.display()));
        core_inputs.push(rpath.clone());
    }
    core_args.push("--extern".into());
    core_args.push(format!("kernel_hal={}", shared_hal_rlib.display()));
    core_inputs.push(shared_hal_rlib.clone());
    core_args.push("-L".into());
    core_args.push(format!("dependency={}", lock.verus_core_dir.display()));
    core_args.push("-L".into());
    core_args.push(format!("dependency={}", out_dir.join("verified").display()));
    core_args.push("-L".into());
    core_args.push(format!("dependency={}", out_dir.join("kernel-libs").join("esp").display()));

    let core_outputs = vec![("libkernel_prod_core.rlib".into(), prod_core_rlib.clone())];
    let core_res = compile_rustc_with_depfile(
        lock,
        root,
        "kernel_prod_core:esp-prod",
        &prod_core_root,
        &core_inputs,
        &core_args,
        &core_outputs,
        &prod_core_dep,
        cache_dir,
        Duration::from_secs(60),
    )?;
    if !core_res.undeclared_reads.is_empty() {
        return Err(format!(
            "R3 UNDECLARED READS in kernel_prod_core:esp-prod: {:?}",
            core_res.undeclared_reads
        ));
    }
    if !core_res.ok {
        return Err(format!("FAIL compiling kernel_prod_core:esp-prod:\n{}", core_res.log));
    }
    if core_res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }

    // Layer 3 Production UEFI binary (`out/esp-prod/EFI/BOOT/BOOTX64.EFI`)
    let esp_boot = out_dir.join("esp-prod").join("EFI").join("BOOT");
    fs::create_dir_all(&esp_boot).map_err(|e| e.to_string())?;
    let efi_out = esp_boot.join("BOOTX64.EFI");
    let map_out = out_dir.join("kernel-esp-prod.map");
    let dep_out = out_dir.join("kernel-esp-prod.d");

    let mut args = common_kernel_rustc_args();
    args.extend([
        "-C".into(), format!("linker={}", lock.lld_exe()?.path.display()),
        "-C".into(), "linker-flavor=lld-link".into(),
        "-C".into(), "link-arg=/subsystem:efi_application".into(),
        "-C".into(), "link-arg=/entry:efi_main".into(),
        "-C".into(), "link-arg=/nodefaultlib".into(),
        "-C".into(), "link-arg=/Brepro".into(),
        "-C".into(), "link-arg=/DEBUG:NONE".into(),
        "-C".into(), format!("link-arg=/map:{}", map_out.display()),
    ]);

    let probe = stack_probe_declaration(lock, &klib_dir)?;
    args.push(format!("-Clink-arg={}", probe.display()));
    let mut extra_inputs: Vec<PathBuf> = vec![probe];
    args.push("--extern".into());
    args.push(format!("kernel_hal={}", shared_hal_rlib.display()));
    extra_inputs.push(shared_hal_rlib.clone());
    args.push("--extern".into());
    args.push(format!("kernel_prod_core={}", prod_core_rlib.display()));
    extra_inputs.push(prod_core_rlib.clone());
    for rpath in rlibs.values() {
        extra_inputs.push(rpath.clone());
    }
    args.push("-L".into());
    args.push(format!("dependency={}", lock.verus_core_dir.display()));
    args.push("-L".into());
    args.push(format!("dependency={}", out_dir.join("verified").display()));
    args.push("-L".into());
    args.push(format!("dependency={}", out_dir.join("kernel-libs").join("esp").display()));
    args.push("-L".into());
    args.push(format!("dependency={}", klib_dir.display()));
    args.push("-L".into());
    args.push(format!("dependency={}", out_dir.join("r3").display()));
    extra_inputs.push(r3_lockart_blob_rlib);
    extra_inputs.push(r3_workspace_blob_rlib);
    extra_inputs.push(r3_vaultfs_blob_rlib);

    let outputs = vec![
        ("BOOTX64.EFI".into(), efi_out.clone()),
        ("kernel-esp-prod.map".into(), map_out.clone()),
    ];
    let res = compile_rustc_with_depfile(
        lock,
        root,
        "kernel_prod:esp-prod",
        &prod_entry_src,
        &extra_inputs,
        &args,
        &outputs,
        &dep_out,
        cache_dir,
        Duration::from_secs(60),
    )?;
    if !res.undeclared_reads.is_empty() {
        return Err(format!(
            "R3 UNDECLARED READS in kernel_prod:esp-prod: {:?}",
            res.undeclared_reads
        ));
    }
    if !res.ok {
        return Err(format!("FAIL compiling kernel_prod:esp-prod:\n{}", res.log));
    }
    if res.cache_hit {
        metrics.rustc_cached += 1;
    } else {
        metrics.rustc_executed += 1;
    }
    check_no_imports(&efi_out)?;
    Ok((efi_out, map_out))
}

fn print_live_map(root: &Path) -> Result<(), String> {
    println!("=== CREATEOS v2 LIVE ARCHITECTURE MAP (generated directly from source) ===");
    let groups: &[(&str, &str, &str, PathBuf)] = &[
        ("Layer 0 (Verus OS)", "0 unsafe / 0 asm / Gate 8 total", "verified", root.join("verified")),
        ("Layer 1 (HAL)", "ONLY crate allowed unsafe + asm (<=305 lines)", "kernel/hal/src", root.join("kernel").join("hal").join("src")),
        ("Layer 2 (Core)", "#![forbid(unsafe_code)] + rustc -F unsafe-code", "kernel/core/src", root.join("kernel").join("core").join("src")),
        ("Layer 3 (Entry)", "thin UEFI trampoline (0 asm)", "kernel/src", root.join("kernel").join("src")),
        ("Build Verus", "0 unsafe / 0 asm / Gate 8 total", "build/verified", root.join("build").join("verified")),
        ("Build Engine", "pure Rust offline orchestrator", "build/src", root.join("build").join("src")),
    ];
    for (layer, policy, _label, dir) in groups {
        let mut files = Vec::new();
        collect_rs_recursive(dir, &mut files)?;
        println!("\n[{layer}] -- {policy}");
        for f in files {
            let text = fs::read_to_string(&f).unwrap_or_default();
            let line_cnt = text.lines().count();
            let summary = text
                .lines()
                .find(|l| l.trim_start().starts_with("//!"))
                .map(|l| l.trim_start().trim_start_matches("//!").trim())
                .unwrap_or("(no //! header)");
            let rel = f.strip_prefix(root).unwrap_or(&f).to_string_lossy().replace('\\', "/");
            println!("  {rel:<34} ({line_cnt:>4} lines)  {summary}");
        }
    }
    Ok(())
}

const DEFAULT_V1_THREADS: usize = 3;
const DEFAULT_SEED_THREADS: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq)]
enum PipelineGoal { Proof, Build, SoldierControl }

fn run_pipeline(lock: &ToolLock, root: &Path, goal: PipelineGoal, run_qemu: bool,
    crimson_test: bool) -> Result<(), String> {
    let allow_cache = env::var_os("CREATEOS_FRESH_BUILD").is_none();
    run_pipeline_inner(lock, root, goal, run_qemu, crimson_test, true, allow_cache, None, None, Some(DEFAULT_V1_THREADS))?;
    let dir_errs = lock.verify_dirs_clean();
    if !dir_errs.is_empty() {
        return Err(format!("FAIL Gate 1 exit directory audit:\n{}", dir_errs.join("\n")));
    }
    Ok(())
}

/// Gate 2 trust scan for verified crates: enforces ZERO escapes, ZERO out-of-line `mod name;`,
/// and ZERO `rlimit`/`spinoff`/`loop_isolation` tokens on every crate except grandfathering the
/// 2 legacy `#[verifier::rlimit(...)]` attributes already in `block_emit` and `system_isolation`
/// (never allowing any new one).
fn scan_verified_crate_trust(cname: &str, src: &Path, ban_std: bool) -> Result<(Vec<String>, usize), String> {
    let mut base_allow: BTreeSet<&str> = BTreeSet::new();
    if matches!(cname, "auth_fsm" | "membrane_cap" | "nuc_policy_v2" | "tpm2_aem" | "prod_display_v2") {
        base_allow.insert("hal_sealed_token");
    }
    let (all_v, asm_n) = scan_trust_file(src, true, ban_std, &base_allow)?;
    if matches!(cname, "block_emit" | "system_isolation") {
        let mut allow_rlimit: BTreeSet<&str> = base_allow.clone();
        allow_rlimit.insert("rlimit_escape");
        let (other_v, _) = scan_trust_file(src, true, ban_std, &allow_rlimit)?;
        let rlimit_count = all_v.len().saturating_sub(other_v.len());
        if !other_v.is_empty() {
            return Ok((other_v, asm_n));
        }
        if rlimit_count > 2 {
            return Ok((
                vec![format!(
                    "{}: legacy rlimit_escape count grew to {rlimit_count}/2",
                    src.display()
                )],
                asm_n,
            ));
        }
        Ok((Vec::new(), asm_n))
    } else {
        Ok((all_v, asm_n))
    }
}

fn run_pipeline_inner(
    lock: &ToolLock,
    root: &Path,
    goal: PipelineGoal,
    run_qemu: bool,
    crimson_test: bool,
    run_gate1: bool,
    allow_cache: bool,
    snapshots: Option<SnapshotSenders>,
    session_start: Option<Instant>,
    v1_threads: Option<usize>,
) -> Result<(), String> {
    let t_start = Instant::now();
    let out_dir = root.join("out");
    let cache_dir = out_dir.join("ecs-cache");
    let build_ver_out = out_dir.join("build-verified");
    let os_ver_out = out_dir.join("verified");

    let build_verified_crates = [
        ("release_gate", root.join("build").join("verified").join("release_gate.rs"), floor("build/release_gate")?),
        ("release_gate_v2", root.join("build").join("verified").join("release_gate_v2.rs"), floor("build/release_gate_v2")?),
        ("cost_gate", root.join("build").join("verified").join("cost_gate.rs"), floor("build/cost_gate")?),
        ("ecs_graph", root.join("build").join("verified").join("ecs_graph.rs"), floor("build/ecs_graph")?),
    ];
    let os_verified_crates: [OsCrate; 71] = [
        ("boot_guards", root.join("verified").join("boot_guards.rs"), floor("boot_guards")?, &[]),
        ("ptable", root.join("verified").join("ptable.rs"), floor("ptable")?, &[]),
        ("slots", root.join("verified").join("slots.rs"), floor("slots")?, &[]),
        ("cap_pt", root.join("verified").join("cap_pt.rs"), floor("cap_pt")?, &[]),
        ("vtd", root.join("verified").join("vtd.rs"), floor("vtd")?, &[]),
        ("sha256", root.join("verified").join("sha256.rs"), floor("sha256")?, &[]),
        ("validator", root.join("verified").join("validator.rs"), floor("validator")?, &["sha256"]),
        ("sched", root.join("verified").join("sched.rs"), floor("sched")?, &["sha256", "validator"]),
        ("sys_gov", root.join("verified").join("sys_gov.rs"), floor("sys_gov")?, &["cap_pt", "sha256", "validator", "sched"]),
        ("block_ir", root.join("verified").join("block_ir.rs"), floor("block_ir")?, &[]),
        ("block_emit", root.join("verified").join("block_emit.rs"), floor("block_emit")?, &["block_ir", "validator"]),
        ("system_isolation", root.join("verified").join("system_isolation.rs"), floor("system_isolation")?, &["cap_pt", "sha256", "validator", "sched", "sys_gov", "block_ir", "block_emit"]),
        ("block_ir_v1", root.join("verified").join("block_ir_v1.rs"), floor("block_ir_v1")?, &[]),
        ("beat_pub", root.join("verified").join("beat_pub.rs"), floor("beat_pub")?, &["cap_pt"]),
        ("block_rewrite_v1", root.join("verified").join("block_rewrite_v1.rs"), floor("block_rewrite_v1")?, &["block_ir_v1"]),
        ("block_algebra_v1", root.join("verified").join("block_algebra_v1.rs"), floor("block_algebra_v1")?, &["block_ir_v1"]),
        ("block_emit_v1", root.join("verified").join("block_emit_v1.rs"), floor("block_emit_v1")?, &["block_ir_v1", "sha256", "validator"]),
        ("block_q16_v2", root.join("verified/block_q16_v2.rs"), floor("block_q16_v2")?, &["block_ir_v1"]),
        ("beat_pub_v2_geom", root.join("verified/beat_pub_v2_geom.rs"), floor("beat_pub_v2_geom")?, GEOM_V2_DEPS),
        ("nuc_policy_v2", root.join("verified/nuc_policy_v2.rs"), floor("nuc_policy_v2")?, &[]),
        ("aead_chacha20", root.join("verified/aead_chacha20.rs"), floor("aead_chacha20")?, &[]),
        ("argon2id_mem", root.join("verified/argon2id_mem.rs"), floor("argon2id_mem")?, &[]),
        ("tpm2_aem", root.join("verified/tpm2_aem.rs"), floor("tpm2_aem")?, &[]),
        ("lba_wall", root.join("verified/lba_wall.rs"), floor("lba_wall")?, &[]),
        ("vault_fs_v5", root.join("verified/vault_fs_v5.rs"), floor("vault_fs_v5")?, &[]),
        ("block_rewrite_v2", root.join("verified/block_rewrite_v2.rs"), floor("block_rewrite_v2")?, RW2_DEPS),
        ("system_isolation_v1", root.join("verified/system_isolation_v1.rs"), floor("system_isolation_v1")?, SYS_V1_DEPS),
        ("beat_pub_v2", root.join("verified/beat_pub_v2.rs"), floor("beat_pub_v2")?, PUB_V2_DEPS),
        ("block_ir_v2", root.join("verified/block_ir_v2.rs"), floor("block_ir_v2")?, &["block_ir_v1"]),
        ("block_emit_v2_isa", root.join("verified/block_emit_v2_isa.rs"), floor("block_emit_v2_isa")?, ISA_V2_DEPS),
        ("validator_v2", root.join("verified/validator_v2.rs"), floor("validator_v2")?, VALIDATOR_V2_DEPS),
        ("v1l_cache_audit_v2", root.join("verified/v1l_cache_audit_v2.rs"), floor("v1l_cache_audit_v2")?, CACHE_V2_DEPS),
        ("block_ir_v3", root.join("verified/block_ir_v3.rs"), floor("block_ir_v3")?, &["block_ir_v1"]),
        ("block_emit_v3_isa", root.join("verified/block_emit_v3_isa.rs"), floor("block_emit_v3_isa")?, ISA_V3_DEPS),
        ("nuc_cspace_v2", root.join("verified/nuc_cspace_v2.rs"), floor("nuc_cspace_v2")?, &["nuc_policy_v2"]),
        ("block_emit_v3_ops", root.join("verified/block_emit_v3_ops.rs"), floor("block_emit_v3_ops")?, OPS_V3_DEPS),
        ("block_emit_v2_ops", root.join("verified/block_emit_v2_ops.rs"), floor("block_emit_v2_ops")?, OPS_V2_DEPS),
        ("system_isolation_v2", root.join("verified/system_isolation_v2.rs"), floor("system_isolation_v2")?, SYS_V2_DEPS),
        ("block_emit_v3_ctrl", root.join("verified/block_emit_v3_ctrl.rs"), floor("block_emit_v3_ctrl")?, CTRL_V3_DEPS),
        ("nuc_vspace_v2", root.join("verified/nuc_vspace_v2.rs"), floor("nuc_vspace_v2")?, &["nuc_policy_v2", "nuc_cspace_v2"]),
        ("nuc_ipc_sched_v2", root.join("verified/nuc_ipc_sched_v2.rs"), floor("nuc_ipc_sched_v2")?, &["nuc_policy_v2", "nuc_cspace_v2"]),
        ("block_emit_v3_sem", root.join("verified/block_emit_v3_sem.rs"), floor("block_emit_v3_sem")?, SEM_V3_DEPS),
        ("huge_pool", root.join("verified/huge_pool.rs"), floor("huge_pool")?, &[]),
        ("nuc_init_v2", root.join("verified/nuc_init_v2.rs"), floor("nuc_init_v2")?, &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2"]),
        ("sha256_stream", root.join("verified/sha256_stream.rs"), floor("sha256_stream")?, &["sha256"]),
        ("nuc_syscall_v2", root.join("verified/nuc_syscall_v2.rs"), floor("nuc_syscall_v2")?, &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2"]),
        ("vtd_nvme_rw", root.join("verified/vtd_nvme_rw.rs"), floor("vtd_nvme_rw")?, &["vtd", "huge_pool"]),
        ("airlock_pack", root.join("verified/airlock_pack.rs"), floor("airlock_pack")?, &["sha256","sha256_stream","huge_pool"]),
        ("nvme_ro", root.join("verified/nvme_ro.rs"), floor("nvme_ro")?, &["huge_pool"]),
        ("vtd_nvme", root.join("verified/vtd_nvme.rs"), floor("vtd_nvme")?, &["vtd", "huge_pool"]),
        ("nvme_rw_walled", root.join("verified/nvme_rw_walled.rs"), floor("nvme_rw_walled")?, &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"]),
        ("term_grid", root.join("verified/term_grid.rs"), floor("term_grid")?, &[]),
        ("kbd_ps2", root.join("verified/kbd_ps2.rs"), floor("kbd_ps2")?, &[]),
        ("term_dirty", root.join("verified/term_dirty.rs"), floor("term_dirty")?, &["term_grid"]),
        ("nuc_if_v2", root.join("verified/nuc_if_v2.rs"), floor("nuc_if_v2")?, &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2", "nuc_syscall_v2"]),
        ("prod_display_v2", root.join("verified/prod_display_v2.rs"), floor("prod_display_v2")?, &["nuc_policy_v2"]),
        ("boot_parse_v2", root.join("verified/boot_parse_v2.rs"), floor("boot_parse_v2")?, &[]),
        ("pci_seal_v2", root.join("verified/pci_seal_v2.rs"), floor("pci_seal_v2")?, &[]),
        ("hw_seal_v2", root.join("verified/hw_seal_v2.rs"), floor("hw_seal_v2")?, &[]),
        ("auth_fsm", root.join("verified/auth_fsm.rs"), floor("auth_fsm")?, &[]),
        ("sys_theorem_v2", root.join("verified/sys_theorem_v2.rs"), floor("sys_theorem_v2")?, SYS_THM_V2_DEPS),
        ("app_foundation_v1", root.join("verified/app_foundation_v1.rs"), floor("app_foundation_v1")?, &[]),
        ("session_v2", root.join("verified/session_v2.rs"), floor("session_v2")?, SESSION_V2_DEPS),
        ("term_fb", root.join("verified/term_fb.rs"), floor("term_fb")?, &["term_grid", "term_dirty"]),
        ("cfnt_cov", root.join("verified/cfnt_cov.rs"), floor("cfnt_cov")?, &[]),
        ("ui_view_proj", root.join("verified/ui_view_proj.rs"), floor("ui_view_proj")?, &[]),
        ("aux_ps2", root.join("verified/aux_ps2.rs"), floor("aux_ps2")?, &[]),
        ("membrane_cap", root.join("verified/membrane_cap.rs"), floor("membrane_cap")?, &[]),
        ("noninterference_lock", root.join("verified/noninterference_lock.rs"), floor("noninterference_lock")?, &[]),
        ("shadow_fb", root.join("verified/shadow_fb.rs"), floor("shadow_fb")?, &[]),
        ("app_edit_v1", root.join("verified/app_edit_v1.rs"), floor("app_edit_v1")?, &["app_foundation_v1"]),
    ];
    let kernel_src = root.join("kernel").join("src").join("main.rs");
    let prod_core_src_dir = root.join("kernel").join("prod_core").join("src");
    let prod_entry_src = root.join("kernel").join("prod").join("src").join("main.rs");

    // -----------------------------------------------------------------------
    // Construct & verify the real Flat ECS DAG via Verus-proved EcsGraph
    // -----------------------------------------------------------------------
    let hal_src_dir = root.join("kernel").join("hal").join("src");
    let core_src_dir = root.join("kernel").join("core").join("src");
    let mut hal_rs_files: Vec<PathBuf> = Vec::new();
    let mut core_rs_files: Vec<PathBuf> = Vec::new();
    let mut prod_core_rs_files: Vec<PathBuf> = Vec::new();
    collect_rs_recursive(&hal_src_dir, &mut hal_rs_files)?;
    collect_rs_recursive(&core_src_dir, &mut core_rs_files)?;
    collect_rs_recursive(&prod_core_src_dir, &mut prod_core_rs_files)?;
    if hal_rs_files.is_empty() || core_rs_files.is_empty() || prod_core_rs_files.is_empty() {
        return Err("FAIL: missing kernel/hal/src, kernel/core/src, or kernel/prod_core/src files".into());
    }

    let mut all_source_files: Vec<PathBuf> = Vec::new();
    collect_rs_recursive(&root.join("build").join("verified"), &mut all_source_files)?;
    collect_rs_recursive(&root.join("verified"), &mut all_source_files)?;
    collect_rs_recursive(&root.join("blockc/src"), &mut all_source_files)?;
    for name in ["sourcebeat_canonical.block", "blackhole_q16_count.block", "hello_v3.block", "create_engine_v3.block", "fastcut_play_v3.block", "fastcut_edit_v3.block", "fast_search_v3.block", "sort4096_v3.block", "soldiers_10k_v3.block", "lock_art_v3.block"] {
        all_source_files.push(root.join("blockc/examples").join(name));
    }
    all_source_files.extend(hal_rs_files.iter().cloned());
    all_source_files.extend(core_rs_files.iter().cloned());
    all_source_files.extend(prod_core_rs_files.iter().cloned());
    all_source_files.push(kernel_src.clone());
    all_source_files.push(prod_entry_src.clone());
    all_source_files.push(root.join("tools").join("tools.lock.json"));

    let mut graph = EcsGraph::new(0);
    let mut fid_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut intern_file = |g: &mut EcsGraph, label: &str| -> Result<usize, String> {
        if let Some(&id) = fid_map.get(label) {
            return Ok(id);
        }
        let id = g.add_file().ok_or("EcsGraph file capacity exceeded")?;
        fid_map.insert(label.to_string(), id);
        Ok(id)
    };

    // Register build/verified + os verified + kernel link jobs into EcsGraph (proves DAG + single-producer!)
    let mut os_job_ids: Vec<usize> = Vec::new();
    let mut os_rlib_fids: Vec<usize> = Vec::new();
    for (name, _, _) in &build_verified_crates {
        let src_fid = intern_file(&mut graph, &format!("build/verified/{name}.rs"))?;
        let out_fid = intern_file(&mut graph, &format!("out/build-verified/lib{name}.rlib"))?;
        graph
            .register_job(vec![src_fid], out_fid, vec![])
            .map_err(|e| format!("ECS register build/{name} failed: {e:?}"))?;
    }
    let mut os_job_by_name: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for (name, _, _, deps) in &os_verified_crates {
        let src_fid = intern_file(&mut graph, &format!("verified/{name}.rs"))?;
        let out_fid = intern_file(&mut graph, &format!("out/verified/lib{name}.rlib"))?;
        let mut job_inputs = vec![src_fid];
        let mut job_deps = Vec::new();
        for dep in *deps {
            let &(dep_jid, dep_fid) = os_job_by_name
                .get(*dep)
                .ok_or_else(|| format!("unknown verified dep `{dep}` for `{name}`"))?;
            job_inputs.push(dep_fid);
            job_deps.push(dep_jid);
        }
        let jid = graph
            .register_job(job_inputs, out_fid, job_deps)
            .map_err(|e| format!("ECS register verified/{name} failed: {e:?}"))?;
        os_job_by_name.insert((*name).to_string(), (jid, out_fid));
        // Keep proof-only crates out of both kernel manifests.
        if !matches!(*name, "system_isolation_v1" | "block_ir_v2" | "block_emit_v2_isa" | "block_emit_v2_ops" | "block_q16_v2" | "block_rewrite_v2") {
            os_job_ids.push(jid);
            os_rlib_fids.push(out_fid);
        }
    }
    // Layer 1: kernel_hal (depends ONLY on Layer 0 verified rlibs)
    let mut hal_fids = Vec::new();
    for p in &hal_rs_files {
        let rel = p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/");
        hal_fids.push(intern_file(&mut graph, &rel)?);
    }
    let hal_out_fid = intern_file(&mut graph, "out/kernel-libs/esp/libkernel_hal.rlib")?;
    let mut hal_inputs = hal_fids;
    hal_inputs.extend_from_slice(&os_rlib_fids);
    let hal_jid = graph
        .register_job(hal_inputs, hal_out_fid, os_job_ids.clone())
        .map_err(|e| format!("ECS register kernel_hal failed: {e:?}"))?;

    // Layer 2: kernel_core (-F unsafe-code; depends on verified + kernel_hal)
    let mut core_fids = Vec::new();
    for p in &core_rs_files {
        let rel = p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/");
        core_fids.push(intern_file(&mut graph, &rel)?);
    }
    for file in BLANG_TEMPLATES {
        core_fids.push(intern_file(&mut graph, &format!("blockc/examples/{file}"))?);
    }
    let core_out_fid = intern_file(&mut graph, "out/kernel-libs/esp/libkernel_core.rlib")?;
    let mut core_inputs = core_fids;
    core_inputs.extend_from_slice(&os_rlib_fids);
    core_inputs.push(hal_out_fid);
    let mut core_deps = os_job_ids.clone();
    core_deps.push(hal_jid);
    let core_jid = graph
        .register_job(core_inputs, core_out_fid, core_deps)
        .map_err(|e| format!("ECS register kernel_core failed: {e:?}"))?;

    // Layer 3: kernel UEFI binary (depends on kernel_hal + kernel_core)
    let k_src_fid = intern_file(&mut graph, "kernel/src/main.rs")?;
    let k_out_fid = intern_file(&mut graph, "out/esp/EFI/BOOT/BOOTX64.EFI")?;
    let k_inputs = vec![k_src_fid, hal_out_fid, core_out_fid];
    graph
        .register_job(k_inputs, k_out_fid, vec![hal_jid, core_jid])
        .map_err(|e| format!("ECS register kernel failed: {e:?}"))?;

    // Phase 0 Microkernel v2: Production Core + Production UEFI binary (shares the EXACT same `hal_jid`!)
    let mut prod_core_fids = Vec::new();
    for p in &prod_core_rs_files {
        let rel = p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/");
        prod_core_fids.push(intern_file(&mut graph, &rel)?);
    }
    let prod_core_out_fid = intern_file(&mut graph, "out/kernel-libs/esp-prod/libkernel_prod_core.rlib")?;
    let mut prod_core_inputs = prod_core_fids;
    prod_core_inputs.extend_from_slice(&os_rlib_fids);
    prod_core_inputs.push(hal_out_fid);
    let mut prod_core_deps = os_job_ids.clone();
    prod_core_deps.push(hal_jid);
    let prod_core_jid = graph
        .register_job(prod_core_inputs, prod_core_out_fid, prod_core_deps)
        .map_err(|e| format!("ECS register kernel_prod_core failed: {e:?}"))?;

    let prod_entry_fid = intern_file(&mut graph, "kernel/prod/src/main.rs")?;
    let prod_out_fid = intern_file(&mut graph, "out/esp-prod/EFI/BOOT/BOOTX64.EFI")?;
    graph
        .register_job(
            vec![prod_entry_fid, hal_out_fid, prod_core_out_fid],
            prod_out_fid,
            vec![hal_jid, prod_core_jid],
        )
        .map_err(|e| format!("ECS register kernel_prod failed: {e:?}"))?;

    let source_key = compute_source_key(root, &all_source_files)?;
    let mut source_gate = Gate::new(source_key, 1);
    let mut metrics = BuildMetrics {
        verus_executed: 0,
        verus_cached: 0,
        rustc_executed: 0,
        rustc_cached: 0,
        qemu_runs: 0,
        total_verified_items: 0,
        build_verified_items: 0,
    };

    // Helper to register, dispatch, and report a check on a Verus-proved Gate
    let run_gated = |gate: &mut Gate, passed: bool| -> Result<(), String> {
        let idx = gate.slot_count();
        if !gate.add_required() {
            return Err("Gate capacity exceeded".into());
        }
        let ticket = gate.dispatch(idx).ok_or("Gate dispatch failed")?;
        if !gate.report(ticket, passed) {
            return Err("Gate report rejected fresh ticket".into());
        }
        Ok(())
    };

    // -----------------------------------------------------------------------
    // [1/6] Gate 1 (Tool Lock) + Gate 2 (Trust/Float) + Gate 8 (Totality)
    // -----------------------------------------------------------------------
    println!(
        "=== [1/6] Gate 1 Tool Lock, Gate 2 Trust & Gate 8 Totality (ECS: {} files, {} jobs) ===",
        graph.file_count(),
        graph.job_count()
    );
    // Act on Gate 1 tool-lock errors BEFORE executing `z3 --version`!
    if run_gate1 {
        let lock_errs = lock.check_all();
        if !lock_errs.is_empty() {
            run_gated(&mut source_gate, false)?;
            return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
        }
    }
    let z3_ver_out = run_command_with_timeout(
        &lock.z3_exe()?.path,
        &["--version".to_string()],
        None,
        &[],
        Duration::from_secs(10),
    )?;
    let z3_ver = z3_ver_out.stdout.trim().to_string();
    let z3_ok = z3_ver_out.exit_code == Some(0)
        && z3_ver.contains("Z3 version 4.16.0");
    run_gated(&mut source_gate, z3_ok)?;
    if !z3_ok {
        return Err(format!("FAIL Gate 1 Z3 solver version audit: `{z3_ver}`"));
    }
    println!(
        "OK: all locked tool + sysroot closure ({} files, closure={}...) + qemu DLL closure ({} files, closure={}...) SHA-256 hashes verified (lock={}, sha256={}..., solver=`{z3_ver}`).",
        lock.sysroot_files.len(),
        &lock.sysroot_closure_sha256[..16.min(lock.sysroot_closure_sha256.len())],
        lock.qemu_dll_files.len(),
        &lock.qemu_closure_sha256[..16.min(lock.qemu_closure_sha256.len())],
        lock.lock_path.display(),
        &lock.lock_sha256[..16.min(lock.lock_sha256.len())]
    );

    // Scan exact proof roster for build/verified/ AND reject any unlisted `.rs` files in the tree!
    let mut bv_walk = Vec::new();
    collect_rs_recursive(&root.join("build").join("verified"), &mut bv_walk)?;
    let bv_expected: BTreeSet<PathBuf> = build_verified_crates
        .iter()
        .map(|(_, p, _)| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    for p in &bv_walk {
        let cp = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
        if !bv_expected.contains(&cp) {
            return Err(format!("FAIL Gate 2/8: unlisted source file in build/verified/: {}", p.display()));
        }
    }
    for (cname, src, _) in &build_verified_crates {
        let (v, asm_n) = scan_verified_crate_trust(cname, src, false)?;
        let g8 = scan_gate8_totality_file(src)?;
        let ok = v.is_empty() && asm_n == 0 && g8.is_empty();
        run_gated(&mut source_gate, ok)?;
        if !ok {
            return Err(format!(
                "FAIL Gate 2/8 on {}: trust={:?} asm={} g8={:?}",
                src.display(),
                v,
                asm_n,
                g8
            ));
        }
        let rel = src.strip_prefix(root).unwrap_or(src);
        println!(
            "OK: {} clean (0 escapes, 0 rlimit, 0 floats, 0 asm, Gate 8 total pub API).",
            rel.display()
        );
    }

    // Scan exact proof roster for verified/ AND reject any unlisted `.rs` files in the tree!
    let mut ov_walk = Vec::new();
    collect_rs_recursive(&root.join("verified"), &mut ov_walk)?;
    let ov_expected: BTreeSet<PathBuf> = os_verified_crates
        .iter()
        .map(|(_, p, _, _)| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    for p in &ov_walk {
        let cp = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
        if !ov_expected.contains(&cp) {
            return Err(format!("FAIL Gate 2/8: unlisted source file in verified/: {}", p.display()));
        }
    }
    for (cname, src, _, _) in &os_verified_crates {
        let (v, asm_n) = scan_verified_crate_trust(cname, src, true)?;
        let g8 = scan_gate8_totality_file(src)?;
        let ok = v.is_empty() && asm_n == 0 && g8.is_empty();
        run_gated(&mut source_gate, ok)?;
        if !ok {
            return Err(format!(
                "FAIL Gate 2/8 on {}: trust={:?} asm={} g8={:?}",
                src.display(),
                v,
                asm_n,
                g8
            ));
        }
        let rel = src.strip_prefix(root).unwrap_or(src);
        println!(
            "OK: {} clean (0 escapes, 0 floats, 0 std, 0 asm, Gate 8 total pub API).",
            rel.display()
        );
    }

    // -----------------------------------------------------------------------
    // [2/6] Verus-Host (Build Engine Core) + Verus-Core (OS Crates) Proofs
    // -----------------------------------------------------------------------
    // Fork zero-dep `core/block_ir_v1` immediately alongside the 3 build + 12 base OS crates
    // so Base12 can be handed off to Lane 4 (`self-test`) in ~0.3s while v1 proves in parallel!
    println!("=== [2/6] Verus Proofs + Atomic SHA-256 .vir/.rlib Cache ===");
    let v1_entry = &os_verified_crates[12];
    debug_assert_eq!(v1_entry.0, "block_ir_v1");
    let base12_entries = &os_verified_crates[..12];

    let mut rlibs: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut verified_counts = Vec::with_capacity(os_verified_crates.len());
    let v1_res: Result<(crate::runner::VerusRunResult, u128), String> = std::thread::scope(|s| {
        let v1_src = v1_entry.1.clone();
        let v1_min = v1_entry.2;
        let os_ver_out_v1 = os_ver_out.clone();
        let cache_dir_v1 = cache_dir.clone();
        let h_v1 = s.spawn(move || {
            let r = prove_verus_crate_ex(
                lock,
                "core",
                "block_ir_v1",
                &v1_src,
                &os_ver_out_v1,
                &cache_dir_v1,
                &[],
                true,
                true,
                v1_min,
                Duration::from_secs(120),
                allow_cache,
                true,
                v1_threads,
            )?;
            let end_ms = session_start.map(|st| st.elapsed().as_millis()).unwrap_or(0);
            Ok((r, end_ms))
        });

        let mut base_err: Option<String> = None;
        for (cname, src, min_v) in &build_verified_crates {
            match prove_verus_crate_ex(
                lock,
                "host",
                cname,
                src,
                &build_ver_out,
                &cache_dir,
                &[],
                true,
                true,
                *min_v,
                Duration::from_secs(120),
                allow_cache,
                true,
                None,
            ) {
                Ok(r) => {
                    if let Err(e) = run_gated(&mut source_gate, r.ok) {
                        base_err = Some(e);
                        break;
                    }
                    if r.cache_hit {
                        metrics.verus_cached += 1;
                    } else {
                        metrics.verus_executed += 1;
                    }
                    metrics.build_verified_items += r.verified_count;
                    println!(
                        "  [build/{cname}] [{}] {} verified, {} errors ({}ms)",
                        if r.cache_hit { "CACHE HIT"
                    } else { "VERIFIED" },
                        r.verified_count,
                        r.error_count,
                        r.elapsed_ms
                    );
                    if !r.ok {
                        base_err = Some(format!("FAIL Verus build/{cname}:\n{}", r.log));
                        break;
                    }
                }
                Err(e) => {
                    base_err = Some(e);
                    break;
                }
            }
        }

        if base_err.is_none() {
            for (cname, src, min_v, deps) in base12_entries {
                let imp_list: Vec<(String, PathBuf, Option<PathBuf>)> = deps
                    .iter()
                    .map(|dep| {
                        (
                            (*dep).to_string(),
                            os_ver_out.join(format!("{dep}.vir")),
                            Some(os_ver_out.join(format!("lib{dep}.rlib"))),
                        )
                    })
                    .collect();
                match prove_verus_crate_ex(
                    lock,
                    "core",
                    cname,
                    src,
                    &os_ver_out,
                    &cache_dir,
                    &imp_list,
                    true,
                    true,
                    *min_v,
                    Duration::from_secs(120),
                    allow_cache,
                    true,
                    None,
                ) {
                    Ok(r) => {
                        if let Err(e) = run_gated(&mut source_gate, r.ok) {
                            base_err = Some(e);
                            break;
                        }
                        if r.cache_hit {
                            metrics.verus_cached += 1;
                        } else {
                            metrics.verus_executed += 1;
                        }
                        metrics.total_verified_items += r.verified_count;
                        println!(
                            "  [verified/{cname}] [{}] {} verified, {} errors ({}ms)",
                            if r.cache_hit { "CACHE HIT"
                        } else { "VERIFIED" },
                            r.verified_count,
                            r.error_count,
                            r.elapsed_ms
                        );
                        if !r.ok {
                            base_err = Some(format!("FAIL Verus verified/{cname}:\n{}", r.log));
                            break;
                        }
                        rlibs.insert((*cname).to_string(), os_ver_out.join(format!("lib{cname}.rlib")));
                        verified_counts.push(((*cname).to_string(), r.verified_count));
                    }
                    Err(e) => {
                        base_err = Some(e);
                        break;
                    }
                }
            }
        }

        let joined_v1 = h_v1
            .join()
            .unwrap_or_else(|_| Err("core/block_ir_v1 worker panicked".into()));
        if let Some(e) = base_err { return Err(e); }
        if matches!(&joined_v1, Ok((r, _)) if r.ok) {
            if let Some(tx) = &snapshots {
                publish_snapshot("Base12", &os_ver_out, verified_counts.clone(), &["block_ir_v1"],
                    &tx.base12, session_start)?;
            }
        }
        joined_v1
    });

    let (r_v1, core_v1_end_ms) = v1_res?;
    run_gated(&mut source_gate, r_v1.ok)?;
    if r_v1.cache_hit {
        metrics.verus_cached += 1;
    } else {
        metrics.verus_executed += 1;
    }
    metrics.total_verified_items += r_v1.verified_count;
    println!(
        "  [verified/block_ir_v1] [{}] {} verified, {} errors ({}ms, core_v1_end={}ms)",
        if r_v1.cache_hit { "CACHE HIT"
    } else { "VERIFIED" },
        r_v1.verified_count,
        r_v1.error_count,
        r_v1.elapsed_ms,
        core_v1_end_ms
    );
    if !r_v1.ok {
        return Err(format!("FAIL Verus verified/block_ir_v1:\n{}", r_v1.log));
    }
    rlibs.insert("block_ir_v1".to_string(), os_ver_out.join("libblock_ir_v1.rlib"));

    verified_counts.push(("block_ir_v1".into(), r_v1.verified_count));

    // Join and gate every producer in a wave before exposing its imports.
    let mut prove_wave = |entries: &[OsCrate]| -> Result<Vec<(String, usize)>, String> {
        let wave_names: std::collections::BTreeSet<&str> = entries.iter().map(|(c, _, _, _)| *c).collect();
        for (cname, _, _, deps) in entries {
            for dep in *deps {
                if wave_names.contains(*dep) {
                    return Err(format!("prove_wave ordering bug: `{cname}` depends on same-wave crate `{dep}`"));
                }
            }
        }
        let mut counts = Vec::with_capacity(entries.len());
        let results: Vec<(&str, Result<crate::runner::VerusRunResult, String>)> = std::thread::scope(|s| {
            let mut hs = Vec::with_capacity(entries.len());
            for (cname, src, min_v, deps) in entries {
                let cname = *cname;
                let src = src.clone();
                let min_v = *min_v;
                let imp_list: Vec<(String, PathBuf, Option<PathBuf>)> = deps
                    .iter()
                    .map(|dep| {
                        (
                            (*dep).to_string(),
                            os_ver_out.join(format!("{dep}.vir")),
                            Some(os_ver_out.join(format!("lib{dep}.rlib"))),
                        )
                    })
                    .collect();
                let os_ver_out_c = os_ver_out.clone();
                let cache_dir_c = cache_dir.clone();
                let threads_c = if matches!(cname, "cfnt_cov" | "block_emit_v1" | "system_isolation_v1" | "block_ir_v2" | "block_emit_v2_isa" | "block_emit_v2_ops" | "block_ir_v3" | "block_emit_v3_isa" | "block_emit_v3_ops" | "block_emit_v3_ctrl" | "block_emit_v3_sem" | "block_q16_v2" | "block_rewrite_v2" | "beat_pub_v2_geom" | "beat_pub_v2" | "validator_v2" | "v1l_cache_audit_v2" | "system_isolation_v2") { v1_threads
            } else { None };
                hs.push((
                    cname,
                    s.spawn(move || {
                        prove_verus_crate_ex(
                            lock,
                            "core",
                            cname,
                            &src,
                            &os_ver_out_c,
                            &cache_dir_c,
                            &imp_list,
                            true,
                            true,
                            min_v,
                            Duration::from_secs(120),
                            allow_cache,
                            true,
                            threads_c,
                        )
                    }),
                ));
            }
            hs.into_iter()
                .map(|(cname, h)| {
                    (
                        cname,
                        h.join().unwrap_or_else(|_| Err(format!("core/{cname} worker panicked"))),
                    )
                })
                .collect()
        });
        for (cname, res) in results {
            let r = res?;
            run_gated(&mut source_gate, r.ok)?;
            if r.cache_hit {
                metrics.verus_cached += 1;
            } else {
                metrics.verus_executed += 1;
            }
            metrics.total_verified_items += r.verified_count;
            println!(
                "  [verified/{cname}] [{}] {} verified, {} errors ({}ms)",
                if r.cache_hit { "CACHE HIT"
            } else { "VERIFIED" },
                r.verified_count,
                r.error_count,
                r.elapsed_ms
            );
            if !r.ok {
                return Err(format!("FAIL Verus verified/{cname}:\n{}", r.log));
            }
            counts.push((cname.to_string(), r.verified_count));
            // Only this map flows to build_kernel_variant, including the final
            // EFI depfile inputs. Proof snapshots use counts and os_ver_out.
            if !matches!(cname, "block_ir_v2" | "block_emit_v2_isa" | "block_emit_v2_ops" | "block_q16_v2" | "block_rewrite_v2") {
                rlibs.insert(cname.to_string(), os_ver_out.join(format!("lib{cname}.rlib")));
            }
        }
        Ok(counts)
    };

    verified_counts.extend(prove_wave(&os_verified_crates[13..18])?);
    // Grant geometry + nuc_policy_v2 + 5 Phase-2 0-dep roots (aead, argon2id, tpm2, lba_wall, vault_fs_v5).
    verified_counts.extend(prove_wave(&os_verified_crates[18..25])?);
    if let Some(tx) = snapshots.as_ref().and_then(|s| s.wave2.as_ref()) {
        publish_snapshot("Wave2", &os_ver_out, verified_counts.clone(), &[], std::slice::from_ref(tx), session_start)?;
    }
    verified_counts.extend(prove_wave(&os_verified_crates[25..31])?);
    // Cache, audit, v3_isa, and nuc_cspace_v2 run in parallel.
    verified_counts.extend(prove_wave(&os_verified_crates[31..35])?);
    verified_counts.extend(prove_wave(&os_verified_crates[35..38])?);
    verified_counts.extend(prove_wave(&os_verified_crates[38..41])?);
    verified_counts.extend(prove_wave(&os_verified_crates[41..44])?);
    verified_counts.extend(prove_wave(&os_verified_crates[44..47])?);
    verified_counts.extend(prove_wave(&os_verified_crates[47..51])?);
    // Publish grid, tracker, all 7 Phase-1 nuc_*_v2 + 6 Phase-2 + Phase-3 prod_display_v2 + Phase-4 boot_parse_v2 + Phase-5 pci_seal_v2 + sys_theorem_v2 + Phase-6 hw_seal_v2 + auth_fsm in Wave3 before Suite 9c & seed-check!
    verified_counts.extend(prove_wave(&os_verified_crates[51..53])?);
    verified_counts.extend(prove_wave(&os_verified_crates[53..60])?);
    verified_counts.extend(prove_wave(&os_verified_crates[60..62])?);
    if let Some(tx) = &snapshots {
        publish_snapshot("Wave3", &os_ver_out, verified_counts.clone(), &[], &tx.wave3, session_start)?;
    }
    verified_counts.extend(prove_wave(&os_verified_crates[62..])?);
    if let Some(tx) = snapshots {
        publish_snapshot("Base14", &os_ver_out, verified_counts, &[], &[tx.witness], session_start)?;
    }

    // Gate 2b (Main Pipeline): Clean positive twin + real Cross-Crate Anti-Vacuity Canary importing
    // ALL compiled OS `.vir` files. Twin proves imports compile & verify cleanly; canary proves
    // `assert(false)` is genuinely rejected by Z3 (not a timeout, syntax error, or 0-verified exit).
    {
        let canary_dir = out_dir.join("gate2b-canary");
        fs::create_dir_all(&canary_dir).map_err(|e| e.to_string())?;
        let all_os_imports: Vec<(String, PathBuf, Option<PathBuf>)> = os_verified_crates
            .iter()
            .map(|(cname, _, _, _)| {
                (
                    (*cname).to_string(),
                    os_ver_out.join(format!("{cname}.vir")),
                    Some(os_ver_out.join(format!("lib{cname}.rlib"))),
                )
            })
            .collect();
        let twin_rs = canary_dir.join("os_cross_crate_twin.rs");
        fs::write(
            &twin_rs,
            concat!(
                "#![no_std]\n",
                "extern crate boot_guards;\n",
                "extern crate cap_pt;\n",
                "extern crate sha256;\n",
                "extern crate sched;\n",
                "extern crate sys_gov;\n",
                "extern crate block_ir_v1;\n",
                "extern crate block_ir_v2;\n",
                "extern crate block_emit_v2_isa;\n",
                "extern crate block_emit_v2_ops;\n",
                "extern crate block_ir_v3;\nextern crate block_emit_v3_isa;\nextern crate block_emit_v3_ops;\nextern crate block_emit_v3_ctrl;\nextern crate block_emit_v3_sem;\n",
                "extern crate beat_pub;\n",
                "extern crate block_rewrite_v1;\n",
                "extern crate block_algebra_v1;\n",
                "extern crate block_emit_v1;\n",
                "extern crate system_isolation;\n",
                "extern crate block_q16_v2;\n",
                "extern crate block_rewrite_v2;\n",
                "extern crate system_isolation_v1;\n",
                "extern crate beat_pub_v2_geom;\n",
                "extern crate huge_pool;\n",
                "extern crate sha256_stream;\n",
                "extern crate airlock_pack;\n",
                "extern crate nvme_ro;\n",
                "extern crate vtd_nvme;\n",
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
                "extern crate nuc_policy_v2;\n",
                "extern crate nuc_cspace_v2;\n",
                "extern crate nuc_vspace_v2;\n",
                "extern crate nuc_ipc_sched_v2;\n",
                "extern crate nuc_init_v2;\n",
                "extern crate nuc_syscall_v2;\n",
                "extern crate nuc_if_v2;\n",
                "extern crate aead_chacha20;\n",
                "extern crate argon2id_mem;\n",
                "extern crate tpm2_aem;\n",
                "extern crate lba_wall;\n",
                "extern crate vtd_nvme_rw;\n",
                "extern crate nvme_rw_walled;\n",
                "extern crate prod_display_v2;\n",
                "extern crate boot_parse_v2;\n",
                "extern crate pci_seal_v2;\n",
                "extern crate hw_seal_v2;\n",
                "extern crate sys_theorem_v2;\n",
                "extern crate session_v2;\n",
                "extern crate app_foundation_v1;\n",
                "extern crate app_edit_v1;\n",
                "extern crate beat_pub_v2;\n",
                "extern crate validator_v2;\n",
                "extern crate v1l_cache_audit_v2;\n",
                "extern crate system_isolation_v2;\n",
                "use vstd::prelude::*;\n",
                "verus! {\n",
                "pub proof fn gate2b_real_os_cross_crate_twin() {\n",
                "    let _ = boot_guards::SPEC_CTRL_RRSBA_DIS_S;\n",
                "    let _ = cap_pt::PTE_XD;\n",
                "    let _ = sha256::MAX_SHA256_MSG_LEN;\n",
                "    let _ = sched::MAX_SCHED_DOMAINS;\n",
                "    let _ = sys_gov::MAX_GOV_DOMAINS;\n",
                "    let _ = block_ir_v1::MAX_REGIONS;\n",
                "    let _ = beat_pub::MAX_SNAPSHOT_SLOTS;\n",
                "    let _ = block_rewrite_v1::MAX_RW_OPS;\n",
                "    let _ = block_algebra_v1::ident(10);\n",
                "    let _ = block_emit_v1::MAX_V1_EMIT_OPS;\n",
                "    let _ = system_isolation::MAX_SYS_DOMAINS;\n",
                "    let _ = block_ir_v2::MAX_V1L_ROWS;\n",
                "    let _ = block_emit_v2_isa::BUDGET;\n",
                "    let _ = block_emit_v2_ops::ACTIVE_OFFSET;\n",
                "    let _ = block_ir_v3::WORDS; let _ = block_emit_v3_isa::BUDGET; let _ = block_emit_v3_ops::ACTIVE_OFFSET; let _ = block_emit_v3_ctrl::append; let _ = block_emit_v3_sem::SLOTS;\n",
                "    let _ = block_q16_v2::Q16V2_MAX_SHIFT;\n",
                "    let _ = block_rewrite_v2::MAX_RW2_OPS;\n",
                "    let _ = system_isolation_v1::MAX_SYS_V1_ATTEMPTS;\n",
                "    let _ = beat_pub_v2_geom::V1L_BLOCKS;\n",
                "    huge_pool::lemma_huge_pool_non_vacuous();\n",
                "    sha256_stream::lemma_stream_canary();\n",
                "    airlock_pack::lemma_pack_canary();\n",
                "    nvme_ro::lemma_nvme_ro_canary();\n",
                "    vtd_nvme::lemma_nvme_canary();\n",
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
                "    let _ = nuc_policy_v2::MAX_DOMAINS;\n",
                "    let _ = nuc_cspace_v2::MAX_CAPS_PER_DOM;\n",
                "    let _ = nuc_vspace_v2::MAX_MAPPINGS_PER_DOM;\n",
                "    let _ = nuc_ipc_sched_v2::empty_ipc_spec();\n",
                "    let _ = nuc_init_v2::MAX_INIT_SEGS;\n",
                "    let _ = nuc_syscall_v2::SYS_MEMBRANE_OP;\n",
                "    let _ = nuc_if_v2::verify_factotum_nonleakage_step;\n",
                "    aead_chacha20::lemma_aead_chacha20_non_vacuous();\n",
                "    argon2id_mem::lemma_argon2id_mem_non_vacuous();\n",
                "    tpm2_aem::lemma_tpm2_aem_non_vacuous();\n",
                "    lba_wall::lemma_lba_wall_non_vacuous();\n",
                "    vtd_nvme_rw::lemma_vtd_nvme_rw_non_vacuous();\n",
                "    nvme_rw_walled::lemma_nvme_rw_walled_non_vacuous();\n",
                "    prod_display_v2::theorem_display_gate_non_vacuous();\n",
                "    boot_parse_v2::theorem_boot_parse_non_vacuous();\n",
                "    pci_seal_v2::theorem_pci_seal_non_vacuous();\n",
                "    hw_seal_v2::theorem_hw_seal_non_vacuous();\n",
                "    sys_theorem_v2::theorem_sys_theorem_non_vacuous();\n",
                "    session_v2::theorem_session_v2_non_vacuous();\n",
                "    app_foundation_v1::lemma_app_foundation_v1_non_vacuous();\n",
                "    app_edit_v1::lemma_app_edit_v1_non_vacuous();\n",
                "    let _ = beat_pub_v2::V1L_BLOCKS;\n",
                "    let _ = validator_v2::spec_decode_one_insn_v2(Seq::empty(), 0);\n",
                "    let _ = v1l_cache_audit_v2::DOM_V1_RO_OWNER;\n",
                "    let _ = system_isolation_v2::MAX_V1L_USER_REGIONS;\n",
                "    assert(true);\n",
                "}\n",
                "}\n"
            ),
        )
        .map_err(|e| format!("failed writing Gate 2b twin: {e}"))?;
        let rt = prove_verus_crate(
            lock,
            "core",
            "os_cross_crate_twin",
            &twin_rs,
            &canary_dir,
            &cache_dir,
            &all_os_imports,
            false,
            false,
            1,
            Duration::from_secs(90),
        )?;
        let twin_ok = rt.ok && rt.verified_count >= 1 && rt.error_count == 0;
        run_gated(&mut source_gate, twin_ok)?;
        if !twin_ok {
            return Err(format!(
                "FAIL Gate 2b real cross-crate positive twin (ok={}, verified={}, errors={}):\n{}",
                rt.ok, rt.verified_count, rt.error_count, rt.log
            ));
        }

        let canary_rs = canary_dir.join("os_cross_crate_canary.rs");
        fs::write(
            &canary_rs,
            concat!(
                "#![no_std]\n",
                "extern crate boot_guards;\n",
                "extern crate cap_pt;\n",
                "extern crate sha256;\n",
                "extern crate sched;\n",
                "extern crate sys_gov;\n",
                "extern crate block_ir_v1;\n",
                "extern crate block_ir_v2;\n",
                "extern crate block_emit_v2_isa;\n",
                "extern crate block_emit_v2_ops;\n",
                "extern crate block_ir_v3;\nextern crate block_emit_v3_isa;\nextern crate block_emit_v3_ops;\nextern crate block_emit_v3_ctrl;\nextern crate block_emit_v3_sem;\n",
                "extern crate beat_pub;\n",
                "extern crate block_rewrite_v1;\n",
                "extern crate block_algebra_v1;\n",
                "extern crate block_emit_v1;\n",
                "extern crate system_isolation;\n",
                "extern crate block_q16_v2;\n",
                "extern crate block_rewrite_v2;\n",
                "extern crate system_isolation_v1;\n",
                "extern crate beat_pub_v2_geom;\n",
                "extern crate huge_pool;\n",
                "extern crate sha256_stream;\n",
                "extern crate airlock_pack;\n",
                "extern crate nvme_ro;\n",
                "extern crate vtd_nvme;\n",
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
                "extern crate nuc_policy_v2;\n",
                "extern crate nuc_cspace_v2;\n",
                "extern crate nuc_vspace_v2;\n",
                "extern crate nuc_ipc_sched_v2;\n",
                "extern crate nuc_init_v2;\n",
                "extern crate nuc_syscall_v2;\n",
                "extern crate nuc_if_v2;\n",
                "extern crate aead_chacha20;\n",
                "extern crate argon2id_mem;\n",
                "extern crate tpm2_aem;\n",
                "extern crate lba_wall;\n",
                "extern crate vtd_nvme_rw;\n",
                "extern crate nvme_rw_walled;\n",
                "extern crate prod_display_v2;\n",
                "extern crate boot_parse_v2;\n",
                "extern crate pci_seal_v2;\n",
                "extern crate hw_seal_v2;\n",
                "extern crate sys_theorem_v2;\n",
                "extern crate session_v2;\n",
                "extern crate app_foundation_v1;\n",
                "extern crate app_edit_v1;\n",
                "extern crate beat_pub_v2;\n",
                "extern crate validator_v2;\n",
                "extern crate v1l_cache_audit_v2;\n",
                "extern crate system_isolation_v2;\n",
                "use vstd::prelude::*;\n",
                "verus! {\n",
                "pub proof fn gate2b_real_os_cross_crate_canary() {\n",
                "    let _ = boot_guards::SPEC_CTRL_RRSBA_DIS_S;\n",
                "    let _ = cap_pt::PTE_XD;\n",
                "    let _ = sha256::MAX_SHA256_MSG_LEN;\n",
                "    let _ = sched::MAX_SCHED_DOMAINS;\n",
                "    let _ = sys_gov::MAX_GOV_DOMAINS;\n",
                "    let _ = block_ir_v1::MAX_REGIONS;\n",
                "    let _ = beat_pub::MAX_SNAPSHOT_SLOTS;\n",
                "    let _ = block_rewrite_v1::MAX_RW_OPS;\n",
                "    let _ = block_algebra_v1::ident(10);\n",
                "    let _ = block_emit_v1::MAX_V1_EMIT_OPS;\n",
                "    let _ = system_isolation::MAX_SYS_DOMAINS;\n",
                "    let _ = block_ir_v2::MAX_V1L_ROWS;\n",
                "    let _ = block_emit_v2_isa::BUDGET;\n",
                "    let _ = block_emit_v2_ops::ACTIVE_OFFSET;\n",
                "    let _ = block_ir_v3::WORDS; let _ = block_emit_v3_isa::BUDGET; let _ = block_emit_v3_ops::ACTIVE_OFFSET; let _ = block_emit_v3_ctrl::append; let _ = block_emit_v3_sem::SLOTS;\n",
                "    let _ = block_q16_v2::Q16V2_MAX_SHIFT;\n",
                "    let _ = block_rewrite_v2::MAX_RW2_OPS;\n",
                "    let _ = system_isolation_v1::MAX_SYS_V1_ATTEMPTS;\n",
                "    let _ = beat_pub_v2_geom::V1L_BLOCKS;\n",
                "    huge_pool::lemma_huge_pool_non_vacuous();\n",
                "    sha256_stream::lemma_stream_canary();\n",
                "    airlock_pack::lemma_pack_canary();\n",
                "    nvme_ro::lemma_nvme_ro_canary();\n",
                "    vtd_nvme::lemma_nvme_canary();\n",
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
                "    let _ = nuc_policy_v2::MAX_DOMAINS;\n",
                "    let _ = nuc_cspace_v2::MAX_CAPS_PER_DOM;\n",
                "    let _ = nuc_vspace_v2::MAX_MAPPINGS_PER_DOM;\n",
                "    let _ = nuc_ipc_sched_v2::empty_ipc_spec();\n",
                "    let _ = nuc_init_v2::MAX_INIT_SEGS;\n",
                "    let _ = nuc_syscall_v2::SYS_MEMBRANE_OP;\n",
                "    let _ = nuc_if_v2::verify_factotum_nonleakage_step;\n",
                "    aead_chacha20::lemma_aead_chacha20_non_vacuous();\n",
                "    argon2id_mem::lemma_argon2id_mem_non_vacuous();\n",
                "    tpm2_aem::lemma_tpm2_aem_non_vacuous();\n",
                "    lba_wall::lemma_lba_wall_non_vacuous();\n",
                "    vtd_nvme_rw::lemma_vtd_nvme_rw_non_vacuous();\n",
                "    nvme_rw_walled::lemma_nvme_rw_walled_non_vacuous();\n",
                "    prod_display_v2::theorem_display_gate_non_vacuous();\n",
                "    boot_parse_v2::theorem_boot_parse_non_vacuous();\n",
                "    pci_seal_v2::theorem_pci_seal_non_vacuous();\n",
                "    hw_seal_v2::theorem_hw_seal_non_vacuous();\n",
                "    sys_theorem_v2::theorem_sys_theorem_non_vacuous();\n",
                "    session_v2::theorem_session_v2_non_vacuous();\n",
                "    app_foundation_v1::lemma_app_foundation_v1_non_vacuous();\n",
                "    app_edit_v1::lemma_app_edit_v1_non_vacuous();\n",
                "    let _ = beat_pub_v2::V1L_BLOCKS;\n",
                "    let _ = validator_v2::spec_decode_one_insn_v2(Seq::empty(), 0);\n",
                "    let _ = v1l_cache_audit_v2::DOM_V1_RO_OWNER;\n",
                "    let _ = system_isolation_v2::MAX_V1L_USER_REGIONS;\n",
                "    assert(false);\n",
                "}\n",
                "}\n"
            ),
        )
        .map_err(|e| format!("failed writing Gate 2b canary: {e}"))?;
        let rc = prove_verus_crate_ex(
            lock,
            "core",
            "os_cross_crate_canary",
            &canary_rs,
            &canary_dir,
            &cache_dir,
            &all_os_imports,
            false,
            false,
            1,
            Duration::from_secs(90),
            false,
            false,
            None,
        )?;
        let canary_rejected_by_smt =
            is_genuine_smt_rejection_for(&rc, Some("os_cross_crate_canary"), true);
        run_gated(&mut source_gate, canary_rejected_by_smt)?;
        if !canary_rejected_by_smt {
            return Err(format!(
                "FAIL Gate 2b real cross-crate assert(false) canary (ok={}, errors={}):\n{}",
                rc.ok, rc.error_count, rc.log
            ));
        }
        println!(
            "  [Gate 2b] Real cross-crate anti-vacuity twin passed ({}ms) & canary (all {} OS .vir crates imported) genuinely rejected by Z3 ({} errors, {}ms).",
            rt.elapsed_ms, all_os_imports.len(), rc.error_count, rc.elapsed_ms
        );
    }

    if goal == PipelineGoal::Proof {
        let permits = source_gate.permits(source_key, 1);
        println!(
            "PASS: Prove-only complete (build core: {} verified, OS core: {} verified, source_gate permits={}).",
            metrics.build_verified_items,
            metrics.total_verified_items,
            permits
        );
        if !permits {
            return Err("FAIL: prove-only source_gate does not permit!".into());
        }
        return Ok(());
    }

    // -----------------------------------------------------------------------
    // [3/6] Kernel Trust/Asm Ratchet + Compile with Mandatory `.d` Enforcement
    // -----------------------------------------------------------------------
    println!("=== [3/6] Rule E8 Wall (HAL vs Safe Core), Trust Ratchet & R3 Depfile Build ===");
    // 3a. Layer 2 (`kernel/core/src/**`): ZERO unsafe, ZERO asm, ZERO floats, ZERO std + mandatory `#![forbid(unsafe_code)]`
    // Kernel crates are multi-file and protected by rustc `.d` depfile enforcement (R3), so `mod_file` is allowed here ONLY.
    let mut core_allow: BTreeSet<&str> = BTreeSet::new();
    core_allow.insert("mod_file");
    let core_lib_raw = fs::read_to_string(core_src_dir.join("lib.rs"))
        .map_err(|e| format!("failed reading kernel/core/src/lib.rs: {e}"))?;
    let core_lib_clean = crate::gates::strip_rust_comments_and_strings(&core_lib_raw);
    let has_forbid_unsafe = core_lib_clean.contains("#![forbid(unsafe_code)]");
    let mut core_violations: Vec<String> = Vec::new();
    if !has_forbid_unsafe {
        core_violations.push("kernel/core/src/lib.rs missing #![forbid(unsafe_code)]".into());
    }
    for src_f in &core_rs_files {
        // E8 still rejects every other include, even in console.rs. Match only
        // the six literal text inputs also registered in both build manifests.
        let (v, asm_n) = if src_f == &core_src_dir.join("console.rs") {
            let mut raw = fs::read_to_string(src_f).map_err(|e| e.to_string())?;
            for file in BLANG_TEMPLATES {
                let needle = format!("include_str!(\"../../../blockc/examples/{file}\")");
                if raw.matches(&needle).count() != 1 { return Err(format!("template input {file}")); }
                raw = raw.replace(&needle, "\"\"");
            }
            gates::scan_trust_str(&src_f.display().to_string(), &raw, true, true, &core_allow)
        } else {
            scan_trust_file(src_f, true, true, &core_allow)?
        };
        if !v.is_empty() || asm_n > 0 {
            core_violations.push(format!("{}: trust={v:?} asm={asm_n}", src_f.display()));
        }
    }
    let prod_core_lib_raw = fs::read_to_string(prod_core_src_dir.join("lib.rs"))
        .map_err(|e| format!("failed reading kernel/prod_core/src/lib.rs: {e}"))?;
    let prod_core_lib_clean = crate::gates::strip_rust_comments_and_strings(&prod_core_lib_raw);
    if !prod_core_lib_clean.contains("#![forbid(unsafe_code)]") {
        core_violations.push("kernel/prod_core/src/lib.rs missing #![forbid(unsafe_code)]".into());
    }
    for src_f in &prod_core_rs_files {
        let (v, asm_n) = scan_trust_file(src_f, true, true, &core_allow)?;
        if !v.is_empty() || asm_n > 0 {
            core_violations.push(format!("{}: trust={v:?} asm={asm_n}", src_f.display()));
        }
    }
    if let Err(e) = check_no_verify_cfg_drift(&prod_core_rs_files) {
        core_violations.push(e);
    }
    let core_e8_ok = core_violations.is_empty();
    run_gated(&mut source_gate, core_e8_ok)?;
    if !core_e8_ok {
        return Err(format!("FAIL Rule E8 on kernel/core + kernel/prod_core: {core_violations:?}"));
    }

    // 3b. Layer 1 (`kernel/hal/src/**`): ONLY layer allowed unsafe + asm (total asm <= MAX_ASM_LINES) + `mod_file` (R3 `.d`)
    let mut hal_allow: BTreeSet<&str> = BTreeSet::new();
    hal_allow.insert("unsafe");
    hal_allow.insert("asm");
    hal_allow.insert("linker_attr");
    hal_allow.insert("mod_file");
    hal_allow.insert("maybe_uninit");
    hal_allow.insert("hal_sealed_token");
    let mut hal_violations: Vec<String> = Vec::new();
    let mut hal_asm_total: usize = 0;
    for src_f in &hal_rs_files {
        let (v, asm_n) = scan_trust_file(src_f, true, true, &hal_allow)?;
        hal_asm_total += asm_n;
        if !v.is_empty() {
            hal_violations.push(format!("{}: trust={v:?}", src_f.display()));
        }
    }
    if let Err(e) = check_no_verify_cfg_drift(&hal_rs_files) {
        hal_violations.push(e);
    }
    // 3c. Layer 3 (`kernel/src/main.rs` + `kernel/prod/src/main.rs`): thin UEFI entry (0 asm, <= 60 LOC, <= 2 `unsafe` hits)
    let mut entry_allow: BTreeSet<&str> = BTreeSet::new();
    entry_allow.insert("unsafe");
    entry_allow.insert("linker_attr");
    for (label, path) in [("kernel/src/main.rs", &kernel_src), ("kernel/prod/src/main.rs", &prod_entry_src)] {
        let (entry_v, entry_asm) = scan_trust_file(path, true, true, &entry_allow)?;
        let entry_raw = fs::read_to_string(path).map_err(|e| e.to_string())?;
        let entry_loc = entry_raw.lines().count();
        let (entry_no_unsafe_v, _) = gates::scan_trust_str(label, &entry_raw, true, true, &{
            let mut s = BTreeSet::new();
            s.insert("linker_attr");
            s
        });
        if !entry_v.is_empty() || entry_asm > 0 || entry_loc > 60 || entry_no_unsafe_v.len() > 2 {
            hal_violations.push(format!(
                "{label}: trust={entry_v:?} asm={entry_asm} loc={entry_loc}/60 unsafe_hits={}/2",
                entry_no_unsafe_v.len()
            ));
        }
    }
    console_sources(
        core_rs_files
            .iter()
            .chain(&prod_core_rs_files)
            .chain(&hal_rs_files)
            .chain(std::iter::once(&kernel_src))
            .chain(std::iter::once(&prod_entry_src))
            .cloned(),
    )?;
    const MAX_ASM_LINES: usize = 425;
    let k_trust_ok = hal_violations.is_empty() && hal_asm_total <= MAX_ASM_LINES && hal_asm_total == 422;
    run_gated(&mut source_gate, k_trust_ok)?;
    if !k_trust_ok {
        return Err(format!(
            "FAIL kernel HAL/entry trust ratchet: violations={hal_violations:?} asm={hal_asm_total}/{MAX_ASM_LINES}"
        ));
    }
    println!(
        "OK: Rule E8 held — kernel_core ({} files: #![forbid(unsafe_code)], 0 unsafe, 0 asm, 0 std); kernel_hal ({} files: asm {hal_asm_total}/{MAX_ASM_LINES}, 0 floats, 0 std); kernel entry (0 asm).",
        core_rs_files.len(),
        hal_rs_files.len()
    );

    let live = out_dir.join("v1_chunks.rs");
    let live_v2 = out_dir.join("v2_chunks.rs");
    let live_v3=out_dir.join("v3_chunks.rs");
    let live_soldiers = out_dir.join("soldier_bytes.rs");
    // All four emissions share the same compiler and host proof set.
    run_blockc_inner(lock, root, &["emit-kernel-tables".into(),
        live.to_string_lossy().into_owned(), live_v2.to_string_lossy().into_owned(),live_v3.to_string_lossy().into_owned(),
        live_soldiers.to_string_lossy().into_owned()],
        false, allow_cache, v1_threads)?;
    let tiles = qmp_oracle::check_soldier_table(root, &live_soldiers);
    run_gated(&mut source_gate,tiles.is_ok())?;
    tiles?;
    let data=fs::read_to_string(&live_v3).map_err(|e|e.to_string())?;
    let file=root.join("kernel/core/src/beat_v1l/app_bytes.rs");
    let current=fs::read_to_string(file).map_err(|e|e.to_string())?;
    let ok=data==current.replace("\r\n","\n") && data==qmp_oracle::APP_TABLE.replace("\r\n","\n");
    run_gated(&mut source_gate,ok)?;
    if !ok{return Err("V3 data differs from live blockc emission".into());}
    qmp_oracle::load_apps(&live_v3.with_extension("ram"))?;
    let generated = fs::read_to_string(&live).map_err(|e| e.to_string())?;
    let committed = fs::read_to_string(root.join("kernel/core/src/beat_v1_blobs.rs")).map_err(|e| e.to_string())?;
    let blobs_ok = generated == committed.replace("\r\n", "\n")
        && generated == qmp_oracle::HOST_BLOBS.replace("\r\n", "\n");
    run_gated(&mut source_gate, blobs_ok)?;
    if !blobs_ok { return Err("V1 kernel data differs from live blockc emission".into()); }
    let generated_v2 = fs::read(&live_v2).map_err(|e| e.to_string())?;
    let v2_ok = generated_v2 == fs::read(root.join("kernel/core/src/beat_v1l_flagship_blobs.rs"))
        .map_err(|e| e.to_string())? && generated_v2 == qmp_oracle::HOST_FLAGSHIPS.as_bytes();
    run_gated(&mut source_gate, v2_ok)?;
    if !v2_ok { return Err("V2 host or kernel table differs from live blockc emission".into()); }
    println!("PASS V2 regenerated kernel and host tables identical ({} bytes)", generated_v2.len());
    // Count actual byte literals in each generated slice, independent of the
    // guest's reported RIP or any digest/length supplied in its diagnostics.
    let lens: [u64; 6] = generated.split("    &[\n").skip(1)
        .map(|s| s.split_once("    ],").map(|(bytes,_)| bytes.matches("0x").count() as u64)
            .ok_or("incomplete V1 byte slice")).collect::<Result<Vec<_>,_>>()?
        .try_into().map_err(|_| "expected six V1 byte slices")?;
    if lens.iter().any(|&n| !(2..=4096).contains(&n)) { return Err("bad V1 lengths".into()); }
    qmp_oracle::check_tcg_parser()?;
    println!("PASS V1 blob bytes, IR, SHA-256, lengths {lens:?} and TCG register fixture");
    let (efi_out, map_out) = build_kernel_variant(
        lock,
        root,
        &out_dir,
        &rlibs,
        "esp",
        &[],
        &cache_dir,
        &mut metrics,
    )?;
    let efi_bytes_sha = sha256_file_bytes(&efi_out)
        .map_err(|e| format!("failed hashing BOOTX64.EFI: {e}"))?;
    let efi_hex = to_hex(&efi_bytes_sha);
    let efi_size = fs::metadata(&efi_out).map_err(|e| e.to_string())?.len();
    println!(
        "Built: {} ({efi_size} bytes, sha256={}, R3 .d depfile verified)",
        efi_out.display(),
        efi_hex
    );

    // Bind image_gate to the EXACT BOOTX64.EFI SHA-256!
    let image_key = digest_to_key(&efi_bytes_sha);
    // One image ticket per named oracle. Keep structural checks and the
    // two supplementary Oracle 9 freezes keyed to the same EFI separately.
    let mut supplemental = Gate::new(image_key,1);
    let mut image_gate = Gate::new(image_key, 1);

    // -----------------------------------------------------------------------
    // [4/6] M0 Post-Link Binary Gates (Hardened Gate 5, Gate 5b, Gate 5c, Gate 6)
    // -----------------------------------------------------------------------
    println!("=== [4/6] M0 Post-Link .efi Binary Gates (Gates 5, 5b, 5c & 6) ===");
    let stack_rep = inspect_efi_stack(&efi_out, 4096)?;
    gates::print_largest_frames(&stack_rep, &map_out)?;
    let disasm_audit = audit_efi_disasm(lock, &efi_out, 0, true)?;
    let g5c_rep = audit_efi_secret_hygiene(lock, &efi_out, &map_out, &stack_rep)?;
    let kpti_sz = disasm_audit.kpti_vsize.unwrap_or(0);
    let g5_ok = disasm_audit.simd_hits.is_empty();
    let g5b_ok = disasm_audit.banned_priv_hits.is_empty()
        && kpti_sz > 0
        && kpti_sz <= 4096
        && disasm_audit.kpti_xrstor64_count == 1
        && disasm_audit.kpti_xsave64_count == 1
        && disasm_audit.text_xsetbv_count == 1;
    let g5c_ok = g5c_rep.violations.is_empty();
    run_gated(&mut supplemental, g5_ok)?;
    run_gated(&mut supplemental, g5b_ok)?;
    run_gated(&mut supplemental, g5c_ok)?;
    if !g5_ok {
        return Err(format!(
            "FAIL Gate 5 ({} disallowed SIMD/FP/x87 ops): {:?}",
            disasm_audit.simd_hits.len(),
            &disasm_audit.simd_hits[..disasm_audit.simd_hits.len().min(10)]
        ));
    }
    if !g5b_ok {
        return Err(format!(
            "FAIL Gate 5b (banned privileged ops / .kpti size): {:?}",
            disasm_audit.banned_priv_hits
        ));
    }
    if !g5c_ok {
        return Err(format!(
            "FAIL Gate 5c (secret-hygiene / CT / stack-scrub / W^X): {:?}",
            g5c_rep.violations
        ));
    }

    let cxx_ok = check_map_no_cxx_frame_handler(&map_out).is_ok();
    let g6_ok = stack_rep.violations.is_empty() && cxx_ok;
    run_gated(&mut supplemental, g6_ok)?;
    if !g6_ok {
        return Err(format!(
            "FAIL Gate 6: stack_violations={:?} cxx_stripped={cxx_ok}",
            stack_rep.violations
        ));
    }

    let verify_asmref = verify_micro_asmrefine(lock, &efi_out, &map_out, false)?;
    let verify_asmref_ok = verify_asmref.ct_eq_32_proved
        && verify_asmref.explicit_zero_proved
        && verify_asmref.scrub_stack_proved
        && verify_asmref.scrub_all_cells_proved
        && verify_asmref.scrub_now_proved
        && verify_asmref.verify_passphrase_proved
        && verify_asmref.apply_t8_proved
        && verify_asmref.gdt_reload_proved
        && verify_asmref.seal_vtd_unit_proved
        && verify_asmref.early_pci_bme_proved
        && verify_asmref.seal_pci_ecam_proved
        && verify_asmref.sweep_cr3_proved
        && verify_asmref.setup_paging_proved
        && verify_asmref.seal_vtd_dmar_proved
        && verify_asmref.nvme_tables_proved
        && verify_asmref.igpu_slpt_proved
        && verify_asmref.pci_walk_caps_proved
        && verify_asmref.kpti_prod_run_user_proved
        && verify_asmref.kpti_isr_common_proved
        && verify_asmref.total_proved_fns == 19;
    run_gated(&mut supplemental, verify_asmref_ok)?;
    if !verify_asmref_ok {
        return Err(format!("FAIL Verify Micro-asmrefine: {verify_asmref:?}"));
    }
    println!(
        "PASS [Micro-asmrefine verify] Z3 QF_BV unsat ({}/19 fns, {} insns, {}B): ct_eq_32={}, explicit_zero={}, scrub_stack={} ({}B), scrub_all={}, scrub_now={}, verify_pass={}, apply_t8={}, gdt_reload={}, vtd_unit={}, early_bme={}, pci_ecam={}, sweep_cr3={}, setup_pg={}, vtd_dmar={}, nvme_tbl={}, igpu_slpt={}, pci_caps={}, kpti_run={}, kpti_isr={} ({}ms).",
        verify_asmref.total_proved_fns,
        verify_asmref.total_proved_insns,
        verify_asmref.total_proved_bytes,
        verify_asmref.ct_eq_32_insns,
        verify_asmref.explicit_zero_insns,
        verify_asmref.scrub_stack_insns,
        verify_asmref.scrub_stack_bytes,
        verify_asmref.scrub_all_cells_insns,
        verify_asmref.scrub_now_insns,
        verify_asmref.verify_passphrase_insns,
        verify_asmref.apply_t8_insns,
        verify_asmref.gdt_reload_insns,
        verify_asmref.seal_vtd_unit_insns,
        verify_asmref.early_pci_bme_insns,
        verify_asmref.seal_pci_ecam_insns,
        verify_asmref.sweep_cr3_insns,
        verify_asmref.setup_paging_insns,
        verify_asmref.seal_vtd_dmar_insns,
        verify_asmref.nvme_tables_insns,
        verify_asmref.igpu_slpt_insns,
        verify_asmref.pci_walk_caps_insns,
        verify_asmref.kpti_prod_run_user_insns,
        verify_asmref.kpti_isr_common_insns,
        verify_asmref.elapsed_ms
    );

    let census_str: Vec<String> = disasm_audit
        .priv_census
        .iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect();
    println!(
        "OK: Gate 5 (0 disallowed SIMD/FP/x87; allowlisted: 1 .kpti xrstor64, 1 .kpti xsave64, 1 .text xsetbv, 0 ldmxcsr); Gate 5b (0 banned priv/VMX ops, .kpti={}B <= 4096B; census: {}); Gate 5c (0 W+X, hal_explicit_zero calls={}, scrub_stack={}B, ct_eq_32={} insns branchless CT); Gate 6 ({} .pdata fns, max {}B <= 4096B, __CxxFrameHandler3 stripped).",
        kpti_sz,
        census_str.join(", "),
        g5c_rep.explicit_zero_calls,
        g5c_rep.scrub_stack_frame_bytes,
        g5c_rep.ct_eq_insns,
        stack_rep.entry_count,
        stack_rep.max_single_frame_bytes
    );

    // -----------------------------------------------------------------------
    // [4b/6] Phase 0 Microkernel v2 Production Binary (`createos-prod.efi`)
    //        Same compiled `libkernel_hal.rlib`, zero-bloat gate (`.text <= 250 KiB`),
    //        Gates 5 / 5b / 5c / 6, bound to independent Verus O(1) `prod_gate`!
    // -----------------------------------------------------------------------
    println!("=== [4b/6] Phase 3 Microkernel v2 Production Binary (`createos-prod.efi`) & Gates ===");
    let (prod_efi_out, prod_map_out) =
        build_prod_kernel(lock, root, &out_dir, &rlibs, &cache_dir, &mut metrics)?;
    let prod_efi_sha = sha256_file_bytes(&prod_efi_out)
        .map_err(|e| format!("failed hashing prod BOOTX64.EFI: {e}"))?;
    let prod_efi_hex = to_hex(&prod_efi_sha);
    let prod_image_key = digest_to_key(&prod_efi_sha);
    let mut prod_gate = Gate::new(prod_image_key, 1);

    // Track D (Phase 19B-5b): +246 B over Phase 5 60,000 B for untrusted BDF hint (`read_vault_bdf_hint`
    // + `nvme_pick_ok`); total PROD `.text` remains strictly <= 256,000 B.
    let prod_bloat = check_prod_map_zero_bloat(&prod_efi_out, &prod_map_out, 256_000, 60_500)?;
    run_gated(&mut prod_gate, true)?;
    let prod_stack_rep = inspect_efi_stack(&prod_efi_out, 4096)?;
    let prod_cg_rep = inspect_efi_callgraph_stack(
        lock,
        &prod_efi_out,
        &prod_map_out,
        &prod_stack_rep,
        "run_prod_on_guarded_kstack",
        Some(("kstack_entry_trampoline", 48)),
        8_600,
        10_240,
        true,
    )?;
    let prod_disasm = audit_efi_disasm(lock, &prod_efi_out, 0, true)?;
    let prod_g5c = audit_efi_secret_hygiene(lock, &prod_efi_out, &prod_map_out, &prod_stack_rep)?;
    let prod_kpti_sz = prod_disasm.kpti_vsize.unwrap_or(0);
    let prod_g5_ok = prod_disasm.simd_hits.is_empty();
    let prod_g5b_ok = prod_disasm.banned_priv_hits.is_empty()
        && prod_kpti_sz > 0
        && prod_kpti_sz <= 4096
        && prod_disasm.kpti_xrstor64_count == 1
        && prod_disasm.kpti_xsave64_count == 1
        && prod_disasm.text_xsetbv_count == 1;
    let prod_g5c_ok = prod_g5c.violations.is_empty() && prod_g5c.ct_eq_16_insns > 0;
    let prod_cxx_ok = check_map_no_cxx_frame_handler(&prod_map_out).is_ok();
    let prod_g6_ok =
        prod_stack_rep.violations.is_empty() && prod_cg_rep.violations.is_empty() && prod_cxx_ok;
    run_gated(&mut prod_gate, prod_g5_ok)?;
    run_gated(&mut prod_gate, prod_g5b_ok)?;
    run_gated(&mut prod_gate, prod_g5c_ok)?;
    run_gated(&mut prod_gate, prod_g6_ok)?;
    if !prod_g5_ok {
        return Err(format!("FAIL Prod Gate 5: {:?}", prod_disasm.simd_hits));
    }
    if !prod_g5b_ok {
        return Err(format!(
            "FAIL Prod Gate 5b: banned={:?} kpti={}B xrstor64={} xsetbv={}",
            prod_disasm.banned_priv_hits,
            prod_kpti_sz,
            prod_disasm.kpti_xrstor64_count,
            prod_disasm.text_xsetbv_count
        ));
    }
    if !prod_g5c_ok {
        return Err(format!("FAIL Prod Gate 5c: {:?}", prod_g5c.violations));
    }
    if !prod_g6_ok {
        return Err(format!(
            "FAIL Prod Gate 6: stack={:?} callgraph={:?} cxx_stripped={prod_cxx_ok}",
            prod_stack_rep.violations, prod_cg_rep.violations
        ));
    }
    println!(
        "Built PROD: {} ({} bytes, .text={}B <= 256000B [strict HAL={}B <= 60500B, Verus={}B, SafeCore={}B], .rdata={}B, .data={}B, .kpti={}B, syms={}, sha256={})",
        prod_efi_out.display(),
        prod_bloat.file_bytes,
        prod_bloat.text_vsize,
        prod_bloat.hal_text_bytes,
        prod_bloat.verus_text_bytes,
        prod_bloat.prod_core_text_bytes,
        prod_bloat.rdata_vsize,
        prod_bloat.data_vsize,
        prod_bloat.kpti_vsize,
        prod_bloat.symbol_count,
        prod_efi_hex
    );
    println!(
        "OK: PROD Gates 5/5b/5c-v2/6/6b + Zero-Bloat PASS (0 SIMD, 0 syscall/swapgs, 0 W+X, hal_explicit_zero={}, scrub_stack={}B, ct_eq_32={} insns, ct_eq_16={} insns, {} .pdata fns max {}B <= 4096B; Gate 6b call-graph `{}`: {} fns, {} edges, {} indirect, tramp=+{}B, non-panic={}B <= 8600B, panic-incl={}B <= 10240B).",
        prod_g5c.explicit_zero_calls,
        prod_g5c.scrub_stack_frame_bytes,
        prod_g5c.ct_eq_insns,
        prod_g5c.ct_eq_16_insns,
        prod_stack_rep.entry_count,
        prod_stack_rep.max_single_frame_bytes,
        prod_cg_rep.root_name,
        prod_cg_rep.reachable_fns,
        prod_cg_rep.direct_edges,
        prod_cg_rep.indirect_calls.len(),
        prod_cg_rep.entry_overhead_bytes,
        prod_cg_rep.max_non_panic_bytes,
        prod_cg_rep.max_total_bytes
    );
    let chain_str: Vec<String> = prod_cg_rep
        .worst_non_panic_chain
        .iter()
        .map(|(n, b)| format!("{n}({b}B)"))
        .collect();
    println!("  [Gate 6b] Worst non-panic call chain ({}B): {}", prod_cg_rep.max_non_panic_bytes, chain_str.join(" -> "));
    let prod_asmref = verify_micro_asmrefine(lock, &prod_efi_out, &prod_map_out, true)?;
    let prod_asmref_ok = prod_asmref.ct_eq_32_proved
        && prod_asmref.ct_eq_16_proved
        && prod_asmref.explicit_zero_proved
        && prod_asmref.scrub_stack_proved
        && prod_asmref.scrub_all_cells_proved
        && prod_asmref.scrub_now_proved
        && prod_asmref.tpm2_uc_proved
        && prod_asmref.flip_ro_proved
        && prod_asmref.wm_zero_px_proved
        && prod_asmref.reset_xsave_proved
        && prod_asmref.audit_pml4_proved
        && prod_asmref.present_clip_proved
        && prod_asmref.revoke_barrier_proved
        && prod_asmref.super_l_barrier_proved
        && prod_asmref.verify_passphrase_proved
        && prod_asmref.apply_t8_proved
        && prod_asmref.stage_domain_proved
        && prod_asmref.run_domain_proved
        && prod_asmref.write_frame_proved
        && prod_asmref.blit_span_proved
        && prod_asmref.gdt_reload_proved
        && prod_asmref.flip_ring_ro_proved
        && prod_asmref.map_ring_d3_proved
        && prod_asmref.finish_ring_proved
        && prod_asmref.read_frame_proved
        && prod_asmref.seal_vtd_unit_proved
        && prod_asmref.early_pci_bme_proved
        && prod_asmref.seal_pci_ecam_proved
        && prod_asmref.sweep_cr3_proved
        && prod_asmref.setup_paging_proved
        && prod_asmref.seal_vtd_dmar_proved
        && prod_asmref.nvme_tables_proved
        && prod_asmref.igpu_slpt_proved
        && prod_asmref.pci_walk_caps_proved
        && prod_asmref.kpti_prod_run_user_proved
        && prod_asmref.kpti_isr_common_proved
        && prod_asmref.poly1305_finalize_proved
        && prod_asmref.stage_domain_mp_proved
        && prod_asmref.total_proved_fns == 38;
    run_gated(&mut prod_gate, prod_asmref_ok)?;
    if !prod_asmref_ok {
        return Err(format!("FAIL Prod Micro-asmrefine: {prod_asmref:?}"));
    }
    println!(
        "PASS [Micro-asmrefine PROD] Z3 QF_BV unsat ({}/38 fns, {} insns, {}B): ct32={}, ct16={}, poly1305_fin={}, stage_mp={}, explicit_zero={}, scrub_stk={} ({}B), scrub_all={}, scrub_now={}, tpm2_uc={}, flip_ro={}, wm_0px={}, xsave_rst={}, audit_pml4={}, present_clip={}, revoke_bar={}, super_l={}, verify_pass={}, apply_t8={}, stage_dom={}, run_dom={}, wr_frame={}, rd_frame={}, blit_span={}, gdt_reload={}, map_ring={}, flip_ring={}, finish_ring={}, vtd_unit={}, early_bme={}, pci_ecam={}, sweep_cr3={}, setup_pg={}, vtd_dmar={}, nvme_tbl={}, igpu_slpt={}, pci_caps={}, kpti_run={}, kpti_isr={} ({}ms).",
        prod_asmref.total_proved_fns,
        prod_asmref.total_proved_insns,
        prod_asmref.total_proved_bytes,
        prod_asmref.ct_eq_32_insns,
        prod_asmref.ct_eq_16_insns,
        prod_asmref.poly1305_finalize_insns,
        prod_asmref.stage_domain_mp_insns,
        prod_asmref.explicit_zero_insns,
        prod_asmref.scrub_stack_insns,
        prod_asmref.scrub_stack_bytes,
        prod_asmref.scrub_all_cells_insns,
        prod_asmref.scrub_now_insns,
        prod_asmref.tpm2_uc_insns,
        prod_asmref.flip_ro_insns,
        prod_asmref.wm_zero_px_insns,
        prod_asmref.reset_xsave_insns,
        prod_asmref.audit_pml4_insns,
        prod_asmref.present_clip_insns,
        prod_asmref.revoke_barrier_insns,
        prod_asmref.super_l_barrier_insns,
        prod_asmref.verify_passphrase_insns,
        prod_asmref.apply_t8_insns,
        prod_asmref.stage_domain_insns,
        prod_asmref.run_domain_insns,
        prod_asmref.write_frame_insns,
        prod_asmref.read_frame_insns,
        prod_asmref.blit_span_insns,
        prod_asmref.gdt_reload_insns,
        prod_asmref.map_ring_d3_insns,
        prod_asmref.flip_ring_ro_insns,
        prod_asmref.finish_ring_insns,
        prod_asmref.seal_vtd_unit_insns,
        prod_asmref.early_pci_bme_insns,
        prod_asmref.seal_pci_ecam_insns,
        prod_asmref.sweep_cr3_insns,
        prod_asmref.setup_paging_insns,
        prod_asmref.seal_vtd_dmar_insns,
        prod_asmref.nvme_tables_insns,
        prod_asmref.igpu_slpt_insns,
        prod_asmref.pci_walk_caps_insns,
        prod_asmref.kpti_prod_run_user_insns,
        prod_asmref.kpti_isr_common_insns,
        prod_asmref.elapsed_ms
    );

    if goal == PipelineGoal::SoldierControl {
        return selftest::soldier_control(lock, root, &out_dir, &rlibs, &cache_dir,
            &mut metrics, &efi_bytes_sha, &live_soldiers.with_extension("ram"));
    }

    // Optional capture target only. It never shares the normal ESP or
    // replaces a digest or verdict in the release suite.
    if crimson_test {
        let (probe, _) = build_kernel_variant(lock, root, &out_dir, &rlibs,
            "esp-crimson-exc-test", &["plant_wp_fault", "qemu_crimson_test"],
            &cache_dir, &mut metrics)?;
        let probe_sha = sha256_file_bytes(&probe).map_err(|e| e.to_string())?;
        if probe_sha == efi_bytes_sha {
            return Err("crimson probe aliased the normal image".into());
        }
        println!("QEMU-only crimson fault probe (not for release): {} sha256={}",
            probe.display(), to_hex(&probe_sha));
    }

    // -----------------------------------------------------------------------
    // [5/6] Independent Host-Side QEMU QMP + TCG `-d int` Security Oracle Suite
    //       (Daybreak #3 Finding #2: Release verdicts come from host-observed
    //        QEMU registers, VT-d hardware tables, MMU translations, and TCG
    //        exception traces — NEVER from guest serial strings alone!)
    // -----------------------------------------------------------------------
    let mut oracle_suite = RuntimeOracleSuite::new(image_key);
    let mut prod_oracle22_ok = false;
    let mut prod_oracle23_ok = false;
    let mut prod_oracle23_outside_exact = false;
    let mut prod_oracle23_zero_clear = false;
    if run_qemu {
        println!("=== [5/6] QEMU Independent Host-Side QMP + TCG Oracle Suite (Q35 + OVMF + Intel VT-d) ===");
        let obs0 = run_qemu_with_host_oracle(lock, &out_dir, "esp", "qemu-slice6-serial", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let diag_ok = !obs0.serial_diag.contains("FATAL")
            && !obs0.serial_diag.contains("PANIC")
            && obs0.serial_diag.contains("V1 suite PASS")
            && obs0.serial_diag.contains("V1L suite PASS")
            && obs0.serial_diag.contains("V1L N-TAMPER-L RET+SHA rejected, rollback 8 CC/S_RO PASS")
            && obs0.serial_diag.contains("V1L empty dispatch withheld PASS")
            && obs0.serial_diag.contains("V1L digest and version mismatch withheld PASS")
            && obs0.serial_diag.contains("V1L linked install refused, 256 out-of-range dispatches withheld PASS")
            && obs0.serial_diag.lines().any(|s| s == "SERIAL_PROBE: OK")
            && obs0.serial_diag.lines().any(|s| {
                // Every hypervisor map has two slow audits. Reconstruct the
                // schedule independently of the guest's byte counter.
                let Some(tail) = s.strip_prefix("V1L_PATROL_SUMMARY sweeps=") else { return false };
                let Some((sweeps, tail)) = tail.split_once(" slot_checks=") else { return false };
                let Some((checks, tail)) = tail.split_once(" slow_audits=") else { return false };
                let Some(audits) = tail.strip_suffix(" PASS") else { return false };
                let Ok(n) = audits.parse::<u32>() else { return false };
                n >= 512 && n % 2 == 0 && checks.parse::<u32>() == Ok(n / 64)
                    && sweeps.parse::<u32>() == Ok(n / 512)
            })
            && obs0.serial_diag.contains("V1L M41 resident byte stores, MOVZX, six CMOV scalar=0xd6d6 x3 patrol and unload PASS")
            && obs0.serial_diag.contains("V1L M51 pinned 524288 bytes x2 carry ingress BaseMismatch PinBusy withheld leaked=0 PASS")
            && obs0.serial_diag.contains("V1L W9 32 registers across 2 chunks scalar=528 PASS")
            && obs0.serial_diag.contains("V1L fuel=1 clean UD2 Withheld(FuelExhausted) unchanged PASS")
            && obs0.serial_diag.contains("V1L C2 length=9 capacity=8 Withheld(Fault) unchanged PASS")
            && obs0.serial_diag.contains("V1L C1 mixed 8 RO, sentinel=55 x1536, lens=0/5, zero tails=512/1019 PASS")
            && obs0.serial_diag.contains("V1L zero-row reader accepted, one-row reader BlockBusy PASS")
            && obs0.serial_diag.contains("V1L_FLAGSHIP flags=31 smi_excl=0 ")
            && obs0.serial_diag.contains("V1L CreateEngine reference 3 beats parity+C1 PASS")
            && obs0.serial_diag.contains("V1L FastCut reference 12 beats all keys and empty C1 PASS")
            && obs0.serial_diag.contains("V1L FastCut BaseMismatch unchanged snapshot + owners free=40 leaked=0 PASS")
            && obs0.serial_diag.contains("V1L CreateEngine one-shot empty-frustum draw lens=0 C1=4096 empty reader OK one row BlockBusy PASS")
            && obs0.serial_diag.contains("V1L one-shot hostile six indices fetch=-1 gather=0 table+slots intact PASS")
            && ["ce_uniform","ce_clustered","fc_steady"].iter().all(|name|
                obs0.serial_diag.lines().filter(|line| line.starts_with(&format!("V1L_FLAGSHIP {name} k=3 "))
                    && line.ends_with("parity+C1 PASS")).count() == 1)
            && obs0.serial_diag.contains("V1L explicit uninstall 8 CC/S_RO PASS")
            && obs0.serial_diag.contains("=== SLICE6 VALIDATOR KEDIT AVX2 KERNEL COMPLETE ===");
        let hwm = obs0.serial_diag.lines().find_map(|s| s.strip_prefix("V1_KSTACK_HWM: ")?.trim().parse::<u64>().ok());
        let hwm_l = obs0.serial_diag.lines().find_map(|s| s.strip_prefix("V1L_KSTACK_HWM: ")?.trim().parse::<u64>().ok());
        let orbit = [lens[1], lens[2], lens[3]];
        let opt = [lens[4], lens[5]];
        const K_HV: usize = 3;
        let host_normal_res = obs0.verify_normal_boot_host_oracle().and_then(|_| {
            obs0.verify_step9_v1(&lens, false)?;
            obs0.verify_step10_v1l(orbit, opt, K_HV, "normal")?;
            qmp_oracle::check_soldier_serial(&obs0.serial_diag)?;
            if !diag_ok || !matches!(hwm, Some(1..=12288)) || !matches!(hwm_l, Some(1..=8600)) {
                return Err(format!("incomplete guest suite or invalid V1/V1L watermarks {hwm:?}/{hwm_l:?}"));
            }
            println!("  PASS Step 9 O1-O7, inactive PML4[2]=0, V1_KSTACK_HWM: {}", hwm.unwrap());
            println!("  PASS Step 10 V1L suite, inactive PML4[2]=0, V1L_KSTACK_HWM: {}", hwm_l.unwrap());
            Ok(())
        });
        let host_normal_ok = host_normal_res.is_ok();
        if !oracle_suite.record_named_slot(0, image_key, host_normal_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Normal Boot slot 0 binding".into());
        }
        run_gated(&mut image_gate, host_normal_ok)?;
        if let Err(err) = host_normal_res {
            return Err(format!("FAIL [QEMU Normal Boot Host Oracle]: {err}\n--- secondary serial diag ---\n{}", obs0.serial_diag));
        }
        println!(
            "PASS [QEMU Normal Boot — Host QMP+TCG Oracle] CR0=0x{:x} CR4=0x{:x} EFER=0x{:x} GDT.lim=0x{:x} VT-d.GSTS=0x{:08x} root0={} irt0={} dmar_unmap={} ecam_unmap={} TCG(r3_ud={}, r3_pf={}, r3_gp={}, r3_irq={}) [diag_complete={diag_ok}].",
            obs0.cr0,
            obs0.cr4,
            obs0.efer,
            obs0.gdt_limit,
            obs0.vtd_gsts,
            obs0.vtd_root_all_zero,
            obs0.vtd_irt_all_zero,
            obs0.dmar_unmapped,
            obs0.ecam_unmapped,
            obs0.count_ring3_vec(6),
            obs0.count_ring3_vec(14),
            obs0.count_ring3_vec(13),
            obs0.count_ring3_external_irq(),
        );

        // Planted Fault #1: CR0.WP + W^X (Host TCG #PF err=0x3 cpl=0 + QMP CR0.WP=1)
        let (f1_efi, _) = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-wp-fault", &["plant_wp_fault"], &cache_dir, &mut metrics,
        )?;
        let f1_key = digest_to_key(&sha256_file_bytes(&f1_efi).map_err(|e| format!("failed hashing fault 1 image: {e}"))?);
        let obs1 = run_qemu_with_host_oracle(lock, &out_dir, "esp-wp-fault", "qemu-wp-fault", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let f1_cr2 = obs1.ring0_pf_matching(0x3, None, None);
        let q1_ok = obs1.shutdown_event_ok
            && obs1.clean_exit
            && (obs1.cr0 & (1u64 << 16)) != 0
            && obs1.gdt_limit == 0x37
            && f1_cr2.is_some();
        if !oracle_suite.record_named_slot(1, f1_key, q1_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Planted Fault #1 distinct digest binding".into());
        }
        run_gated(&mut image_gate, q1_ok)?;
        if !q1_ok {
            return Err(format!("FAIL [Host Oracle Planted Fault #1 WP]: cr0=0x{:x} cr2={:?} ex={:?}", obs1.cr0, f1_cr2, obs1.exceptions));
        }
        println!("PASS [Host Oracle Fault #1 — CR0.WP + W^X] TCG observed Ring-0 #PF err=0x3 cr2=0x{:x} (CR0.WP=1, variant_bound=1).", f1_cr2.unwrap());

        // Planted Fault #2: Per-Owner Column Isolation (Host TCG #PF err=0x0 cpl=0 + QMP gva2gpa(CR2)==Unmapped)
        let (f2_efi, _) = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-col-fault", &["plant_col_isolation_fault"], &cache_dir, &mut metrics,
        )?;
        let f2_key = digest_to_key(&sha256_file_bytes(&f2_efi).map_err(|e| format!("failed hashing fault 2 image: {e}"))?);
        let obs2 = run_qemu_with_host_oracle(lock, &out_dir, "esp-col-fault", "qemu-col-fault", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let f2_cr2 = obs2.ring0_pf_matching(0x0, None, None);
        let q2_ok = obs2.shutdown_event_ok
            && obs2.clean_exit
            && obs2.cr2_unmapped
            && f2_cr2.is_some()
            && f2_cr2 == Some(obs2.cr2);
        if !oracle_suite.record_named_slot(2, f2_key, q2_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Planted Fault #2 distinct digest binding".into());
        }
        run_gated(&mut image_gate, q2_ok)?;
        if !q2_ok {
            return Err(format!("FAIL [Host Oracle Planted Fault #2 Col]: cr2_unmapped={} cr2={:?} reg_cr2=0x{:x}", obs2.cr2_unmapped, f2_cr2, obs2.cr2));
        }
        println!("PASS [Host Oracle Fault #2 — Column Isolation] TCG observed Ring-0 #PF err=0x0 cr2=0x{:x} (QMP gva2gpa=Unmapped, variant_bound=1).", f2_cr2.unwrap());

        // Planted Fault #3: Post-Seal ECAM Unmap (Host TCG #PF err=0x0 cr2=0xe0000000 + QMP ecam_unmapped)
        let (f3_efi, _) = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-ecam-fault", &["plant_ecam_fault"], &cache_dir, &mut metrics,
        )?;
        let f3_key = digest_to_key(&sha256_file_bytes(&f3_efi).map_err(|e| format!("failed hashing fault 3 image: {e}"))?);
        let obs3 = run_qemu_with_host_oracle(lock, &out_dir, "esp-ecam-fault", "qemu-ecam-fault", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let f3_cr2 = obs3.ring0_pf_matching(0x0, Some(0xe000_0000), None);
        let q3_ok = obs3.shutdown_event_ok
            && obs3.clean_exit
            && obs3.ecam_unmapped
            && f3_cr2 == Some(0xe000_0000);
        if !oracle_suite.record_named_slot(3, f3_key, q3_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Planted Fault #3 distinct digest binding".into());
        }
        run_gated(&mut image_gate, q3_ok)?;
        if !q3_ok {
            return Err(format!("FAIL [Host Oracle Planted Fault #3 ECAM]: ecam_unmapped={} cr2={:?}", obs3.ecam_unmapped, f3_cr2));
        }
        println!("PASS [Host Oracle Fault #3 — Post-Seal ECAM Unmap] TCG observed Ring-0 #PF err=0x0 cr2=0xe0000000 (QMP gva2gpa=Unmapped, variant_bound=1).");

        // Planted Fault #4: Sealed S_RO GDT Write (Host TCG #PF err=0x3 cr2==GDT.base from QMP info registers)
        let (f4_efi, _) = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-gdt-fault", &["plant_gdt_ro_fault"], &cache_dir, &mut metrics,
        )?;
        let f4_key = digest_to_key(&sha256_file_bytes(&f4_efi).map_err(|e| format!("failed hashing fault 4 image: {e}"))?);
        let obs4 = run_qemu_with_host_oracle(lock, &out_dir, "esp-gdt-fault", "qemu-gdt-fault", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let f4_cr2 = if obs4.gdt_base != 0 {
            obs4.ring0_pf_matching(0x3, Some(obs4.gdt_base), None)
        } else {
            None
        };
        let q4_ok = obs4.shutdown_event_ok
            && obs4.clean_exit
            && obs4.gdt_limit == 0x37
            && f4_cr2 == Some(obs4.gdt_base);
        if !oracle_suite.record_named_slot(4, f4_key, q4_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Planted Fault #4 distinct digest binding".into());
        }
        run_gated(&mut image_gate, q4_ok)?;
        if !q4_ok {
            return Err(format!("FAIL [Host Oracle Planted Fault #4 GDT]: gdt_base=0x{:x} gdt_lim=0x{:x} cr2={:?}", obs4.gdt_base, obs4.gdt_limit, f4_cr2));
        }
        println!("PASS [Host Oracle Fault #4 — Sealed S_RO GDT] TCG observed Ring-0 #PF err=0x3 cr2=0x{:x} == QMP GDT.base (variant_bound=1).", obs4.gdt_base);

        // Planted Fault #5: Post-Seal DMAR Unmap (Host TCG #PF err=0x0 cr2=0xfed90000 + QMP dmar_unmapped + VT-d GSTS sealed)
        let (f5_efi, _) = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-dmar-fault", &["plant_dmar_fault"], &cache_dir, &mut metrics,
        )?;
        let f5_key = digest_to_key(&sha256_file_bytes(&f5_efi).map_err(|e| format!("failed hashing fault 5 image: {e}"))?);
        let obs5 = run_qemu_with_host_oracle(lock, &out_dir, "esp-dmar-fault", "qemu-dmar-fault", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let f5_cr2 = obs5.ring0_pf_matching(0x0, Some(0xfed9_0000), None);
        let q5_ok = obs5.shutdown_event_ok
            && obs5.clean_exit
            && obs5.dmar_unmapped
            && (obs5.vtd_gsts & 0xC700_0000) == 0xC700_0000
            && f5_cr2 == Some(0xfed9_0000);
        if !oracle_suite.record_named_slot(5, f5_key, q5_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Planted Fault #5 distinct digest binding".into());
        }
        run_gated(&mut image_gate, q5_ok)?;
        if !q5_ok {
            return Err(format!("FAIL [Host Oracle Planted Fault #5 DMAR]: dmar_unmapped={} gsts=0x{:08x} cr2={:?}", obs5.dmar_unmapped, obs5.vtd_gsts, f5_cr2));
        }
        println!("PASS [Host Oracle Fault #5 — Post-Seal DMAR Unmap] TCG observed Ring-0 #PF err=0x0 cr2=0xfed90000 (QMP gva2gpa=Unmapped, GSTS=0x{:08x}, variant_bound=1).", obs5.vtd_gsts);

        // Planted Fault #6: Sealed S_RO XSAVE Page Write (Host TCG #PF err=0x3 cpl=0 (cr2 & 0xfff)==0xff8)
        let (f6_efi, _) = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-xsave-fault", &["plant_xsave_ro_fault"], &cache_dir, &mut metrics,
        )?;
        let f6_key = digest_to_key(&sha256_file_bytes(&f6_efi).map_err(|e| format!("failed hashing fault 6 image: {e}"))?);
        let obs6 = run_qemu_with_host_oracle(lock, &out_dir, "esp-xsave-fault", "qemu-xsave-fault", Duration::from_secs(25))?;
        metrics.qemu_runs += 1;
        let f6_cr2 = obs6.ring0_pf_matching(0x3, None, Some(0xFF8));
        let q6_ok = obs6.shutdown_event_ok
            && obs6.clean_exit
            && (obs6.cr0 & (1u64 << 16)) != 0
            && f6_cr2.is_some();
        if !oracle_suite.record_named_slot(6, f6_key, q6_ok) {
            return Err("FAIL: RuntimeOracleSuite rejected Planted Fault #6 distinct digest binding".into());
        }
        run_gated(&mut image_gate, q6_ok)?;
        if !q6_ok {
            return Err(format!("FAIL [Host Oracle Planted Fault #6 XSAVE]: cr0=0x{:x} cr2={:?}", obs6.cr0, f6_cr2));
        }
        println!("PASS [Host Oracle Fault #6 — Sealed S_RO XSAVE] TCG observed Ring-0 #PF err=0x3 cr2=0x{:x} (+0xff8 latch, variant_bound=1).", f6_cr2.unwrap());

        let (active_efi, _) = build_kernel_variant(lock, root, &out_dir, &rlibs, "esp-v1-active",
            &["plant_v1_freeze_active"], &cache_dir, &mut metrics)?;
        let active_key = digest_to_key(&sha256_file_bytes(&active_efi).map_err(|e| e.to_string())?);
        let frozen = run_qemu_with_host_oracle(lock, &out_dir, "esp-v1-active", "qemu-v1-active", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let walk = frozen.verify_normal_boot_host_oracle().and_then(|_| frozen.verify_step9_v1(&lens, true));
        if !oracle_suite.record_named_slot(7, active_key, walk.is_ok()) {
            return Err("FAIL: RuntimeOracleSuite rejected V1 freeze digest binding".into());
        }
        run_gated(&mut image_gate, walk.is_ok())?;
        walk.map_err(|e| format!("V1 freeze failed: {e}\n{}", frozen.serial_diag))?;
        if oracle_suite.all_verified_for(image_key) {
            return Err("FAIL: release accepted without the V1L freeze verdict".into());
        }
        println!("  PASS release blocked with the first 8 verdicts and slot 8 missing.");
        println!("PASS [Host Oracle #8 — V1 active] 18 distinct leaves, exact flags/guards, GDT/IDT/XSAVE disjoint, ctx and Orbit input verified, V1L inactive (8/12).");

        let (large_efi, _) = build_kernel_variant(lock, root, &out_dir, &rlibs, "esp-v1l-active",
            &["plant_v1l_freeze_active"], &cache_dir, &mut metrics)?;
        let large_key = digest_to_key(&sha256_file_bytes(&large_efi).map_err(|e| e.to_string())?);
        let large = run_qemu_with_host_oracle(lock, &out_dir, "esp-v1l-active", "qemu-v1l-active", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let walk = large.verify_normal_boot_host_oracle()
            .and_then(|_| large.verify_step9_v1(&lens, false))
            .and_then(|_| large.verify_step10_v1l(orbit, opt, K_HV, "opt"));
        if !oracle_suite.record_named_slot(8, large_key, walk.is_ok()) {
            return Err("FAIL: RuntimeOracleSuite rejected V1L freeze digest binding".into());
        }
        run_gated(&mut image_gate, walk.is_ok())?;
        walk.map_err(|e| format!("V1L freeze failed: {e}\n{}", large.serial_diag))?;
        // The mixed and engine checkpoints follow C1 before revocation.
        // All three active images bind distinct digests into the release decision.
        let (mixed_efi, _) = build_kernel_variant(lock, root, &out_dir, &rlibs, "esp-v1l-mixed",
            &["plant_v1l_freeze_mixed"], &cache_dir, &mut metrics)?;
        let mixed_sha = sha256_file_bytes(&mixed_efi).map_err(|e| e.to_string())?;
        let mixed = run_qemu_with_host_oracle(lock, &out_dir, "esp-v1l-mixed", "qemu-v1l-mixed", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let walk = mixed.verify_normal_boot_host_oracle()
            .and_then(|_| mixed.verify_step9_v1(&lens, false))
            .and_then(|_| mixed.verify_step10_v1l(orbit, opt, K_HV, "mixed"));
        run_gated(&mut supplemental, walk.is_ok())?;
        walk.map_err(|e| format!("V1L mixed freeze failed: {e}\n{}", mixed.serial_diag))?;
        if !oracle_suite.record_v1l_mixed(digest_to_key(&mixed_sha), true) {
            return Err("FAIL: RuntimeOracleSuite rejected V1L mixed digest binding".into());
        }
        println!("  V1L mixed freeze sha256={}", to_hex(&mixed_sha));
        let (engine_efi, _) = build_kernel_variant(lock, root, &out_dir, &rlibs, "esp-v1l-flagship",
            &["plant_v1l_freeze_flagship"], &cache_dir, &mut metrics)?;
        let engine_sha = sha256_file_bytes(&engine_efi).map_err(|e| e.to_string())?;
        let engine = run_qemu_with_host_oracle(lock, &out_dir, "esp-v1l-flagship", "qemu-v1l-flagship", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let walk = engine.verify_normal_boot_host_oracle()
            .and_then(|_| engine.verify_step9_v1(&lens, false))
            .and_then(|_| engine.verify_step10_v1l(orbit, opt, K_HV, "engine"));
        run_gated(&mut supplemental, walk.is_ok())?;
        walk.map_err(|e| format!("V1L flagship freeze failed: {e}\n{}", engine.serial_diag))?;
        if !oracle_suite.record_v1l_flagship(digest_to_key(&engine_sha), true) {
            return Err("FAIL: RuntimeOracleSuite rejected flagship digest binding".into());
        }
        println!("  V1L flagship freeze sha256={}", to_hex(&engine_sha));
        println!("PASS [Host Oracle #9 — V1L active n=4096 + unified carry/ingress + mixed + CreateEngine] cache SHA, seals, aliases, guards, context, rows, C1, W9 and 9 identity S_RO upper tables (9/12).");
        if oracle_suite.all_verified_for(image_key) {
            return Err("FAIL: release accepted without cache Fault #7".into());
        }
        println!("  PASS release blocked with the cache write fault verdict missing.");
        let (f7_efi, _) = build_kernel_variant(lock, root, &out_dir, &rlibs,
            "esp-v1l-cache-fault", &["plant_v1l_cache_fault"], &cache_dir, &mut metrics)?;
        let f7_key = digest_to_key(&sha256_file_bytes(&f7_efi).map_err(|e| e.to_string())?);
        let obs7 = run_qemu_with_host_oracle(lock, &out_dir, "esp-v1l-cache-fault",
            "qemu-v1l-cache-fault", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let fault = obs7.verify_cache_fault();
        if !oracle_suite.record_named_slot(9, f7_key, fault.is_ok()) {
            return Err("FAIL: RuntimeOracleSuite rejected cache fault digest binding".into());
        }
        run_gated(&mut image_gate, fault.is_ok())?;
        let pa = fault.map_err(|e| format!("FAIL [Host Oracle Fault #7]: {e}\n{}", obs7.serial_diag))?;
        println!("PASS [Host Oracle Fault #7 — resident code] TCG Ring-0 #PF err=0x3 CR2={pa:#x} == cache[0], WP=1, guest_shutdown=true, variant_bound=1 (10/12).");
        for (slot,esp,cfg,tag) in [
            (10usize,"esp-nvme-ro","nvme_ro_image","Host Oracle #11"),
            (11usize,"esp-nvme-dma-fault","plant_nvme_dma_escape","Fault #8")
        ] {
            if oracle_suite.all_verified_for(image_key) || image_gate.slot_count()!=slot {
                return Err(format!("invalid gate before {esp}"));
            }
            let (efi, map) = build_kernel_variant(
                lock, root, &out_dir, &rlibs, esp, &[cfg], &cache_dir, &mut metrics,
            )?;
            let code = audit_efi_disasm(lock, &efi, 0, true)?;
            let frames = inspect_efi_stack(&efi, 4096)?;
            let kpti = code.kpti_vsize.unwrap_or(0);
            if !code.simd_hits.is_empty() || !code.banned_priv_hits.is_empty()
                || code.kpti_xrstor64_count != 1 || code.text_xsetbv_count != 1
                || !(1..=4096).contains(&kpti) || !frames.violations.is_empty()
                || check_map_no_cxx_frame_handler(&map).is_err()
            {
                return Err(format!("FAIL {esp} binary gates"));
            }
            println!("  {esp} Gate 5/5b SIMD/x87=0 banned=0 .kpti={kpti}B max .pdata={}B",
                     frames.max_single_frame_bytes);
            let digest=sha256_file_bytes(&efi).map_err(|e|e.to_string())?;
            let result=run_qemu_with_host_oracle(lock,&out_dir,esp,&format!("qemu-{esp}"),Duration::from_secs(90));
            metrics.qemu_runs+=1;
            let same=sha256_file_bytes(&efi).map_err(|e|e.to_string())?==digest;
            let ok=result.is_ok() && same;
            run_gated(&mut image_gate,ok)?;
            if !oracle_suite.record_named_slot(slot,digest_to_key(&digest),ok) || !same {
                return Err(format!("invalid {esp} image binding"));
            }
            result?;
            println!("PASS [{tag}] {esp} slot={slot} image_sha256={} ({}/12)",to_hex(&digest),slot+1);
        }

        qmp_oracle::check_console_control()?;
        let answers=qmp_oracle::blang_answers(lock,&out_dir)?;
        let mut images=vec![efi_bytes_sha];
        for (name,esp,cfg,reason) in [
            ("N13","esp-console-stale","plant_console_scroll_stale","console pixel mismatch scroll=29 skip=2 "),
            ("N14","esp-console-drop","plant_kbd_drop","input receipt: "),
            ("S14-N6","esp-blang-invalid","plant_s14_bad_insn","blang install refused: Invalid "),
            ("S14-N7","esp-blang-fault","plant_s14_ring3_fault","blang ring3 fault vec=14 recovered "),
        ] {
            let (efi,map)=build_kernel_variant(lock,root,&out_dir,&rlibs,esp,&[cfg],&cache_dir,&mut metrics)?;
            let digest=sha256_file_bytes(&efi).map_err(|e|e.to_string())?;
            let code=audit_efi_disasm(lock,&efi,0,true)?;
            let frames=inspect_efi_stack(&efi,4096)?;
            if images.contains(&digest) || !code.simd_hits.is_empty() || !code.banned_priv_hits.is_empty()
                || code.kpti_xrstor64_count!=1 || code.text_xsetbv_count!=1 ||
                !(1..=4096).contains(&code.kpti_vsize.unwrap_or(0)) || !frames.violations.is_empty()
                || check_map_no_cxx_frame_handler(&map).is_err() {
                return Err(format!("{name} binary gate or image identity"));
            }
            images.push(digest);
            let stem=format!("qemu-{esp}");
            println!("  {name} Gates 5/5b/6 .kpti={}B max_frame={}B size={}B",
                code.kpti_vsize.unwrap_or(0),frames.max_single_frame_bytes,fs::metadata(&efi).map_err(|e|e.to_string())?.len());
            let test=match name {
                "S14-N6"=>qmp_oracle::run_blang(lock,&out_dir,esp,&stem,&answers,qmp_oracle::BlangMode::Invalid),
                "S14-N7"=>qmp_oracle::run_blang(lock,&out_dir,esp,&stem,&answers,qmp_oracle::BlangMode::Fault),
                _=>qmp_oracle::run_console(lock,&out_dir,esp,&stem,qmp_oracle::ConsoleMode::Standard),
            };
            metrics.qemu_runs+=1;
            let rejection=test.err().unwrap_or_default();
            let same=sha256_file_bytes(&efi).map_err(|e|e.to_string())?==digest;
            let ok=same && rejection.starts_with(reason);
            run_gated(&mut supplemental,ok)?;
            if !ok {return Err(format!("{name} missing targeted refusal: {rejection}"));}
            println!("PASS [{name}] image_sha256={} max_frame={} refused: {rejection}",
                to_hex(&digest),frames.max_single_frame_bytes);
        }
        for (mode, stem) in CONSOLE_RUNS {
            let live = qmp_oracle::run_console(lock, &out_dir, "esp", stem, mode);
            metrics.qemu_runs += 1;
            let same = sha256_file_bytes(&efi_out).map_err(|e| e.to_string())? == efi_bytes_sha;
            run_gated(&mut supplemental, live.is_ok() && same)?;
            live?;
            if !same { return Err("Oracle 13 release image drift".into()); }
            let (w, h) = mode.size();
            println!("PASS [Host Oracle #13] release image_sha256={} {w}x{h}", to_hex(&efi_bytes_sha));
        }
        let live=qmp_oracle::run_blang(lock,&out_dir,"esp","qemu_step14_console",&answers,qmp_oracle::BlangMode::Release);
        metrics.qemu_runs+=1;
        let same=sha256_file_bytes(&efi_out).map_err(|e|e.to_string())?==efi_bytes_sha;
        run_gated(&mut supplemental,live.is_ok() && same)?;
        live?;
        if !same {return Err("Oracle 14 release image drift".into());}
        println!("PASS [Host Oracle #14] release image_sha256={} 1280x800",to_hex(&efi_bytes_sha));

        // Host Oracle #22: Phase 3 Production Binary 6-Domain Ring-3 Visual Split & `Super+L` Barrier
        let prod_obs = run_qemu_with_host_oracle(
            lock,
            &out_dir,
            "esp-prod",
            "qemu-prod-phase3-serial",
            Duration::from_secs(30),
        )?;
        metrics.qemu_runs += 1;
        let prod_res = prod_obs.verify_prod_phase3_host_oracle();
        let prod_same = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        prod_oracle22_ok = prod_res.is_ok() && prod_same;
        run_gated(&mut prod_gate, prod_oracle22_ok)?;
        let (prod_r3_syscalls, prod_r3_pfs) = prod_res
            .map_err(|e| format!("FAIL [Prod Phase 3 Host Oracle #22]: {e}\n{}", prod_obs.serial_diag))?;
        if !prod_same {
            return Err("Prod Phase 3 Oracle #22 release image drift".into());
        }
        let prod_hwm = prod_obs
            .serial_diag
            .lines()
            .find_map(|s| s.strip_prefix("PROD_KSTACK_HWM: ")?.trim().parse::<u64>().ok())
            .unwrap_or(0);
        println!(
            "PASS [Host Oracle #22 — PROD Microkernel v2 Phase 3] sha256={} TCG_CPL3(int80={}, pf={}) CR0=0x{:x} CR4=0x{:x} EFER=0x{:x} VT-d.GSTS=0x{:08x} tpm2_uc={} dmar_unmap={} ecam_unmap={} GOP_SuperL=OK PROD_KSTACK_HWM={}B <= 8600B.",
            prod_efi_hex,
            prod_r3_syscalls,
            prod_r3_pfs,
            prod_obs.cr0,
            prod_obs.cr4,
            prod_obs.efer,
            prod_obs.vtd_gsts,
            prod_obs.tpm2_mmio_uc_ok,
            prod_obs.dmar_unmapped,
            prod_obs.ecam_unmapped,
            prod_hwm
        );

        // Host Oracle #23: Phase 3 Live PCIe NVMe Anti-Brick 4-Partition GPT LbaWall + Asymmetric DMAR1 SLPT + AEAD CoW!
        let nvme23_res = qmp_oracle::run_prod_phase3_nvme_oracle(
            lock,
            &out_dir,
            &prod_efi_out,
            &prod_map_out,
        );
        metrics.qemu_runs += 1;
        let prod_same_23 = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        let nvme23_ok = nvme23_res.is_ok() && prod_same_23;
        run_gated(&mut prod_gate, nvme23_ok)?;
        let nvme23 = nvme23_res.map_err(|e| format!("FAIL [Prod Phase 3 Host Oracle #23 NVMe]: {e}"))?;
        if !prod_same_23 {
            return Err("Prod Phase 3 Oracle #23 release image drift".into());
        }
        prod_oracle23_ok = nvme23.vtd_asym_slpt_ok && nvme23.inside_wall_changed;
        prod_oracle23_outside_exact = nvme23.outside_wall_bit_exact;
        prod_oracle23_zero_clear = nvme23.zero_cleartext_on_disk;
        println!(
            "PASS [Host Oracle #23 — PROD Live PCIe NVMe Strictly Read-Only Pre-Login Probe] sha256={} TCG_CPL3(int80={}, pf={}) outside_wall_bit_exact=1 (sha256={}...) pre_login_0_writes_exact=1 (sha256={}...) disk_cleartext=0 PROD_KSTACK_HWM={}B <= 8600B.",
            prod_efi_hex,
            nvme23.r3_syscalls,
            nvme23.r3_pfs,
            &nvme23.outside_sha_hex[..16],
            &nvme23.inside_sha_after_hex[..16],
            nvme23.kstack_hwm
        );
        // Host Oracle #24: Phase 4 Bare-Metal `Boot A` Windows-Only 3-Partition SSD Read-Only Oracle!
        let nvme24_res = qmp_oracle::run_prod_phase4_nvme_novault_oracle(
            lock,
            &out_dir,
            &prod_efi_out,
        );
        metrics.qemu_runs += 1;
        let prod_same_24 = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        let nvme24_ok = nvme24_res.is_ok() && prod_same_24;
        run_gated(&mut prod_gate, nvme24_ok)?;
        let nvme24 = nvme24_res.map_err(|e| format!("FAIL [Prod Phase 4 Host Oracle #24 Windows-Only RO NVMe]: {e}"))?;
        if !prod_same_24 {
            return Err("Prod Phase 4 Oracle #24 release image drift".into());
        }
        prod_oracle23_ok = prod_oracle23_ok && nvme24.disk_100pct_bit_exact;
        prod_oracle23_outside_exact = prod_oracle23_outside_exact && nvme24.disk_100pct_bit_exact;
        println!(
            "PASS [Host Oracle #24 — PROD Windows-Only SSD Read-Only Boot A] sha256={} TCG_CPL3(int80={}, pf={}) disk_32MiB_bit_exact=1 (sha256={}...) writes=0 unsafe_shdn=0 PROD_KSTACK_HWM={}B <= 8600B.",
            prod_efi_hex,
            nvme24.r3_syscalls,
            nvme24.r3_pfs,
            &nvme24.disk_sha_hex[..16],
            nvme24.kstack_hwm
        );
        // Host Oracle #25: Phase 5 Adversarial Multi-Bus PCIe Quarantine (`pci_seal_v2`) + Live `sys_theorem_v2`!
        let adv25_res = qmp_oracle::run_prod_phase5_adv_oracle(
            lock,
            &out_dir,
            &prod_efi_out,
        );
        metrics.qemu_runs += 1;
        let prod_same_25 = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        let adv25_ok = adv25_res.is_ok() && prod_same_25;
        run_gated(&mut prod_gate, adv25_ok)?;
        let adv25 = adv25_res.map_err(|e| format!("FAIL [Prod Phase 5 Host Oracle #25 Adv PCIe + SysTheorem]: {e}"))?;
        if !prod_same_25 {
            return Err("Prod Phase 5 Oracle #25 release image drift".into());
        }
        prod_oracle22_ok = prod_oracle22_ok && adv25.all_adv_bme_zero && adv25.gdt_sro_hw_ok;
        println!(
            "PASS [Host Oracle #25 — PROD Phase 5 Adv PCIe DMA Quarantine + SysTheoremV2] sha256={} TCG_CPL3(int80={}, pf={}) e1000e({:#06x})/xhci({:#06x})/virtio-rng({:#06x}) ALL BME=0 INTx=1 MSI/MSIX_off={} GDT_SRO=1 PROD_KSTACK_HWM={}B <= 8600B.",
            prod_efi_hex,
            adv25.r3_syscalls,
            adv25.r3_pfs,
            adv25.nic_vid,
            adv25.xhci_vid,
            adv25.rng_vid,
            adv25.msi_caps_audited,
            adv25.kstack_hwm
        );
        // Host Oracle #26: Phase 6 Live Interactive Production Session (`session_v2` + PS/2 Auth + Live `Super+L` + Clean Reboot)!
        let sess26_res = qmp_oracle::run_prod_phase6_interactive_oracle(
            lock,
            &out_dir,
            &prod_efi_out,
        );
        metrics.qemu_runs += 1;
        let prod_same_26 = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        let sess26_ok = sess26_res.is_ok() && prod_same_26;
        run_gated(&mut prod_gate, sess26_ok)?;
        let sess26 = sess26_res.map_err(|e| format!("FAIL [Prod Phase 6 Host Oracle #26 Interactive Session]: {e}"))?;
        if !prod_same_26 {
            return Err("Prod Phase 6 Oracle #26 release image drift".into());
        }
        prod_oracle22_ok = prod_oracle22_ok && sess26.hw_seals_ok && sess26.pixel_checkpoints == 6;
        println!(
            "PASS [Host Oracle #26 — PROD Phase 6 Live Interactive Session] sha256={} TCG_CPL3(int80={}, pf={}) ps2_keys={} gop_checkpoints={}/6 boot_kstack={}B session_kstack={}B <= 8600B.",
            prod_efi_hex,
            sess26.r3_syscalls,
            sess26.r3_pfs,
            sess26.keys_injected,
            sess26.pixel_checkpoints,
            sess26.kstack_hwm,
            sess26.session_kstack_hwm
        );
        // Host Oracle #27: Phase 19A.1 Torn-DIR Twin-Superblock Recovery + Dual-Corrupt Fail-Closed!
        let td27_res = qmp_oracle::run_prod_torn_dir_recovery_oracle(
            lock,
            &out_dir,
            &prod_efi_out,
        );
        metrics.qemu_runs += 3;
        let prod_same_27 = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        let td27_ok = td27_res.is_ok() && prod_same_27;
        run_gated(&mut prod_gate, td27_ok)?;
        let td27 = td27_res.map_err(|e| format!("FAIL [Prod Phase 19A.1 Host Oracle #27 Torn-DIR Recovery]: {e}"))?;
        if !prod_same_27 {
            return Err("Prod Phase 19A.1 Oracle #27 release image drift".into());
        }
        println!(
            "PASS [Host Oracle #27 — PROD Phase 19A.1 Torn-DIR Recovery] sha256={} fallback_ep={} next_commit_ep={} dual_corrupt_rejected={} r3_pfs={}.",
            prod_efi_hex,
            td27.recovery_epoch,
            td27.next_commit_epoch,
            td27.dual_corrupt_rejected,
            td27.r3_pfs_max
        );

        // Host Oracle #28: Phase 19B-5b Track D Dual-NVMe Air-Gap + Forged-Hint Fail-Closed!
        let d28_res = qmp_oracle::run_prod_dual_nvme_track_d_oracle(
            lock,
            &out_dir,
            &prod_efi_out,
        );
        metrics.qemu_runs += 2;
        let prod_same_28 = sha256_file_bytes(&prod_efi_out).map_err(|e| e.to_string())? == prod_efi_sha;
        let d28_ok = d28_res.is_ok() && prod_same_28;
        run_gated(&mut prod_gate, d28_ok)?;
        let d28 = d28_res.map_err(|e| format!("FAIL [Prod Phase 19B-5b Host Oracle #28 Dual-NVMe Track D]: {e}"))?;
        if !prod_same_28 {
            return Err("Prod Phase 19B-5b Oracle #28 release image drift".into());
        }
        println!(
            "PASS [Host Oracle #28 — PROD Track D Dual-NVMe Air-Gap] sha256={} win_exact={} vault_exact={} forged_hint_rej={}.",
            prod_efi_hex,
            d28.win_bit_exact,
            d28.vault_bit_exact,
            d28.forged_hint_rejected
        );
    } else {
        println!("=== [5/6] QEMU Host-Oracle Suite Skipped (--no-qemu) ===");
    }

    // -----------------------------------------------------------------------
    // [6/6] R11 Counts x Cost Table & Verus-Proved O(1) Release Gate
    // -----------------------------------------------------------------------
    println!("=== [6/6] R11 Counts x Cost & Verus-Proved O(1) Release Gate ===");
    let elapsed_ms = t_start.elapsed().as_millis() as u64;
    // Costs in hundredths of a millisecond per operation (floor estimate on host machine; baseline 1 for overhead)
    // card = [overhead=1, verus_exec, verus_cached, rustc_exec, rustc_cached, qemu_runs]
    // costs (hundredths of ms): [300_000 (3s floor), 800_000 (8s), 25_000 (0.25s), 300_000 (3s), 20_000 (0.2s), 1_000_000 (10s)]
    let card = vec![
        1u32,
        metrics.verus_executed,
        metrics.verus_cached,
        metrics.rustc_executed,
        metrics.rustc_cached,
        metrics.qemu_runs,
    ];
    let costs = vec![300_000u32, 800_000, 25_000, 300_000, 20_000, 1_000_000];
    println!(
        "  COUNTS: verus_exec={}, verus_hit={}, rustc_exec={}, rustc_hit={}, qemu_runs={}, verified_total={} (build={} + os={})",
        metrics.verus_executed,
        metrics.verus_cached,
        metrics.rustc_executed,
        metrics.rustc_cached,
        metrics.qemu_runs,
        metrics.build_verified_items + metrics.total_verified_items,
        metrics.build_verified_items,
        metrics.total_verified_items
    );
    enforce_cost("build", &card, &costs, 200, elapsed_ms)?;

    // Re-hash BOTH verify (`BOOTX64.EFI`) AND prod (`esp-prod/EFI/BOOT/BOOTX64.EFI`) right before
    // publish to prove zero TOCTOU drift across both binaries!
    let final_efi_key = digest_to_key(
        &sha256_file_bytes(&efi_out).map_err(|e| format!("final hash failed: {e}"))?,
    );
    let final_prod_key = digest_to_key(
        &sha256_file_bytes(&prod_efi_out).map_err(|e| format!("final prod hash failed: {e}"))?,
    );
    let required_extra = if run_qemu { 14 } else { 5 };
    let required_prod = if run_qemu { 13 } else { 6 };
    let extra_ok = supplemental.slot_count() == required_extra
        && can_publish(&source_gate, source_key, 1, &supplemental, final_efi_key, 1);
    let prod_ok = prod_gate.slot_count() == required_prod
        && can_publish(&source_gate, source_key, 1, &prod_gate, final_prod_key, 1);
    println!(
        "  Additional EFI checks={} (blocking={}); PROD EFI checks={} (blocking={})",
        supplemental.slot_count(),
        supplemental.blocking_count(),
        prod_gate.slot_count(),
        prod_gate.blocking_count()
    );
    let verify_release_ok = if run_qemu {
        image_gate.slot_count() == release_gate::ORACLE_SLOT_COUNT && can_publish_with_oracle(
            &source_gate,
            source_key,
            1,
            &image_gate,
            final_efi_key,
            1,
            &oracle_suite,
        )
    } else {
        can_publish(&source_gate, source_key, 1, &image_gate, final_efi_key, 1)
    };
    let fold_key64 = |k: Key| -> u64 {
        let v = k.0 ^ k.1.rotate_left(17) ^ k.2.rotate_left(33) ^ k.3.rotate_left(49);
        if v == 0 { 1 } else { v }
    };
    let v_k64 = fold_key64(final_efi_key);
    let p_k64 = fold_key64(final_prod_key);
    let dual_ok = if run_qemu {
        match DualReleaseGate::new(v_k64, p_k64) {
            Some(mut dg) => {
                dg.record_verify_evidence(v_k64, verify_release_ok && extra_ok, verify_asmref_ok);
                dg.record_prod_static_evidence(p_k64, prod_ok, prod_asmref_ok);
                dg.record_prod_oracle22(p_k64, prod_oracle22_ok);
                dg.record_prod_oracle23_nvme(
                    p_k64,
                    prod_oracle23_ok,
                    prod_oracle23_outside_exact,
                    prod_oracle23_zero_clear,
                );
                dg.can_publish_dual()
            }
            None => false,
        }
    } else {
        v_k64 != p_k64 && verify_asmref_ok && prod_asmref_ok
    };
    let gate_ok = extra_ok && prod_ok && verify_release_ok && dual_ok;
    let publish_status = if !gate_ok {
        "BLOCKED"
    } else if !run_qemu {
        "NOT_ELIGIBLE (--no-qemu; QEMU host oracle suite skipped)"
    } else {
        "PERMITTED"
    };
    println!(
        "  RELEASE GATE (Verus O(1) can_publish + DualReleaseGate::can_publish_dual={dual_ok}): source_slots={} (blocking={}), image_slots={} (blocking={}) -> PUBLISH={}",
        source_gate.slot_count(),
        source_gate.blocking_count(),
        image_gate.slot_count(),
        image_gate.blocking_count(),
        publish_status
    );
    if !gate_ok {
        return Err("FAIL: Verus release_gate::can_publish BLOCKED publication!".into());
    }
    Ok(())
}

fn run_blockc(lock: &ToolLock, root: &Path, args: &[String]) -> Result<(), String> {
    let allow_cache = env::var_os("CREATEOS_FRESH_BUILD").is_none();
    run_blockc_inner(lock, root, args, true, allow_cache, Some(DEFAULT_V1_THREADS))?;
    let dir_errs = lock.verify_dirs_clean();
    if !dir_errs.is_empty() {
        return Err(format!("FAIL Gate 1 exit directory audit:\n{}", dir_errs.join("\n")));
    }
    Ok(())
}

fn run_blockc_inner(
    lock: &ToolLock,
    root: &Path,
    args: &[String],
    run_gate1: bool,
    allow_cache: bool,
    v1_threads: Option<usize>,
) -> Result<(), String> {
    if run_gate1 {
        let lock_errs = lock.check_all();
        if !lock_errs.is_empty() {
            return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
        }
    }

    for (cname, fname) in [
        ("cap_pt", "cap_pt.rs"),
        ("sha256", "sha256.rs"),
        ("block_ir", "block_ir.rs"),
        ("block_ir_v1", "block_ir_v1.rs"),
        ("block_ir_v2", "block_ir_v2.rs"),
        ("block_ir_v3", "block_ir_v3.rs"),
        ("block_emit_v3_isa", "block_emit_v3_isa.rs"),
        ("block_emit_v3_ops", "block_emit_v3_ops.rs"),
        ("block_emit_v3_ctrl", "block_emit_v3_ctrl.rs"),
        ("block_emit_v3_sem", "block_emit_v3_sem.rs"),
        ("block_emit_v2_isa", "block_emit_v2_isa.rs"),
        ("block_emit_v2_ops", "block_emit_v2_ops.rs"),
        ("validator", "validator.rs"),
        ("validator_v2", "validator_v2.rs"),
        ("block_emit", "block_emit.rs"),
        ("beat_pub", "beat_pub.rs"),
        ("block_rewrite_v1", "block_rewrite_v1.rs"),
        ("block_algebra_v1", "block_algebra_v1.rs"),
        ("block_emit_v1", "block_emit_v1.rs"),
        ("block_q16_v2", "block_q16_v2.rs"),
        ("block_rewrite_v2", "block_rewrite_v2.rs"),
        ("system_isolation_v1", "system_isolation_v1.rs"),
        ("beat_pub_v2_geom", "beat_pub_v2_geom.rs"),
        ("beat_pub_v2", "beat_pub_v2.rs"),
        ("v1l_cache_audit_v2", "v1l_cache_audit_v2.rs"),
        ("system_isolation_v2", "system_isolation_v2.rs"),
    ] {
        let p = root.join("verified").join(fname);
        let (v, asm_n) = scan_verified_crate_trust(cname, &p, true)?;
        if !v.is_empty() || asm_n > 0 {
            return Err(format!("FAIL Gate 2 trust on verified/{fname}: {v:?} asm={asm_n}"));
        }
        let g8 = scan_gate8_totality_file(&p)?;
        if !g8.is_empty() {
            return Err(format!("FAIL Gate 8 totality on verified/{fname}:\n{}", g8.join("\n")));
        }
    }

    let out_dir = root.join("out");
    let cache_dir = out_dir.join("ecs-cache");
    let host_ver_dir = out_dir.join("host-verified");
    let blockc_out_dir = out_dir.join("blockc");
    fs::create_dir_all(&host_ver_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&blockc_out_dir).map_err(|e| e.to_string())?;

    println!("=== [blockc] Proving & Compiling Host-ABI Verified Crates (cap_pt, sha256, block_ir, block_ir_v1, block_ir_v2, block_emit_v2_isa, block_emit_v2_ops, block_ir_v3, block_emit_v3_isa, block_emit_v3_ops, block_emit_v3_ctrl, block_emit_v3_sem, validator, validator_v2, block_emit, beat_pub, block_rewrite_v1, block_algebra_v1, block_emit_v1, block_q16_v2, block_rewrite_v2, system_isolation_v1, beat_pub_v2_geom, beat_pub_v2, v1l_cache_audit_v2, system_isolation_v2) ===");
    let t_host = Instant::now();
    let specs: [(&str, usize, &[&str]); 26] = [
        ("cap_pt", floor("cap_pt")?, &[]),
        ("sha256", floor("sha256")?, &[]),
        ("block_ir", floor("block_ir")?, &[]),
        ("block_ir_v1", floor("block_ir_v1")?, &[]),
        ("block_ir_v2", floor("block_ir_v2")?, &["block_ir_v1"]),
        ("validator", floor("validator")?, &["sha256"]),
        ("validator_v2", floor("validator_v2")?, VALIDATOR_V2_DEPS),
        ("block_ir_v3", floor("block_ir_v3")?, &["block_ir_v1"]),
        ("block_emit_v3_isa", floor("block_emit_v3_isa")?, ISA_V3_DEPS),
        ("block_emit_v3_ops", floor("block_emit_v3_ops")?, OPS_V3_DEPS),
        ("block_emit_v3_ctrl", floor("block_emit_v3_ctrl")?, CTRL_V3_DEPS),
        ("block_emit_v3_sem", floor("block_emit_v3_sem")?, SEM_V3_DEPS),
        ("block_emit", floor("block_emit")?, &["block_ir", "validator"]),
        ("beat_pub", floor("beat_pub")?, &["cap_pt"]),
        ("block_rewrite_v1", floor("block_rewrite_v1")?, &["block_ir_v1"]),
        ("block_algebra_v1", floor("block_algebra_v1")?, &["block_ir_v1"]),
        ("block_emit_v1", floor("block_emit_v1")?, &["block_ir_v1", "sha256", "validator"]),
        ("block_emit_v2_isa", floor("block_emit_v2_isa")?, ISA_V2_DEPS),
        ("block_emit_v2_ops", floor("block_emit_v2_ops")?, OPS_V2_DEPS),
        ("block_q16_v2", floor("block_q16_v2")?, &["block_ir_v1"]),
        ("block_rewrite_v2", floor("block_rewrite_v2")?, RW2_DEPS),
        ("system_isolation_v1", floor("system_isolation_v1")?, SYS_V1_DEPS),
        ("beat_pub_v2_geom", floor("beat_pub_v2_geom")?, GEOM_V2_DEPS),
        ("beat_pub_v2", floor("beat_pub_v2")?, PUB_V2_DEPS),
        ("v1l_cache_audit_v2", floor("v1l_cache_audit_v2")?, CACHE_V2_DEPS),
        ("system_isolation_v2", floor("system_isolation_v2")?, SYS_V2_DEPS),
    ];
    for (cname, min_v, deps) in specs {
        let src_path = root.join("verified").join(format!("{cname}.rs"));
        let imports: Vec<(String, PathBuf, Option<PathBuf>)> = deps
            .iter()
            .map(|d| {
                (
                    (*d).to_string(),
                    host_ver_dir.join(format!("{d}.vir")),
                    Some(host_ver_dir.join(format!("lib{d}.rlib"))),
                )
            })
            .collect();
        let vr = prove_verus_crate_ex(
            lock,
            "host",
            cname,
            &src_path,
            &host_ver_dir,
            &cache_dir,
            &imports,
            true,
            true,
            min_v,
            Duration::from_secs(120),
            allow_cache,
            true,
            if matches!(cname, "block_ir_v1" | "block_emit_v1" | "block_rewrite_v1" | "block_algebra_v1" | "system_isolation_v1" | "block_ir_v2" | "block_emit_v2_isa" | "block_emit_v2_ops" | "block_ir_v3" | "block_emit_v3_isa" | "block_emit_v3_ops" | "block_emit_v3_ctrl" | "block_emit_v3_sem" | "block_q16_v2" | "block_rewrite_v2" | "beat_pub_v2_geom" | "beat_pub_v2" | "validator_v2" | "v1l_cache_audit_v2" | "system_isolation_v2") { v1_threads
        } else { None },
        )?;
        let tag = if vr.cache_hit { "CACHE HIT"
    } else { "VERIFIED" };
        println!(
            "  [host/{cname}] [{tag}] {} verified, {} errors ({}ms)",
            vr.verified_count, vr.error_count, vr.elapsed_ms
        );
        if !vr.ok {
            return Err(format!("FAIL Verus host/{cname}:\n{}", vr.log));
        }
    }
    let host_verus_ms = t_host.elapsed().as_millis();

    let blockc_src = root.join("blockc").join("src").join("main.rs");
    let test_v3 = args == ["test-v3"];
    let blockc_exe = blockc_out_dir.join(if test_v3 { "stage14-tests.exe"
} else { "blockc.exe" });
    // Cache the host binary with the existing checked depfile and output digest
    // machinery. The tests and the independent seed proofs always run live.
    let t_rustc = Instant::now();
    let mut flags: Vec<String> = ["--edition", "2021", "-C", "overflow-checks=on",
        "-C", "opt-level=2", "-D", "warnings"].into_iter().map(String::from).collect();
    let mut inputs = Vec::new();
    collect_rs_recursive(&root.join("blockc/src"), &mut inputs)?;
    collect_rs_recursive(&root.join("kernel/core/src/blang_v3_front"), &mut inputs)?;
    inputs.push(root.join("kernel/core/src/beat_v1l/soldier_data.rs"));
    inputs.retain(|p| *p != blockc_src);
    for entry in fs::read_dir(root.join("blockc/examples")).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        if path.extension().is_some_and(|ext| ext == "block") { inputs.push(path); }
    }
    inputs.sort();
    for (name, _, _) in specs {
        // Prove these for the host ABI, but blockc never imports them. Keep
        // edits to proof-only crates out of its rustc depfile and binary key.
        if matches!(name, "system_isolation_v1" | "beat_pub_v2_geom" | "beat_pub_v2" | "v1l_cache_audit_v2" | "system_isolation_v2") {
            continue;
        }
        let lib = host_ver_dir.join(format!("lib{name}.rlib"));
        flags.extend(["--extern".into(), format!("{name}={}", lib.display())]);
        inputs.push(lib);
    }
    for dir in [&host_ver_dir, &lock.verus_host_dir] {
        flags.extend(["-L".into(), format!("dependency={}", dir.display())]);
    }
    inputs.extend(lock.verus_host_files.values().filter(|f| {
        f.path.extension().is_some_and(|e| e == "rlib" || e == "dll" || e == "rmeta")
    }).map(|f| f.path.clone()));
    if allow_cache && !test_v3 {
        let run = compile_rustc_with_depfile(lock, root, "host-blockc", &blockc_src, &inputs,
            &flags, &[("blockc.exe".into(), blockc_exe.clone())], &blockc_out_dir.join("blockc.d"),
            &cache_dir, Duration::from_secs(120))?;
        if !run.ok {return Err(format!("blockc rustc failed: {:?}\n{}", run.undeclared_reads, run.log));}
        println!("  [blockc] rustc {}", if run.cache_hit {"CACHE HIT"
    } else {"compiled"});} else {
        let mut args = vec!["--sysroot".into(), lock.sysroot_dir.to_string_lossy().into_owned()];
        if test_v3 { args.push("--test".into()); }
        args.extend(flags);
        args.extend([blockc_src.to_string_lossy().into_owned(), "-o".into(), blockc_exe.to_string_lossy().into_owned()]);
        let run = crate::runner::run_command_with_timeout(&lock.rustc_exe()?.path, &args, None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)], Duration::from_secs(120))?;
        if run.timed_out || run.exit_code != Some(0) { return Err(format!("blockc rustc failed: {}",run.stderr)); }
    }
    let rustc_ms = t_rustc.elapsed().as_millis();
    println!("  [blockc] {} ({rustc_ms}ms)", blockc_exe.display());

    let t_run = Instant::now();
    let mut run_cmd = std::process::Command::new(&blockc_exe);
    run_cmd.env("CREATEOS_OBJDUMP", &lock.objdump_exe()?.path);
    if test_v3 {
        run_cmd.args(["--nocapture", "--test-threads=1"]);
    } else {
        run_cmd.args(args);
    }
    let run_status = run_cmd
        .status()
        .map_err(|e| format!("failed to run {}: {e}", blockc_exe.display()))?;
    let run_ms = t_run.elapsed().as_millis();
    println!(
        "  [blockc timing] host_verus={}ms rustc={}ms run={}ms",
        host_verus_ms, rustc_ms, run_ms
    );
    if !run_status.success() {
        return Err(format!("blockc exited with status {run_status}"));
    }
    Ok(())
}

fn run_seed_check(lock: &ToolLock, root: &Path, args: &[String]) -> Result<(), String> {
    run_seed_check_inner(lock, root, args, true, Some(DEFAULT_V1_THREADS), None)?;
    let dir_errs = lock.verify_dirs_clean();
    if !dir_errs.is_empty() {
        return Err(format!("FAIL Gate 1 exit directory audit:\n{}", dir_errs.join("\n")));
    }
    Ok(())
}

fn run_seed_check_inner(
    lock: &ToolLock,
    root: &Path,
    args: &[String],
    run_gate1: bool,
    v1_threads: Option<usize>,
    pinned: Option<&Path>,
) -> Result<(), String> {
    if run_gate1 {
        let lock_errs = lock.check_all();
        if !lock_errs.is_empty() {
            return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
        }
    }
    let crate_name = args
        .first()
        .map(|s| s.as_str())
        .ok_or("seed-check requires <crate> (e.g. block_emit)")?;
    let mut seeds: Vec<u32> = vec![0, 1, 2, 3, 4];
    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--seeds" => {
                let raw = args.get(i + 1).ok_or("missing --seeds value")?;
                seeds = raw
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(|s| s.parse::<u32>().map_err(|_| format!("invalid seed `{s}`")))
                    .collect::<Result<Vec<_>, _>>()?;
                if seeds.is_empty() {
                    return Err("--seeds must list at least one seed".into());
                }
                i += 2;
            }
            other => return Err(format!("unknown seed-check arg: {other}")),
        }
    }

    let mut seen_seeds = BTreeSet::new();
    for &s in &seeds {
        if !seen_seeds.insert(s) {
            return Err(format!("duplicate seed `{s}` in --seeds"));
        }
    }

    let (rs_path, deps, min_v): (PathBuf, &[&str], usize) = match crate_name {
        "build/release_gate" => (root.join("build/verified/release_gate.rs"), &[], floor("build/release_gate")?),
        "build/release_gate_v2" => (root.join("build/verified/release_gate_v2.rs"), &[], floor("build/release_gate_v2")?),
        "block_ir" => (root.join("verified").join("block_ir.rs"), &[], floor("block_ir")?),
        "block_ir_v1" => (root.join("verified").join("block_ir_v1.rs"), &[], floor("block_ir_v1")?),
        "validator_v2" => (root.join("verified/validator_v2.rs"), VALIDATOR_V2_DEPS, floor("validator_v2")?),
        "validator" => (root.join("verified").join("validator.rs"), &["sha256"], floor("validator")?),
        "block_emit" => (
            root.join("verified").join("block_emit.rs"),
            &["block_ir", "validator"],
            floor("block_emit")?,
        ),
        "beat_pub" => (
            root.join("verified").join("beat_pub.rs"),
            &["cap_pt"],
            floor("beat_pub")?,
        ),
        "block_rewrite_v1" => (root.join("verified").join("block_rewrite_v1.rs"), &["block_ir_v1"], floor("block_rewrite_v1")?),
        "block_algebra_v1" => (root.join("verified").join("block_algebra_v1.rs"), &["block_ir_v1"], floor("block_algebra_v1")?),
        "block_emit_v1" => (
            root.join("verified").join("block_emit_v1.rs"),
            &["block_ir_v1", "sha256", "validator"],
            floor("block_emit_v1")?,
        ),
        "block_emit_v2_isa" => (root.join("verified/block_emit_v2_isa.rs"), ISA_V2_DEPS, floor("block_emit_v2_isa")?),
        "block_emit_v2_ops" => (root.join("verified/block_emit_v2_ops.rs"), OPS_V2_DEPS, floor("block_emit_v2_ops")?),
        "block_ir_v2" => (root.join("verified/block_ir_v2.rs"), &["block_ir_v1"], floor("block_ir_v2")?),
        "block_ir_v3" => (root.join("verified/block_ir_v3.rs"), &["block_ir_v1"], floor("block_ir_v3")?),
        "block_emit_v3_isa" => (root.join("verified/block_emit_v3_isa.rs"), ISA_V3_DEPS, floor("block_emit_v3_isa")?),
        "block_emit_v3_ops" => (root.join("verified/block_emit_v3_ops.rs"), OPS_V3_DEPS, floor("block_emit_v3_ops")?),
        "block_emit_v3_ctrl" => (root.join("verified/block_emit_v3_ctrl.rs"), CTRL_V3_DEPS, floor("block_emit_v3_ctrl")?),
        "block_emit_v3_sem" => (root.join("verified/block_emit_v3_sem.rs"), SEM_V3_DEPS, floor("block_emit_v3_sem")?),
        "block_q16_v2" => (root.join("verified/block_q16_v2.rs"), &["block_ir_v1"], floor("block_q16_v2")?),
        "block_rewrite_v2" => (root.join("verified/block_rewrite_v2.rs"), RW2_DEPS, floor("block_rewrite_v2")?),
        "beat_pub_v2_geom" => (root.join("verified/beat_pub_v2_geom.rs"), GEOM_V2_DEPS, floor("beat_pub_v2_geom")?),
        "huge_pool" => (root.join("verified/huge_pool.rs"), &[], floor("huge_pool")?),
        "sha256_stream" => (root.join("verified/sha256_stream.rs"), &["sha256"], floor("sha256_stream")?),
        "airlock_pack" => (root.join("verified/airlock_pack.rs"), &["sha256","sha256_stream","huge_pool"], floor("airlock_pack")?),
        "nvme_ro" => (root.join("verified/nvme_ro.rs"), &["huge_pool"], floor("nvme_ro")?),
        "vtd_nvme" => (root.join("verified/vtd_nvme.rs"), &["vtd", "huge_pool"], floor("vtd_nvme")?),
        "term_grid" => (root.join("verified/term_grid.rs"), &[], floor("term_grid")?),
        "kbd_ps2" => (root.join("verified/kbd_ps2.rs"), &[], floor("kbd_ps2")?),
        "term_dirty" => (root.join("verified/term_dirty.rs"), &["term_grid"], floor("term_dirty")?),
        "term_fb" => (root.join("verified/term_fb.rs"), &["term_grid", "term_dirty"], floor("term_fb")?),
        "cfnt_cov" => (root.join("verified/cfnt_cov.rs"), &[], floor("cfnt_cov")?),
        "ui_view_proj" => (root.join("verified/ui_view_proj.rs"), &[], floor("ui_view_proj")?),
        "aux_ps2" => (root.join("verified/aux_ps2.rs"), &[], floor("aux_ps2")?),
        "auth_fsm" => (root.join("verified/auth_fsm.rs"), &[], floor("auth_fsm")?),
        "membrane_cap" => (root.join("verified/membrane_cap.rs"), &[], floor("membrane_cap")?),
        "noninterference_lock" => (root.join("verified/noninterference_lock.rs"), &[], floor("noninterference_lock")?),
        "shadow_fb" => (root.join("verified/shadow_fb.rs"), &[], floor("shadow_fb")?),
        "nuc_policy_v2" => (root.join("verified/nuc_policy_v2.rs"), &[], floor("nuc_policy_v2")?),
        "nuc_cspace_v2" => (root.join("verified/nuc_cspace_v2.rs"), &["nuc_policy_v2"], floor("nuc_cspace_v2")?),
        "nuc_vspace_v2" => (root.join("verified/nuc_vspace_v2.rs"), &["nuc_policy_v2", "nuc_cspace_v2"], floor("nuc_vspace_v2")?),
        "nuc_ipc_sched_v2" => (root.join("verified/nuc_ipc_sched_v2.rs"), &["nuc_policy_v2", "nuc_cspace_v2"], floor("nuc_ipc_sched_v2")?),
        "nuc_init_v2" => (root.join("verified/nuc_init_v2.rs"), &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2"], floor("nuc_init_v2")?),
        "nuc_syscall_v2" => (root.join("verified/nuc_syscall_v2.rs"), &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2"], floor("nuc_syscall_v2")?),
        "nuc_if_v2" => (root.join("verified/nuc_if_v2.rs"), &["nuc_policy_v2", "nuc_cspace_v2", "nuc_vspace_v2", "nuc_ipc_sched_v2", "nuc_init_v2", "nuc_syscall_v2"], floor("nuc_if_v2")?),
        "aead_chacha20" => (root.join("verified/aead_chacha20.rs"), &[], floor("aead_chacha20")?),
        "argon2id_mem" => (root.join("verified/argon2id_mem.rs"), &[], floor("argon2id_mem")?),
        "tpm2_aem" => (root.join("verified/tpm2_aem.rs"), &[], floor("tpm2_aem")?),
        "lba_wall" => (root.join("verified/lba_wall.rs"), &[], floor("lba_wall")?),
        "vault_fs_v5" => (root.join("verified/vault_fs_v5.rs"), &[], floor("vault_fs_v5")?),
        "vtd_nvme_rw" => (root.join("verified/vtd_nvme_rw.rs"), &["vtd", "huge_pool"], floor("vtd_nvme_rw")?),
        "nvme_rw_walled" => (root.join("verified/nvme_rw_walled.rs"), &["lba_wall", "vtd_nvme_rw", "aead_chacha20", "sha256"], floor("nvme_rw_walled")?),
        "prod_display_v2" => (root.join("verified/prod_display_v2.rs"), &["nuc_policy_v2"], floor("prod_display_v2")?),
        "boot_parse_v2" => (root.join("verified/boot_parse_v2.rs"), &[], floor("boot_parse_v2")?),
        "pci_seal_v2" => (root.join("verified/pci_seal_v2.rs"), &[], floor("pci_seal_v2")?),
        "hw_seal_v2" => (root.join("verified/hw_seal_v2.rs"), &[], floor("hw_seal_v2")?),
        "sys_theorem_v2" => (root.join("verified/sys_theorem_v2.rs"), SYS_THM_V2_DEPS, floor("sys_theorem_v2")?),
        "session_v2" => (root.join("verified/session_v2.rs"), SESSION_V2_DEPS, floor("session_v2")?),
        "app_foundation_v1" => (root.join("verified/app_foundation_v1.rs"), &[], floor("app_foundation_v1")?),
        "app_edit_v1" => (root.join("verified/app_edit_v1.rs"), &["app_foundation_v1"], floor("app_edit_v1")?),
        "beat_pub_v2" => (root.join("verified/beat_pub_v2.rs"), PUB_V2_DEPS, floor("beat_pub_v2")?),
        "v1l_cache_audit_v2" => (root.join("verified/v1l_cache_audit_v2.rs"), CACHE_V2_DEPS, floor("v1l_cache_audit_v2")?),
        "system_isolation_v2" => (root.join("verified/system_isolation_v2.rs"), SYS_V2_DEPS, floor("system_isolation_v2")?),
        "system_isolation_v1" => (
            root.join("verified/system_isolation_v1.rs"), SYS_V1_DEPS, floor("system_isolation_v1")?,
        ),
        "system_isolation" => (
            root.join("verified").join("system_isolation.rs"),
            &["cap_pt", "sha256", "validator", "sched", "sys_gov", "block_ir", "block_emit"],
            floor("system_isolation")?,
        ),
        other => {
            return Err(format!(
                "seed-check unsupported crate `{other}` (supported: kbd_ps2, aux_ps2, term_grid, term_dirty, term_fb, cfnt_cov, ui_view_proj, airlock_pack, vtd_nvme, nvme_ro, sha256_stream, huge_pool, build/release_gate, block_ir, block_ir_v1, block_ir_v2, block_emit_v2_isa, block_emit_v2_ops, block_ir_v3, block_emit_v3_isa, block_emit_v3_ops, block_emit_v3_ctrl, block_emit_v3_sem, validator, validator_v2, block_emit, beat_pub, block_rewrite_v1, block_algebra_v1, block_emit_v1, system_isolation, system_isolation_v1, block_q16_v2, block_rewrite_v2, beat_pub_v2_geom, beat_pub_v2, v1l_cache_audit_v2, system_isolation_v2)"
            ))
        }
    };

    let os_ver_out = pinned.map(Path::to_path_buf).unwrap_or_else(||root.join("out").join("verified"));
    // Match Gate 2's vstd build (the release engine uses std::vec).
    let (tools, mode) = if matches!(crate_name, "build/release_gate" | "build/release_gate_v2") {
        (&lock.verus_host_files, "host")
    } else {
        (&lock.verus_core_files, "core")
    };
    let verus_exe = tools
        .get("verus.exe")
        .ok_or_else(|| format!("tools.lock missing verus_{mode}/verus.exe"))?
        .path
        .clone();
    let z3_exe = tools
        .get("z3.exe")
        .ok_or_else(|| format!("tools.lock missing verus_{mode}/z3.exe"))?
        .path
        .clone();

    for d in deps {
        let vir = os_ver_out.join(format!("{d}.vir"));
        let rlib = os_ver_out.join(format!("lib{d}.rlib"));
        if !vir.exists() || !rlib.exists() {
            return Err(format!(
                "missing dependency artifact for `{d}` in {} — run `prove` first",
                os_ver_out.display()
            ));
        }
    }

    const SEED_TIMEOUT: Duration = Duration::from_secs(120);
    const MAX_PARALLEL_SEEDS: usize = 8;
    let seed_root = root.join("out").join("seed-check").join(crate_name);
    fs::create_dir_all(&seed_root).map_err(|e| format!("failed creating {}: {e}", seed_root.display()))?;

    let mut tasks: Vec<(Vec<String>, Option<PathBuf>)> = Vec::with_capacity(seeds.len());
    for &seed in &seeds {
        let mut cmd_args: Vec<String> = vec![
            "--sysroot".into(),
            lock.sysroot_dir.to_string_lossy().into_owned(),
            rs_path.to_string_lossy().into_owned(),
            "--crate-name".into(),
            crate_name.strip_prefix("build/").unwrap_or(crate_name).into(),
            "--crate-type".into(),
            "lib".into(),
            "--triggers-mode".into(),
            "silent".into(),
        ];
        for d in deps {
            cmd_args.push("--import".into());
            cmd_args.push(format!("{d}={}", os_ver_out.join(format!("{d}.vir")).display()));
            cmd_args.push("--extern".into());
            cmd_args.push(format!("{d}={}", os_ver_out.join(format!("lib{d}.rlib")).display()));
        }
        if !deps.is_empty() {
            cmd_args.push("-L".into());
            cmd_args.push(format!("dependency={}", os_ver_out.display()));
        }
        cmd_args.push("--smt-option".into());
        cmd_args.push(format!("smt.random_seed={seed}"));
        if matches!(crate_name, "block_ir_v1" | "block_emit_v1" | "block_rewrite_v1" | "block_algebra_v1" | "system_isolation_v1" | "block_ir_v2" | "block_emit_v2_isa" | "block_emit_v2_ops" | "block_ir_v3" | "block_emit_v3_isa" | "block_emit_v3_ops" | "block_emit_v3_ctrl" | "block_emit_v3_sem" | "block_q16_v2" | "block_rewrite_v2" | "beat_pub_v2_geom" | "beat_pub_v2" | "validator_v2" | "v1l_cache_audit_v2" | "system_isolation_v2") {
            if let Some(nt) = v1_threads {
                cmd_args.push("--num-threads".into());
                cmd_args.push(nt.to_string());
            }
        }

        let cwd = seed_root.join(format!("seed-{seed}"));
        fs::create_dir_all(&cwd).map_err(|e| format!("failed creating {}: {e}", cwd.display()))?;
        tasks.push((cmd_args, Some(cwd)));
    }
    let envs = vec![
        ("RUSTUP_TOOLCHAIN".to_string(), lock.toolchain_name.clone()),
        ("VERUS_Z3_PATH".to_string(), z3_exe.to_string_lossy().into_owned()),
    ];

    println!(
        "=== [seed-check] {crate_name} across Z3 seeds {seeds:?} (min_verified={min_v}, max_parallel={MAX_PARALLEL_SEEDS}, timeout=120s) ==="
    );
    let t_batch = Instant::now();
    let (outputs, peak_parallel) =
        run_parallel_batch(&verus_exe, &tasks, &envs, SEED_TIMEOUT, MAX_PARALLEL_SEEDS)?;
    let batch_wall_ms = t_batch.elapsed().as_millis();
    let mut sum_seed_ms: u64 = 0;
    let mut first_err: Option<String> = None;

    for (&seed, out) in seeds.iter().zip(outputs.iter()) {
        sum_seed_ms = sum_seed_ms.saturating_add(out.elapsed_ms);
        let combined = format!("{}\n{}", out.stdout, out.stderr);
        if out.timed_out {
            println!("  [seed={seed}] FAIL — TIMEOUT ({}ms)", out.elapsed_ms);
            if first_err.is_none() {
                first_err = Some(format!("FAIL seed-check {crate_name} on seed={seed}: TIMEOUT ({}ms)", out.elapsed_ms));
            }
            continue;
        }
        let counts = crate::runner::parse_verus_counts(&combined);
        let ok = out.exit_code == Some(0) && matches!(counts, Some((v, e)) if e == 0 && v >= min_v);
        match counts {
            Some((v, e)) => println!(
                "  [seed={seed}] {} — {v} verified, {e} errors ({}ms)",
                if ok { "PASS"
            } else { "FAIL" },
                out.elapsed_ms
            ),
            None => println!(
                "  [seed={seed}] FAIL — unparseable Verus output ({}ms)",
                out.elapsed_ms
            ),
        }
        if !ok && first_err.is_none() {
            first_err = Some(format!("FAIL seed-check {crate_name} on seed={seed}:\n{combined}"));
        }
    }
    println!(
        "  [seed-check summary] verus_launches={} peak_parallel={} batch_wall_ms={} sum_of_seed_ms={}",
        seeds.len(),
        peak_parallel,
        batch_wall_ms,
        sum_seed_ms
    );
    if let Some(err) = first_err {
        return Err(err);
    }
    println!("PASS: {crate_name} verified cleanly across all requested Z3 seeds.");
    Ok(())
}

const CONSOLE_RUNS: [(qmp_oracle::ConsoleMode, &str); 2] = [
    (qmp_oracle::ConsoleMode::Standard, "qemu-console"),
    (qmp_oracle::ConsoleMode::Wide, "qemu-console-1920x1200"),
];

fn run_verify_step(lock: &ToolLock, root: &Path, args: &[String]) -> Result<(), String> {
    let crate_name = args
        .first()
        .map(|s| s.as_str())
        .ok_or("verify-step requires <crate> (e.g. block_ir_v1)")?;
    // Pass freshness explicitly to production lanes (NEVER process-wide env var) so self-test
    // fixture cache-hit checks in Suites 5 & 6 still work cleanly under `--fresh` (Fable Bug 2).
    let allow_cache = !args.iter().skip(1).any(|a| a == "--fresh")
        && env::var_os("CREATEOS_FRESH_BUILD").is_none();
    let mut v1_threads: usize = DEFAULT_V1_THREADS;
    // The emitter has multiple large independent proof modules per seed.
    let mut seed_threads = Some(if crate_name == "block_emit_v1" { 4
} else { DEFAULT_SEED_THREADS });
    let mut ai = 1usize;
    while ai < args.len() {
        match args[ai].as_str() {
            "--fresh" => ai += 1,
            "--v1-threads" => {
                let raw = args.get(ai + 1).ok_or("missing --v1-threads value")?;
                v1_threads = raw.parse().map_err(|_| format!("invalid --v1-threads `{raw}`"))?;
                if v1_threads == 0 || v1_threads > 8 {
                    return Err("--v1-threads must be in 1..=8".into());
                }
                ai += 2;
            }
            "--seed-threads" => {
                let raw = args.get(ai + 1).ok_or("missing --seed-threads value")?;
                let st: usize = raw.parse().map_err(|_| format!("invalid --seed-threads `{raw}`"))?;
                if st == 0 || st > 8 {
                    return Err("--seed-threads must be in 1..=8".into());
                }
                seed_threads = Some(st);
                ai += 2;
            }
            other => return Err(format!("unknown verify-step arg `{other}`")),
        }
    }
    let eff_seed_threads = seed_threads.unwrap_or(v1_threads);
    println!("=== [verify-step] Single-Session Overlapped Verification for `{crate_name}` (v1_threads={v1_threads}, seed_threads={eff_seed_threads}, R12 1:1 full coverage) ===");
    let t_all = Instant::now();

    // Run Gate 1 ONCE on the main thread (parallel 4-worker SHA-256 + 467 FILE_SHARE_READ pins held for session).
    let t_g1 = Instant::now();
    let lock_errs = lock.check_all();
    if !lock_errs.is_empty() {
        return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
    }
    let gate1_ms = t_g1.elapsed().as_millis();

    // Dependency-free seeds start immediately. Other lanes wait only for their
    // proof inputs. The self-test never writes the production proof cache.
    let (base12_tx, base12_rx) = mpsc::sync_channel(1);
    let (seed_tx, seed_rx) = mpsc::sync_channel::<Arc<Base12Snapshot>>(1);
    let (selftest_w3_tx, selftest_w3_rx) = mpsc::sync_channel(1);
    let (seed_w3_tx, seed_w3_rx) = mpsc::sync_channel::<Arc<ProofSnapshot>>(1);
    let (seed_w2_tx, seed_w2_rx) = mpsc::sync_channel::<Arc<Wave2Snapshot>>(1);
    let (witness_tx, witness_rx) = mpsc::sync_channel(1);
    // Only a seed job can consume wave 2. Avoid copying and pinning an
    // unused snapshot when all consumers need the next wave instead.
    let needs_wave2 = matches!(crate_name, "system_isolation_v1" | "block_rewrite_v2" | "beat_pub_v2_geom" | "beat_pub_v2");
    let senders = SnapshotSenders {
        base12: [base12_tx, seed_tx],
        wave2: needs_wave2.then_some(seed_w2_tx),
        wave3: [selftest_w3_tx, seed_w3_tx],
        witness: witness_tx,
    };

    // Run `blockc verify` BEFORE spawning the parallel Verus/Z3 burst so Windows scheduler
    // preemption from 20+ concurrent verus.exe/z3.exe workers cannot jitter its strict
    // sub-millisecond `V2/V3 p99 < 5 ms` microbenchmark (~2.2s warm, total stays < 42s).
    let t_bc = Instant::now();
    run_blockc_inner(lock, root, &["verify".into()], false, allow_cache, Some(v1_threads))?;
    let blockc_ms = t_bc.elapsed().as_millis();

    let (seed_res, prove_res, st_res): (
        Result<u128, String>,
        Result<u128, String>,
        Result<(u128, u128), String>,
    ) = std::thread::scope(|s| {
        let h_seed = s.spawn(move || {
            let snap = match crate_name {
                "block_ir" | "block_ir_v1" | "build/release_gate" | "build/release_gate_v2" | "huge_pool" | "nuc_policy_v2" | "aead_chacha20" | "argon2id_mem" | "tpm2_aem" | "lba_wall" | "vault_fs_v5" | "boot_parse_v2" | "pci_seal_v2" | "hw_seal_v2" | "app_foundation_v1" => None,
                "cfnt_cov" | "ui_view_proj" | "aux_ps2" | "auth_fsm" | "membrane_cap" | "noninterference_lock" | "shadow_fb" | "term_dirty" | "term_fb" | "airlock_pack" | "nvme_ro" | "vtd_nvme" | "vtd_nvme_rw" | "nvme_rw_walled" | "prod_display_v2" | "sys_theorem_v2" | "session_v2" | "app_edit_v1" | "system_isolation_v2" | "v1l_cache_audit_v2" | "block_emit_v2_ops" | "block_ir_v3" | "block_emit_v3_isa" | "block_emit_v3_ops" | "block_emit_v3_ctrl" | "block_emit_v3_sem" | "nuc_cspace_v2" | "nuc_vspace_v2" | "nuc_ipc_sched_v2" | "nuc_init_v2" | "nuc_syscall_v2" | "nuc_if_v2" => Some(seed_w3_rx.recv().map_err(|_| "Wave3 proof inputs unavailable")?),
                _ if needs_wave2 => Some(seed_w2_rx.recv().map_err(|_| "Wave2 proof inputs unavailable")?),
                _ => Some(seed_rx.recv().map_err(|_| "Base12 proof inputs unavailable")?),
            };
            let t = Instant::now();
            run_seed_check_inner(lock, root, &[crate_name.into(), "--seeds".into(), "0,1,2,3,4".into()],
                false, Some(eff_seed_threads), snap.as_ref().map(|s| s.dir.as_path()))?;
            Ok(t.elapsed().as_millis())
        });
        let h_prove = s.spawn(move || {
            let tp = Instant::now();
            run_pipeline_inner(
                lock,
                root,
                PipelineGoal::Proof,
                false,
                false,
                false,
                allow_cache,
                Some(senders),
                Some(t_all),
                Some(v1_threads),
            )?;
            Ok(tp.elapsed().as_millis())
        });
        let h_st = s.spawn(move || {
            let st_start_ms = t_all.elapsed().as_millis();
            let tst = Instant::now();
            run_self_test_ex(lock, root, false, Some(selftest::SnapshotReceivers {
                base12: base12_rx, wave3: selftest_w3_rx, witness: witness_rx,
            }))?;
            Ok((st_start_ms, tst.elapsed().as_millis()))
        });

        let sr = h_seed.join().unwrap_or_else(|_| Err("verify-step seed lane panicked".into()));
        let pr = h_prove.join().unwrap_or_else(|_| Err("verify-step prove lane panicked".into()));
        let str_r = h_st.join().unwrap_or_else(|_| Err("verify-step self-test lane panicked".into()));
        (sr, pr, str_r)
    });

    let prove_ms = prove_res?;
    let (st_start_ms, selftest_ms) = st_res?;
    let seed_ms = seed_res?;

    // Re-audit all 5 tool directories at session exit before declaring PASS (Fable Inv #6).
    let dir_errs = lock.verify_dirs_clean();
    if !dir_errs.is_empty() {
        return Err(format!("FAIL Gate 1 exit directory audit:\n{}", dir_errs.join("\n")));
    }

    let total_ms = t_all.elapsed().as_millis() as u64;
    println!(
        "=== [verify-step summary] gate1={}ms seed_lane={}ms blockc_lane={}ms prove={}ms self_test={}ms (start={}ms) engine_total={}ms ===",
        gate1_ms, seed_ms, blockc_ms, prove_ms, selftest_ms, st_start_ms, total_ms
    );
    // Phase 3 ceiling (`49,999 ms` for 67 crates + 98 SMT mutation canaries + Z3 Micro-asmrefine
    // G5c-N7/G5c-N10; expanded from 34,999 ms at 59 crates / 90 canaries so proof soundness is
    // NEVER traded for speed).
    const VERIFY_STEP_ENGINE_CEIL_HUNDREDTHS_MS: u32 = 4_999_900;
    enforce_cost(
        "verify-step",
        &vec![1u32],
        &vec![VERIFY_STEP_ENGINE_CEIL_HUNDREDTHS_MS],
        100,
        total_ms,
    )?;
    println!("PASS: verify-step `{crate_name}` complete ({total_ms}ms).");
    Ok(())
}

fn print_usage() {
    eprintln!(
        "Usage: createos-build [--lock <path>] <command>\n\
         Commands:\n\
         \x20 check-lock\n\
         \x20 self-test\n\
         \x20 prove\n\
         \x20 map\n\
         \x20 console-check\n\
         \x20 blang-reference\n\
         \x20 blang-check\n\
         \x20 build [--no-qemu] [--crimson-test]\n\
         \x20 probe-m1b [--no-qemu]\n\
         \x20 spike-ring3 [--no-qemu]\n\
         \x20 blockc [verify|inspect|bench|all|emit-kernel-blobs <out_rs>|emit-v2-blobs <out_rs>|emit-kernel-tables <v1_rs> <v2_rs> [v3_rs]|check-v3|test-v3|compile-v3 <file>|emit-v3-blobs <out_rs>]\n\
         \x20 seed-check <crate> [--seeds 0,1,2,3,4]\n\
         \x20 verify-step <crate> [--fresh]\n\
         \x20 check-trust <file> [--allow a,b] [--max-asm-lines N] [--ban-std]\n\
         \x20 check-totality <file>\n\
         \x20 check-efi <efi> [--max-frame-bytes N] [--allow-max-ldmxcsr N] [--allow-kpti-xrstor]"
    );
}

fn real_main() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.first().map(|s| s.as_str()) == Some("--internal-sleep-10s") {
        std::thread::sleep(Duration::from_secs(10));
        return Ok(());
    }
    if args.first().map(|s| s.as_str()) == Some("--internal-spawn-sleep-10s") {
        let pid_file = args.get(1).ok_or("missing pid_file")?;
        let self_exe = env::current_exe().map_err(|e| e.to_string())?;
        let mut child = process::Command::new(self_exe)
            .arg("--internal-sleep-10s")
            .spawn()
            .map_err(|e| e.to_string())?;
        fs::write(pid_file, child.id().to_string()).map_err(|e| e.to_string())?;
        std::thread::sleep(Duration::from_secs(10));
        let _ = child.wait();
        return Ok(());
    }
    if args.is_empty() {
        print_usage();
        return Err("missing command".into());
    }

    let root = find_repo_root()?;
    let mut lock_path = resolve_default_lock(&root);
    let mut idx = 0usize;
    if args.get(idx).map(|s| s.as_str()) == Some("--lock") {
        lock_path = PathBuf::from(args.get(idx + 1).ok_or("missing --lock value")?);
        idx += 2;
    }

    let cmd = args.get(idx).map(|s| s.as_str()).ok_or("missing command")?;
    idx += 1;
    let rest = &args[idx..];

    let canon_lock_path = root.join("tools").join("tools.lock.json");
    let lock = ToolLock::load(&lock_path, &canon_lock_path)?;

    match cmd {
        "blang-check" => {
            let errors=lock.check_all();
            if !errors.is_empty() {return Err(errors.join("\n"));}
            let out=root.join("out");
            let path=out.join("esp/EFI/BOOT/BOOTX64.EFI");
            let before=sha256_file_bytes(&path).map_err(|e|e.to_string())?;
            check_no_imports(&path)?;
            check_blang_map(&out.join("kernel-esp.map"))?;
            let answers=qmp_oracle::blang_answers(&lock,&out)?;
            qmp_oracle::run_blang(&lock,&out,"esp","qemu_step14_console",&answers,qmp_oracle::BlangMode::Release)?;
            if sha256_file_bytes(&path).map_err(|e|e.to_string())?!=before {return Err("release image drift".into());}
            println!("PASS [Host Oracle #14] standalone image_sha256={} 1280x800",to_hex(&before));
            Ok(())
        }
        "blang-reference" => {
            let errors=lock.check_all();
            if !errors.is_empty() {return Err(errors.join("\n"));}
            qmp_oracle::blang_answers(&lock,&root.join("out")).map(|_|())
        }
        "console-check" => {
            let errors=lock.check_all();
            if !errors.is_empty() {return Err(errors.join("\n"));}
            let out=root.join("out");
            let path=out.join("esp/EFI/BOOT/BOOTX64.EFI");
            let before=sha256_file_bytes(&path).map_err(|e|e.to_string())?;
            println!("Oracle 13 standalone image_sha256={}",to_hex(&before));
            qmp_oracle::check_console_control()?;
            for (mode, stem) in CONSOLE_RUNS {
                qmp_oracle::run_console(&lock, &out, "esp", stem, mode)?;
                if sha256_file_bytes(&path).map_err(|e|e.to_string())? != before {
                    return Err("release image changed".into());
                }
                let (w, h) = mode.size();
                println!("PASS [Host Oracle #13] standalone image_sha256={} {w}x{h}", to_hex(&before));
            }
            Ok(())
        }
        "map" => print_live_map(&root),
        "check-lock" => {
            let errs = lock.check_all();
            if errs.is_empty() {
                println!("PASS: all locked tool SHA-256 hashes verified.");
                Ok(())
            } else {
                Err(errs.join("\n"))
            }
        }
        "self-test" => {
            run_self_test(&lock, &root)?;
            run_blockc(&lock, &root, &["check-v3".into()])?;
            run_pipeline(&lock, &root, PipelineGoal::SoldierControl, false, false)
        }
        "prove" => {
            if rest.iter().any(|a| a == "--fresh") {
                env::set_var("CREATEOS_FRESH_BUILD", "1");
            }
            run_pipeline(&lock, &root, PipelineGoal::Proof, false, false)
        }
        "build" => {
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            if rest.iter().any(|a| a == "--fresh") {
                env::set_var("CREATEOS_FRESH_BUILD", "1");
            }
            run_pipeline(&lock, &root, PipelineGoal::Build, !no_qemu, rest.iter().any(|a| a == "--crimson-test"))
        }
        "probe-m1b" => {
            let errs = lock.check_all();
            if !errs.is_empty() {
                return Err(format!("FAIL Gate 1 tool lock:\n{}", errs.join("\n")));
            }
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            run_probe_m1b(&lock, &root, !no_qemu)
        }
        "spike-ring3" => {
            let errs = lock.check_all();
            if !errs.is_empty() {
                return Err(format!("FAIL Gate 1 tool lock:\n{}", errs.join("\n")));
            }
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            run_spike_ring3(&lock, &root, !no_qemu)
        }
        "blockc" => run_blockc(&lock, &root, rest),
        "seed-check" => run_seed_check(&lock, &root, rest),
        "verify-step" => run_verify_step(&lock, &root, rest),
        "check-trust" => {
            let file = PathBuf::from(rest.first().ok_or("check-trust requires <file>")?);
            let mut allow_owned: Vec<String> = Vec::new();
            let mut max_asm = 0usize;
            let mut ban_std = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--allow" => {
                        let s = rest.get(i + 1).ok_or("missing --allow value")?;
                        allow_owned.extend(s.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()));
                        i += 2;
                    }
                    "--max-asm-lines" => {
                        max_asm = rest
                            .get(i + 1)
                            .ok_or("missing --max-asm-lines value")?
                            .parse()
                            .map_err(|_| "invalid --max-asm-lines")?;
                        i += 2;
                    }
                    "--ban-std" => {
                        ban_std = true;
                        i += 1;
                    }
                    other => return Err(format!("unknown check-trust arg: {other}")),
                }
            }
            let allow_refs: BTreeSet<&str> = allow_owned.iter().map(|s| s.as_str()).collect();
            let (v, asm_n) = scan_trust_file(&file, true, ban_std, &allow_refs)?;
            if !v.is_empty() || asm_n > max_asm {
                return Err(format!("FAIL trust scan: violations={v:?} asm={asm_n}/{max_asm}"));
            }
            println!("PASS: {} clean (asm={asm_n}/{max_asm}).", file.display());
            Ok(())
        }
        "check-totality" => {
            let file = PathBuf::from(rest.first().ok_or("check-totality requires <file>")?);
            let v = scan_gate8_totality_file(&file)?;
            if !v.is_empty() {
                return Err(format!("FAIL Gate 8 totality:\n{}", v.join("\n")));
            }
            println!("PASS: {} satisfies Gate 8 total pub API.", file.display());
            Ok(())
        }
        "check-efi" => {
            let efi = PathBuf::from(rest.first().ok_or("check-efi requires <efi>")?);
            let mut max_frame = 4096u32;
            let mut allow_ldmxcsr = 0usize;
            let mut allow_kpti = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--max-frame-bytes" => {
                        max_frame = rest
                            .get(i + 1)
                            .ok_or("missing --max-frame-bytes")?
                            .parse()
                            .map_err(|_| "invalid --max-frame-bytes")?;
                        i += 2;
                    }
                    "--allow-max-ldmxcsr" => {
                        allow_ldmxcsr = rest
                            .get(i + 1)
                            .ok_or("missing --allow-max-ldmxcsr")?
                            .parse()
                            .map_err(|_| "invalid --allow-max-ldmxcsr")?;
                        i += 2;
                    }
                    "--allow-kpti-xrstor" => {
                        allow_kpti = true;
                        i += 1;
                    }
                    other => return Err(format!("unknown check-efi arg: {other}")),
                }
            }
            let da = audit_efi_disasm(&lock, &efi, allow_ldmxcsr, allow_kpti)?;
            let st = inspect_efi_stack(&efi, max_frame)?;
            if !da.simd_hits.is_empty() || !da.banned_priv_hits.is_empty() || !st.violations.is_empty() {
                return Err(format!(
                    "FAIL check-efi:\n  simd={:?}\n  priv={:?}\n  stack={:?}",
                    da.simd_hits, da.banned_priv_hits, st.violations
                ));
            }
            println!(
                "PASS: {} clean (0 SIMD/x87, 0 banned priv, {} .pdata fns, max={}B <= {max_frame}B).",
                efi.display(),
                st.entry_count,
                st.max_single_frame_bytes
            );
            Ok(())
        }
        other => {
            print_usage();
            Err(format!("unknown command `{other}`"))
        }
    }
}

fn main() {
    if let Err(e) = real_main() {
        eprintln!("ERROR: {e}");
        process::exit(1);
    }
}

// Syntactic ratchet over the same source set as Rule E8. Restrict every
// byte-port caller outside kbd.rs to the existing literal or COM ports.
fn console_sources(files: impl Iterator<Item = PathBuf>) -> Result<(), String> {
    let mut pair = false;
    let mut fallback = 0;
    for file in files {
        let text = fs::read_to_string(&file).map_err(|e| e.to_string())?;
        let clean: String = text
            .lines()
            .map(|s| s.split("//").next().unwrap())
            .flat_map(str::chars)
            .filter(|c| !c.is_whitespace())
            .collect();
        let short = file.file_name().and_then(|p| p.to_str()).unwrap_or("");
        if clean.contains("pack_dirty") || clean.contains("plan_frame") {
            let bad = || format!("console pack/plan source gate {}", file.display());
            if !file.ends_with("core/src/console.rs")
                || pair
                || clean.matches("pack_dirty").count() != 1
                || clean.matches("plan_frame").count() != 1
            {
                return Err(bad());
            }
            let body = clean
                .split_once("fnpresent(")
                .ok_or_else(bad)?
                .1
                .split("fn")
                .next()
                .unwrap();
            if !body.replace(",)",")").contains("m.tracker.pack_dirty(self.live,self.committed,&mutm.spans);letstats=m.sync.plan_frame(&m.meta,&m.spans,&mutm.plan);") {
                return Err(bad());
            }
            pair = true;
        }
        if file.ends_with("hal/src/kbd.rs") {
            continue;
        }
        for op in ["inb(", "outb(", "outw("] {
            for call in clean.split(op).skip(1) {
                let port = call.split([',', ')']).next().unwrap();
                match (short, port) {
                    ("cpu.rs", "0x64") if op == "outb(" && call.starts_with("0x64,0xFE);") => fallback += 1,
                    (
                        "cpu.rs",
                        "port:u16" | "0x604" | "0xCF9" | "COM1" | "COM1+0" | "COM1+1" | "COM1+2" | "COM1+3"
                        | "COM1+4" | "COM1+5" | "COM1+7",
                    )
                    | ("apic.rs", "0xA1" | "0x21" | "0x61" | "0x43" | "0x42")
                    | ("types.rs", "0x2fb" | "0x2fd" | "0x2f8") => {}
                    _ => return Err(format!("unexpected port {port} in {}", file.display())),
                }
            }
        }
    }
    if !pair || fallback != 1 {
        return Err("missing console pair or CPU reboot fallback".into());
    }
    println!("PASS [C1 C3] i8042 byte ports confined to kbd + existing reset, one ordered pack/plan pair in present");
    Ok(())
}
