//! CreateOS v2 — Unified Pure-Rust + Verus Flat ECS Build & Release Engine
//!
//! Zero Python, zero external crates. Links directly against Verus-proved:
//!   - `ecs_graph`    (flat ECS reverse-index graph, Reader read-bound, DAG acyclicity, early cutoff)
//!   - `release_gate` (O(1) release Gate with unforgeable scoped Tickets & can_publish)
//!   - `cost_gate`    (overflow-safe R11 card x costs * margin budget gate)

extern crate cost_gate;
extern crate ecs_graph;
extern crate release_gate;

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
use std::time::{Duration, Instant};

use cost_gate::{verdict, OVER, UNKNOWN, WITHIN};
use ecs_graph::EcsGraph;
use release_gate::{can_publish, can_publish_with_oracle, Gate, Key, RuntimeOracleSuite};

use crate::gates::{
    audit_efi_disasm, check_map_no_cxx_frame_handler, inspect_efi_stack, scan_gate8_totality_file,
    scan_trust_file,
};
use crate::json_lock::ToolLock;
use crate::qmp_oracle::run_qemu_with_host_oracle;
use crate::runner::{
    compile_rustc_with_depfile, prove_verus_crate, run_command_with_timeout,
};
use crate::selftest::run_self_test;
use crate::sha256::{digest_to_key, sha256_file, sha256_file_bytes, to_hex, Sha256};

fn collect_rs_recursive(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_rs_recursive(&p, out)?;
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(p);
        }
    }
    Ok(())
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
        if cname == "slots" || cname == "block_ir" || cname == "block_ir_v1" || cname == "block_emit" || cname == "system_isolation" {
            continue; // HAL links compact Layer-0 crates including sha256 + sys_gov (never heavy SysState!)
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
    for cname in ["boot_guards", "slots", "sha256", "cap_pt", "validator", "sched"] {
        if let Some(rpath) = rlibs.get(cname) {
            core_args.push("--extern".into());
            core_args.push(format!("{cname}={}", rpath.display()));
            core_inputs.push(rpath.clone());
        }
    }
    core_args.push("--extern".into());
    core_args.push(format!("kernel_hal={}", hal_rlib.display()));
    core_inputs.push(hal_rlib.clone());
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

    let mut extra_inputs: Vec<PathBuf> = Vec::new();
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

fn run_pipeline(lock: &ToolLock, root: &Path, prove_only: bool, run_qemu: bool) -> Result<(), String> {
    let t_start = Instant::now();
    let out_dir = root.join("out");
    let cache_dir = out_dir.join("ecs-cache");
    let build_ver_out = out_dir.join("build-verified");
    let os_ver_out = out_dir.join("verified");

    let build_verified_crates = [
        ("release_gate", root.join("build").join("verified").join("release_gate.rs"), 15usize),
        ("cost_gate", root.join("build").join("verified").join("cost_gate.rs"), 8usize),
        ("ecs_graph", root.join("build").join("verified").join("ecs_graph.rs"), 20usize),
    ];
    let os_verified_crates: [(&str, PathBuf, usize, &[&str]); 13] = [
        ("boot_guards", root.join("verified").join("boot_guards.rs"), 155usize, &[]),
        ("ptable", root.join("verified").join("ptable.rs"), 62usize, &[]),
        ("slots", root.join("verified").join("slots.rs"), 7usize, &[]),
        ("cap_pt", root.join("verified").join("cap_pt.rs"), 53usize, &[]),
        ("vtd", root.join("verified").join("vtd.rs"), 108usize, &[]),
        ("sha256", root.join("verified").join("sha256.rs"), 30usize, &[]),
        ("validator", root.join("verified").join("validator.rs"), 88usize, &["sha256"]),
        ("sched", root.join("verified").join("sched.rs"), 35usize, &["sha256", "validator"]),
        ("sys_gov", root.join("verified").join("sys_gov.rs"), 10usize, &["cap_pt", "sha256", "validator", "sched"]),
        ("block_ir", root.join("verified").join("block_ir.rs"), 213usize, &[]),
        ("block_ir_v1", root.join("verified").join("block_ir_v1.rs"), 289usize, &[]),
        ("block_emit", root.join("verified").join("block_emit.rs"), 334usize, &["block_ir", "validator"]),
        ("system_isolation", root.join("verified").join("system_isolation.rs"), 70usize, &["cap_pt", "sha256", "validator", "sched", "sys_gov", "block_ir", "block_emit"]),
    ];
    let kernel_src = root.join("kernel").join("src").join("main.rs");

    // -----------------------------------------------------------------------
    // Construct & verify the real Flat ECS DAG via Verus-proved EcsGraph
    // -----------------------------------------------------------------------
    let hal_src_dir = root.join("kernel").join("hal").join("src");
    let core_src_dir = root.join("kernel").join("core").join("src");
    let mut hal_rs_files: Vec<PathBuf> = Vec::new();
    let mut core_rs_files: Vec<PathBuf> = Vec::new();
    collect_rs_recursive(&hal_src_dir, &mut hal_rs_files)?;
    collect_rs_recursive(&core_src_dir, &mut core_rs_files)?;
    if hal_rs_files.is_empty() || core_rs_files.is_empty() {
        return Err("FAIL: missing kernel/hal/src or kernel/core/src files".into());
    }

    let mut all_source_files: Vec<PathBuf> = Vec::new();
    collect_rs_recursive(&root.join("build").join("verified"), &mut all_source_files)?;
    collect_rs_recursive(&root.join("verified"), &mut all_source_files)?;
    all_source_files.extend(hal_rs_files.iter().cloned());
    all_source_files.extend(core_rs_files.iter().cloned());
    all_source_files.push(kernel_src.clone());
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
        os_job_ids.push(jid);
        os_rlib_fids.push(out_fid);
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
    let lock_errs = lock.check_all();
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
    run_gated(&mut source_gate, lock_errs.is_empty() && z3_ok)?;
    if !lock_errs.is_empty() {
        return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
    }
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

    let empty_allow: BTreeSet<&str> = BTreeSet::new();

    // Scan build/verified/**/*.rs (strict Gate 2 + strict Gate 8 totality!)
    let mut bv_files = Vec::new();
    collect_rs_recursive(&root.join("build").join("verified"), &mut bv_files)?;
    if bv_files.is_empty() {
        return Err("FAIL: no .rs files under build/verified/".into());
    }
    for src in &bv_files {
        let (v, asm_n) = scan_trust_file(src, true, false, &empty_allow)?;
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
            "OK: {} clean (0 escapes, 0 floats, 0 asm, Gate 8 total pub API).",
            rel.display()
        );
    }

    // Scan verified/**/*.rs (strict Gate 2 + ban_std + HARD Gate 8 totality enforcement!)
    let mut ov_files = Vec::new();
    collect_rs_recursive(&root.join("verified"), &mut ov_files)?;
    if ov_files.is_empty() {
        return Err("FAIL: no .rs files under verified/".into());
    }
    for src in &ov_files {
        let (v, asm_n) = scan_trust_file(src, true, true, &empty_allow)?;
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
    println!("=== [2/6] Verus Proofs + Atomic SHA-256 .vir/.rlib Cache ===");
    for (cname, src, min_v) in &build_verified_crates {
        let r = prove_verus_crate(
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
        )?;
        run_gated(&mut source_gate, r.ok)?;
        if r.cache_hit {
            metrics.verus_cached += 1;
        } else {
            metrics.verus_executed += 1;
        }
        metrics.build_verified_items += r.verified_count;
        println!(
            "  [build/{cname}] [{}] {} verified, {} errors ({}ms)",
            if r.cache_hit { "CACHE HIT" } else { "VERIFIED" },
            r.verified_count,
            r.error_count,
            r.elapsed_ms
        );
        if !r.ok {
            return Err(format!("FAIL Verus build/{cname}:\n{}", r.log));
        }
    }

    let mut rlibs: BTreeMap<String, PathBuf> = BTreeMap::new();
    for (cname, src, min_v, deps) in &os_verified_crates {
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
        let r = prove_verus_crate(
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
        )?;
        run_gated(&mut source_gate, r.ok)?;
        if r.cache_hit {
            metrics.verus_cached += 1;
        } else {
            metrics.verus_executed += 1;
        }
        metrics.total_verified_items += r.verified_count;
        println!(
            "  [verified/{cname}] [{}] {} verified, {} errors ({}ms)",
            if r.cache_hit { "CACHE HIT" } else { "VERIFIED" },
            r.verified_count,
            r.error_count,
            r.elapsed_ms
        );
        if !r.ok {
            return Err(format!("FAIL Verus verified/{cname}:\n{}", r.log));
        }
        rlibs.insert((*cname).to_string(), os_ver_out.join(format!("lib{cname}.rlib")));
    }

    // Gate 2b (Main Pipeline): Real Cross-Crate Anti-Vacuity Canary importing ALL 12 compiled
    // OS `.vir` files (`boot_guards`, `ptable`, `slots`, `cap_pt`, `vtd`, `sha256`, `validator`,
    // `sched`, `sys_gov`, `block_ir`, `block_emit`, `system_isolation`). If ANY axiom/spec contradiction exists across
    // the OS verification suite, Z3 would accept `assert(false)` and Gate 2b fails closed!
    {
        let canary_dir = out_dir.join("gate2b-canary");
        fs::create_dir_all(&canary_dir).map_err(|e| e.to_string())?;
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
                "extern crate system_isolation;\n",
                "use vstd::prelude::*;\n",
                "verus! {\n",
                "pub proof fn gate2b_real_os_cross_crate_canary() {\n",
                "    let _ = boot_guards::SPEC_CTRL_RRSBA_DIS_S;\n",
                "    let _ = cap_pt::PTE_XD;\n",
                "    let _ = sha256::MAX_SHA256_MSG_LEN;\n",
                "    let _ = sched::MAX_SCHED_DOMAINS;\n",
                "    let _ = sys_gov::MAX_GOV_DOMAINS;\n",
                "    let _ = block_ir_v1::MAX_REGIONS;\n",
                "    let _ = system_isolation::MAX_SYS_DOMAINS;\n",
                "    assert(false);\n",
                "}\n",
                "}\n"
            ),
        )
        .map_err(|e| format!("failed writing Gate 2b canary: {e}"))?;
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
        let rc = prove_verus_crate(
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
        )?;
        let canary_rejected_by_smt =
            !rc.ok && rc.error_count >= 1 && rc.log.contains("verification results::");
        run_gated(&mut source_gate, canary_rejected_by_smt)?;
        if !canary_rejected_by_smt {
            return Err(format!(
                "FAIL Gate 2b real cross-crate assert(false) canary (ok={}, errors={}):\n{}",
                rc.ok, rc.error_count, rc.log
            ));
        }
        println!(
            "  [Gate 2b] Real cross-crate anti-vacuity canary (all 13 OS .vir crates imported) rejected by Z3 ({} errors, {}ms).",
            rc.error_count, rc.elapsed_ms
        );
    }

    if prove_only {
        println!(
            "PASS: Prove-only complete (build core: {} verified, OS core: {} verified, source_gate permits={}).",
            metrics.build_verified_items,
            metrics.total_verified_items,
            source_gate.permits(source_key, 1)
        );
        return Ok(());
    }

    // -----------------------------------------------------------------------
    // [3/6] Kernel Trust/Asm Ratchet + Compile with Mandatory `.d` Enforcement
    // -----------------------------------------------------------------------
    println!("=== [3/6] Rule E8 Wall (HAL vs Safe Core), Trust Ratchet & R3 Depfile Build ===");
    // 3a. Layer 2 (`kernel/core/src/**`): ZERO unsafe, ZERO asm, ZERO floats, ZERO std + mandatory `#![forbid(unsafe_code)]`
    let core_lib_raw = fs::read_to_string(core_src_dir.join("lib.rs"))
        .map_err(|e| format!("failed reading kernel/core/src/lib.rs: {e}"))?;
    let core_lib_clean = crate::gates::strip_rust_comments_and_strings(&core_lib_raw);
    let has_forbid_unsafe = core_lib_clean.contains("#![forbid(unsafe_code)]");
    let mut core_violations: Vec<String> = Vec::new();
    if !has_forbid_unsafe {
        core_violations.push("kernel/core/src/lib.rs missing #![forbid(unsafe_code)]".into());
    }
    for src_f in &core_rs_files {
        let (v, asm_n) = scan_trust_file(src_f, true, true, &empty_allow)?;
        if !v.is_empty() || asm_n > 0 {
            core_violations.push(format!("{}: trust={v:?} asm={asm_n}", src_f.display()));
        }
    }
    let core_e8_ok = core_violations.is_empty();
    run_gated(&mut source_gate, core_e8_ok)?;
    if !core_e8_ok {
        return Err(format!("FAIL Rule E8 on kernel/core: {core_violations:?}"));
    }

    // 3b. Layer 1 (`kernel/hal/src/**`): ONLY layer allowed unsafe + asm (total asm <= MAX_ASM_LINES)
    let mut hal_allow: BTreeSet<&str> = BTreeSet::new();
    hal_allow.insert("unsafe");
    hal_allow.insert("asm");
    hal_allow.insert("linker_attr");
    let mut hal_violations: Vec<String> = Vec::new();
    let mut hal_asm_total: usize = 0;
    for src_f in &hal_rs_files {
        let (v, asm_n) = scan_trust_file(src_f, true, true, &hal_allow)?;
        hal_asm_total += asm_n;
        if !v.is_empty() {
            hal_violations.push(format!("{}: trust={v:?}", src_f.display()));
        }
    }
    // 3c. Layer 3 (`kernel/src/main.rs`): thin UEFI entry (0 asm, <= 60 LOC, <= 2 `unsafe` hits)
    let mut entry_allow: BTreeSet<&str> = BTreeSet::new();
    entry_allow.insert("unsafe");
    entry_allow.insert("linker_attr");
    let (entry_v, entry_asm) = scan_trust_file(&kernel_src, true, true, &entry_allow)?;
    let entry_raw = fs::read_to_string(&kernel_src).map_err(|e| e.to_string())?;
    let entry_loc = entry_raw.lines().count();
    let (entry_no_unsafe_v, _) = gates::scan_trust_str("kernel/src/main.rs", &entry_raw, true, true, &{
        let mut s = BTreeSet::new();
        s.insert("linker_attr");
        s
    });
    if !entry_v.is_empty() || entry_asm > 0 || entry_loc > 60 || entry_no_unsafe_v.len() > 2 {
        hal_violations.push(format!(
            "kernel/src/main.rs: trust={entry_v:?} asm={entry_asm} loc={entry_loc}/60 unsafe_hits={}/2",
            entry_no_unsafe_v.len()
        ));
    }
    const MAX_ASM_LINES: usize = 305;
    let k_trust_ok = hal_violations.is_empty() && hal_asm_total <= MAX_ASM_LINES;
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
        "Built: {} ({efi_size} bytes, sha256={}..., R3 .d depfile verified)",
        efi_out.display(),
        &efi_hex[..16]
    );

    // Bind image_gate to the EXACT BOOTX64.EFI SHA-256!
    let image_key = digest_to_key(&efi_bytes_sha);
    let mut image_gate = Gate::new(image_key, 1);

    // -----------------------------------------------------------------------
    // [4/6] M0 Post-Link Binary Gates (Hardened Gate 5, Gate 5b, Gate 6)
    // -----------------------------------------------------------------------
    println!("=== [4/6] M0 Post-Link .efi Binary Gates (Gates 5, 5b & 6) ===");
    let disasm_audit = audit_efi_disasm(lock, &efi_out, 0, true)?;
    let kpti_sz = disasm_audit.kpti_vsize.unwrap_or(0);
    let g5_ok = disasm_audit.simd_hits.is_empty();
    let g5b_ok = disasm_audit.banned_priv_hits.is_empty()
        && kpti_sz > 0
        && kpti_sz <= 4096
        && disasm_audit.kpti_xrstor64_count == 1
        && disasm_audit.text_xsetbv_count == 1;
    run_gated(&mut image_gate, g5_ok)?;
    run_gated(&mut image_gate, g5b_ok)?;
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

    let stack_rep = inspect_efi_stack(&efi_out, 4096)?;
    let cxx_ok = check_map_no_cxx_frame_handler(&map_out).is_ok();
    let g6_ok = stack_rep.violations.is_empty() && cxx_ok;
    run_gated(&mut image_gate, g6_ok)?;
    if !g6_ok {
        return Err(format!(
            "FAIL Gate 6: stack_violations={:?} cxx_stripped={cxx_ok}",
            stack_rep.violations
        ));
    }

    let census_str: Vec<String> = disasm_audit
        .priv_census
        .iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect();
    println!(
        "OK: Gate 5 (0 disallowed SIMD/FP/x87; allowlisted: 1 .kpti xrstor64, 1 .text xsetbv, 0 ldmxcsr); Gate 5b (0 banned priv/VMX ops, .kpti={}B <= 4096B; census: {}); Gate 6 ({} .pdata fns, max {}B <= 4096B, __CxxFrameHandler3 stripped).",
        kpti_sz,
        census_str.join(", "),
        stack_rep.entry_count,
        stack_rep.max_single_frame_bytes
    );

    // -----------------------------------------------------------------------
    // [5/6] Independent Host-Side QEMU QMP + TCG `-d int` Security Oracle Suite
    //       (Daybreak #3 Finding #2: Release verdicts come from host-observed
    //        QEMU registers, VT-d hardware tables, MMU translations, and TCG
    //        exception traces — NEVER from guest serial strings alone!)
    // -----------------------------------------------------------------------
    let mut oracle_suite = RuntimeOracleSuite::new(image_key);
    if run_qemu {
        println!("=== [5/6] QEMU Independent Host-Side QMP + TCG Oracle Suite (Q35 + OVMF + Intel VT-d) ===");
        let obs0 = run_qemu_with_host_oracle(lock, &out_dir, "esp", "qemu-slice6-serial", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let host_normal_res = obs0.verify_normal_boot_host_oracle();
        let host_normal_ok = host_normal_res.is_ok();
        let diag_ok = !obs0.serial_diag.contains("FATAL")
            && obs0.serial_diag.contains("=== SLICE6 VALIDATOR KEDIT AVX2 KERNEL COMPLETE ===");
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
    let v = verdict(&card, &costs, 200, elapsed_ms);
    let v_str = match v {
        WITHIN => "WITHIN",
        OVER => "OVER",
        UNKNOWN => "UNKNOWN",
        _ => "INVALID",
    };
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
    println!("  COST GATE (Verus cost_gate::verdict): elapsed={}ms -> {}", elapsed_ms, v_str);

    // Re-hash BOOTX64.EFI right before publish to prove zero TOCTOU drift!
    let final_efi_key = digest_to_key(
        &sha256_file_bytes(&efi_out).map_err(|e| format!("final hash failed: {e}"))?,
    );
    let gate_ok = if run_qemu {
        can_publish_with_oracle(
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
    let publish_status = if !gate_ok {
        "BLOCKED"
    } else if !run_qemu {
        "NOT_ELIGIBLE (--no-qemu; QEMU host oracle suite skipped)"
    } else {
        "PERMITTED"
    };
    println!(
        "  RELEASE GATE (Verus O(1) can_publish): source_slots={} (blocking={}), image_slots={} (blocking={}) -> PUBLISH={}",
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
    let lock_errs = lock.check_all();
    if !lock_errs.is_empty() {
        return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
    }

    let empty_allow: BTreeSet<&str> = BTreeSet::new();
    for name in ["sha256.rs", "block_ir.rs", "block_ir_v1.rs", "validator.rs", "block_emit.rs"] {
        let p = root.join("verified").join(name);
        let (v, asm_n) = scan_trust_file(&p, true, true, &empty_allow)?;
        if !v.is_empty() || asm_n > 0 {
            return Err(format!("FAIL Gate 2 trust on verified/{name}: {v:?} asm={asm_n}"));
        }
        let g8 = scan_gate8_totality_file(&p)?;
        if !g8.is_empty() {
            return Err(format!("FAIL Gate 8 totality on verified/{name}:\n{}", g8.join("\n")));
        }
    }

    let out_dir = root.join("out");
    let cache_dir = out_dir.join("ecs-cache");
    let host_ver_dir = out_dir.join("host-verified");
    let blockc_out_dir = out_dir.join("blockc");
    fs::create_dir_all(&host_ver_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&blockc_out_dir).map_err(|e| e.to_string())?;

    println!("=== [blockc] Proving & Compiling Host-ABI Verified Crates (block_ir, block_ir_v1, validator, block_emit) ===");
    let specs: [(&str, usize, &[&str]); 5] = [
        ("sha256", 30usize, &[]),
        ("block_ir", 213usize, &[]),
        ("block_ir_v1", 289usize, &[]),
        ("validator", 88usize, &["sha256"]),
        ("block_emit", 334usize, &["block_ir", "validator"]),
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
        let vr = prove_verus_crate(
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
        )?;
        let tag = if vr.cache_hit { "CACHE HIT" } else { "VERIFIED" };
        println!(
            "  [host/{cname}] [{tag}] {} verified, {} errors ({}ms)",
            vr.verified_count, vr.error_count, vr.elapsed_ms
        );
        if !vr.ok {
            return Err(format!("FAIL Verus host/{cname}:\n{}", vr.log));
        }
    }

    let blockc_src = root.join("blockc").join("src").join("main.rs");
    let blockc_exe = blockc_out_dir.join("blockc.exe");
    let mut cmd = std::process::Command::new(&lock.rustc_exe()?.path);
    for var in [
        "VERUS_Z3_PATH",
        "VERUS_SINGULAR_PATH",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "LINK",
        "_LINK_",
    ] {
        cmd.env_remove(var);
    }
    cmd.env("RUSTUP_TOOLCHAIN", &lock.toolchain_name)
        .arg("--sysroot")
        .arg(&lock.sysroot_dir)
        .args([
            "--edition", "2021",
            "-C", "overflow-checks=on",
            "-C", "opt-level=2",
            "-D", "warnings",
            "--extern",
        ])
        .arg(format!("block_ir={}", host_ver_dir.join("libblock_ir.rlib").display()))
        .arg("--extern")
        .arg(format!("block_ir_v1={}", host_ver_dir.join("libblock_ir_v1.rlib").display()))
        .arg("--extern")
        .arg(format!("validator={}", host_ver_dir.join("libvalidator.rlib").display()))
        .arg("--extern")
        .arg(format!("block_emit={}", host_ver_dir.join("libblock_emit.rlib").display()))
        .arg("-L")
        .arg(format!("dependency={}", host_ver_dir.display()))
        .arg("-L")
        .arg(format!("dependency={}", lock.verus_host_dir.display()))
        .arg(&blockc_src)
        .arg("-o")
        .arg(&blockc_exe);
    let status = cmd
        .status()
        .map_err(|e| format!("failed to spawn rustc for blockc: {e}"))?;
    if !status.success() {
        return Err(format!("rustc failed building blockc (status={status})"));
    }
    println!("  [blockc] Built {}", blockc_exe.display());

    let mut run_cmd = std::process::Command::new(&blockc_exe);
    run_cmd
        .env("CREATEOS_OBJDUMP", &lock.objdump_exe()?.path)
        .args(args);
    let run_status = run_cmd
        .status()
        .map_err(|e| format!("failed to run {}: {e}", blockc_exe.display()))?;
    if !run_status.success() {
        return Err(format!("blockc exited with status {run_status}"));
    }
    Ok(())
}

fn run_seed_check(lock: &ToolLock, root: &Path, args: &[String]) -> Result<(), String> {
    let lock_errs = lock.check_all();
    if !lock_errs.is_empty() {
        return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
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

    let (rs_path, deps, min_v): (PathBuf, &[&str], usize) = match crate_name {
        "block_ir" => (root.join("verified").join("block_ir.rs"), &[], 213),
        "block_ir_v1" => (root.join("verified").join("block_ir_v1.rs"), &[], 289),
        "validator" => (root.join("verified").join("validator.rs"), &["sha256"], 88),
        "block_emit" => (
            root.join("verified").join("block_emit.rs"),
            &["block_ir", "validator"],
            334,
        ),
        "system_isolation" => (
            root.join("verified").join("system_isolation.rs"),
            &["cap_pt", "sha256", "validator", "sched", "sys_gov", "block_ir", "block_emit"],
            70,
        ),
        other => {
            return Err(format!(
                "seed-check unsupported crate `{other}` (supported: block_ir, block_ir_v1, validator, block_emit, system_isolation)"
            ))
        }
    };

    let os_ver_out = root.join("out").join("verified");
    let verus_exe = lock
        .verus_core_files
        .get("verus.exe")
        .ok_or("tools.lock missing verus_core/verus.exe")?
        .path
        .clone();
    let z3_exe = lock
        .verus_core_files
        .get("z3.exe")
        .ok_or("tools.lock missing verus_core/z3.exe")?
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

    println!("=== [seed-check] {crate_name} across Z3 seeds {seeds:?} (min_verified={min_v}) ===");
    for seed in seeds {
        let mut cmd = std::process::Command::new(&verus_exe);
        for var in [
            "VERUS_Z3_PATH",
            "VERUS_SINGULAR_PATH",
            "RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
            "RUSTFLAGS",
            "CARGO_ENCODED_RUSTFLAGS",
            "LINK",
            "_LINK_",
        ] {
            cmd.env_remove(var);
        }
        cmd.env("RUSTUP_TOOLCHAIN", &lock.toolchain_name)
            .env("VERUS_Z3_PATH", &z3_exe)
            .arg("--sysroot")
            .arg(&lock.sysroot_dir)
            .arg(&rs_path)
            .args([
                "--crate-name",
                crate_name,
                "--crate-type",
                "lib",
                "--triggers-mode",
                "silent",
            ]);
        for d in deps {
            cmd.arg("--import")
                .arg(format!("{d}={}", os_ver_out.join(format!("{d}.vir")).display()))
                .arg("--extern")
                .arg(format!("{d}={}", os_ver_out.join(format!("lib{d}.rlib")).display()));
        }
        if !deps.is_empty() {
            cmd.arg("-L").arg(format!("dependency={}", os_ver_out.display()));
        }
        cmd.arg("--smt-option").arg(format!("smt.random_seed={seed}"));

        let t0 = std::time::Instant::now();
        let out = cmd
            .output()
            .map_err(|e| format!("failed to spawn verus for seed {seed}: {e}"))?;
        let elapsed_ms = t0.elapsed().as_millis();
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let counts = crate::runner::parse_verus_counts(&combined);
        let ok = out.status.success() && matches!(counts, Some((v, e)) if e == 0 && v >= min_v);
        match counts {
            Some((v, e)) => println!(
                "  [seed={seed}] {} — {v} verified, {e} errors ({elapsed_ms}ms)",
                if ok { "PASS" } else { "FAIL" }
            ),
            None => println!("  [seed={seed}] FAIL — unparseable Verus output ({elapsed_ms}ms)"),
        }
        if !ok {
            return Err(format!("FAIL seed-check {crate_name} on seed={seed}:\n{combined}"));
        }
    }
    println!("PASS: {crate_name} verified cleanly across all requested Z3 seeds.");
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
         \x20 build [--no-qemu]\n\
         \x20 probe-m1b [--no-qemu]\n\
         \x20 spike-ring3 [--no-qemu]\n\
         \x20 blockc [verify|inspect|bench|all]\n\
         \x20 seed-check <crate> [--seeds 0,1,2,3,4]\n\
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
        "self-test" => run_self_test(&lock, &root),
        "prove" => {
            if rest.iter().any(|a| a == "--fresh") {
                env::set_var("CREATEOS_FRESH_BUILD", "1");
            }
            run_pipeline(&lock, &root, true, false)
        }
        "build" => {
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            if rest.iter().any(|a| a == "--fresh") {
                env::set_var("CREATEOS_FRESH_BUILD", "1");
            }
            run_pipeline(&lock, &root, false, !no_qemu)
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

