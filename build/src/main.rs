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
use release_gate::{can_publish, Gate, Key};

use crate::gates::{
    audit_efi_disasm, check_map_no_cxx_frame_handler, inspect_efi_stack, scan_gate8_totality_file,
    scan_trust_file,
};
use crate::json_lock::ToolLock;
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
    Ok((txt, !res.timed_out))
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
        "-C".into(), "linker=rust-lld".into(),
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
        if !serial.contains("=== M1B SECURITY PROBE COMPLETE ===") || !serial.contains("FILE_WRITE: code=0") {
            return Err(format!("FAIL M1b QEMU (exited={exited}):\n{serial}"));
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
        if !missing.is_empty() {
            return Err(format!(
                "FAIL Ring-3 spike QEMU (exited={exited}): missing {missing:?}\n{serial}"
            ));
        }
        println!("PASS Ring-3 Spike QEMU (exited={exited}, 8/8 checks verified):");
        println!("{serial}");
    }
    Ok(())
}

fn run_qemu_once(
    lock: &ToolLock,
    out_dir: &Path,
    esp_subdir: &str,
    log_name: &str,
    timeout: Duration,
) -> Result<(String, bool), String> {
    let esp_dir = out_dir.join(esp_subdir);
    let serial_log = out_dir.join(log_name);
    let _ = fs::remove_file(&serial_log);

    let args: Vec<String> = vec![
        "-machine".into(), "q35,kernel-irqchip=split".into(),
        "-device".into(), "intel-iommu".into(),
        "-cpu".into(), "max".into(),
        "-m".into(), "256M".into(),
        "-drive".into(), format!("if=pflash,format=raw,readonly=on,file={}", lock.ovmf_fd()?.path.display()),
        "-drive".into(), format!("format=raw,file=fat:rw:{}", esp_dir.display()),
        "-serial".into(), format!("file:{}", serial_log.display()),
        "-display".into(), "none".into(),
        "-no-reboot".into(),
    ];

    let res = run_command_with_timeout(&lock.qemu_exe()?.path, &args, None, &[], timeout)?;
    let txt = fs::read_to_string(&serial_log).unwrap_or_default();
    Ok((txt, !res.timed_out))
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
    let kernel_src = root.join("kernel").join("src").join("main.rs");
    let esp_boot = out_dir.join(esp_subdir).join("EFI").join("BOOT");
    fs::create_dir_all(&esp_boot).map_err(|e| e.to_string())?;
    let efi_out = esp_boot.join("BOOTX64.EFI");
    let map_out = out_dir.join(format!("kernel-{esp_subdir}.map"));
    let dep_out = out_dir.join(format!("kernel-{esp_subdir}.d"));

    let mut args: Vec<String> = vec![
        "--edition".into(), "2021".into(),
        "--target".into(), "x86_64-pc-windows-msvc".into(),
        "-C".into(), "panic=abort".into(),
        "-C".into(), "overflow-checks=on".into(),
        "-C".into(), "opt-level=2".into(),
        "-C".into(), "target-feature=-sse,-sse2".into(),
        "-C".into(), "no-vectorize-loops".into(),
        "-C".into(), "no-vectorize-slp".into(),
        "-C".into(), "linker=rust-lld".into(),
        "-C".into(), "linker-flavor=lld-link".into(),
        "-C".into(), "link-arg=/subsystem:efi_application".into(),
        "-C".into(), "link-arg=/entry:efi_main".into(),
        "-C".into(), "link-arg=/nodefaultlib".into(),
        "-C".into(), "link-arg=/Brepro".into(),
        "-C".into(), "link-arg=/DEBUG:NONE".into(),
        "-C".into(), format!("link-arg=/map:{}", map_out.display()),
    ];

    let mut extra_inputs: Vec<PathBuf> = Vec::new();
    for (cname, rpath) in rlibs {
        args.push("--extern".into());
        args.push(format!("{cname}={}", rpath.display()));
        extra_inputs.push(rpath.clone());
    }
    for cfg in extra_cfgs {
        args.push("--cfg".into());
        args.push((*cfg).into());
    }
    args.push("-L".into());
    args.push(format!("dependency={}", lock.verus_core_dir.display()));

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
    let os_verified_crates = [
        ("boot_guards", root.join("verified").join("boot_guards.rs"), 129usize),
        ("ptable", root.join("verified").join("ptable.rs"), 62usize),
        ("slots", root.join("verified").join("slots.rs"), 7usize),
        ("cap_pt", root.join("verified").join("cap_pt.rs"), 35usize),
        ("vtd", root.join("verified").join("vtd.rs"), 108usize),
        ("validator", root.join("verified").join("validator.rs"), 83usize),
    ];
    let kernel_src = root.join("kernel").join("src").join("main.rs");

    // -----------------------------------------------------------------------
    // Construct & verify the real Flat ECS DAG via Verus-proved EcsGraph
    // -----------------------------------------------------------------------
    let mut all_source_files: Vec<PathBuf> = Vec::new();
    collect_rs_recursive(&root.join("build").join("verified"), &mut all_source_files)?;
    collect_rs_recursive(&root.join("verified"), &mut all_source_files)?;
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
    for (name, _, _) in &os_verified_crates {
        let src_fid = intern_file(&mut graph, &format!("verified/{name}.rs"))?;
        let out_fid = intern_file(&mut graph, &format!("out/verified/lib{name}.rlib"))?;
        let jid = graph
            .register_job(vec![src_fid], out_fid, vec![])
            .map_err(|e| format!("ECS register verified/{name} failed: {e:?}"))?;
        os_job_ids.push(jid);
        os_rlib_fids.push(out_fid);
    }
    let k_src_fid = intern_file(&mut graph, "kernel/src/main.rs")?;
    let k_out_fid = intern_file(&mut graph, "out/esp/EFI/BOOT/BOOTX64.EFI")?;
    let mut k_inputs = vec![k_src_fid];
    k_inputs.extend_from_slice(&os_rlib_fids);
    graph
        .register_job(k_inputs, k_out_fid, os_job_ids)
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
    run_gated(&mut source_gate, lock_errs.is_empty())?;
    if !lock_errs.is_empty() {
        return Err(format!("FAIL Gate 1 tool lock:\n{}", lock_errs.join("\n")));
    }
    println!(
        "OK: all locked tool SHA-256 hashes verified (lock={}, sha256={}...).",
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
    for (cname, src, min_v) in &os_verified_crates {
        let r = prove_verus_crate(
            lock,
            "core",
            cname,
            src,
            &os_ver_out,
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
    println!("=== [3/6] Kernel Trust Ratchet & R3 Depfile-Enforced Build ===");
    let mut k_allow: BTreeSet<&str> = BTreeSet::new();
    k_allow.insert("unsafe");
    k_allow.insert("asm");
    let (kv, k_asm) = scan_trust_file(&kernel_src, true, true, &k_allow)?;
    const MAX_ASM_LINES: usize = 275;
    let k_trust_ok = kv.is_empty() && k_asm <= MAX_ASM_LINES;
    run_gated(&mut source_gate, k_trust_ok)?;
    if !k_trust_ok {
        return Err(format!(
            "FAIL kernel trust/asm ratchet: violations={kv:?} asm={k_asm}/{MAX_ASM_LINES}"
        ));
    }
    println!(
        "OK: kernel/src/main.rs clean (asm lines: {k_asm}/{MAX_ASM_LINES}, 0 floats, 0 std, 0 proof escapes)."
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
    // [5/6] Optional QEMU Sealed Kernel Suite (Normal + 6 Planted Kernel Faults)
    // -----------------------------------------------------------------------
    if run_qemu {
        println!("=== [5/6] QEMU Sealed Kernel Suite (Q35 + OVMF + Intel VT-d + -cpu max) ===");
        let (txt, exited) = run_qemu_once(lock, &out_dir, "esp", "qemu-slice6-serial.log", Duration::from_secs(35))?;
        metrics.qemu_runs += 1;
        let required = [
            "EXIT_BOOT_SERVICES: OK",
            "GDT_SEALED: OK limit=55",
            "M2B_PAGING_PAT: OK pat=0x7040600070106 cr0_wp=1",
            "CAP_PT_AUDIT: OK",
            "CPU_T8_SEAL: OK",
            "PCI_SEAL: OK",
            "ECAM_UNMAPPED: OK",
            "VTD_SEAL: OK units=1 tes_mask=0x1 deny_all_mask=0x1 ires_mask=0x1 igpu_bios_te=0 clflush=1",
            "DMAR_UNMAPPED: OK",
            "APIC_INIT: OK",
            "BLOCK_ADMIT: OK len=34 phase=RX expected_sum=16800",
            "KPTI_DOMAINS: OK",
            "RING3_FLAG_SCRUB: PASS",
            "RING3_TORN_COL: PASS",
            "RING3_HOSTILE_SUITE: PASS 25/25",
            "BEAT_RATE: 60/1",
            "BEAT 1: sum=16800 colB_ok=1 cpl=3",
            "BEAT 15: sum=16800 colB_ok=1 cpl=3",
            "BEAT_RATE_144: 144/1",
            "BEAT144 5: sum=16800 cpl=3",
            "OPTION_A_CHECK: PASS",
            "AVX2_T8_ENABLE: OK xcr0=0x7 xsave_sz=832 cr4_osxsave=1",
            "CLEAN_XSAVE_SEAL: OK mxcsr=0x9fc0 xstate_bv=0x7 s_ro=1",
            "KEDIT_LIVE_SWAP: PASS refused=6 v1_sum=16800 v2_sum=12448 ver=2",
            "AVX2_XRSTOR_ZERO_LEAK: PASS dom2_poison_mxcsr=0x1f80 dom1_ymm0_or=0 dom1_ymm15_or=0 dom1_mxcsr=0x9fc0",
            "AVX2_FTZ_DAZ_COMPUTE: PASS vpaddq_sum=1100 subnormal_out=0x0 norm_out=0x40800000 mxcsr=0x9fc0 cpl=3 ver=4",
            "SPURIOUS_IRQS: 0",
            "=== SLICE6 VALIDATOR KEDIT AVX2 KERNEL COMPLETE ===",
        ];
        let missing: Vec<&str> = required.iter().copied().filter(|m| !txt.contains(m)).collect();
        let q0_ok = missing.is_empty() && !txt.contains("FATAL");
        run_gated(&mut image_gate, q0_ok)?;
        if !q0_ok {
            return Err(format!("FAIL QEMU normal boot: missing {missing:?}\n{txt}"));
        }
        println!("PASS [QEMU Normal Boot] All 28 Slice-6 Validator + KEdit + AVX2/FTZ+DAZ + VT-d + Ring-3 KPTI markers verified (clean poweroff={exited}).");

        // Planted Fault #1: CR0.WP + W^X
        let _ = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-wp-fault", &["plant_wp_fault"], &cache_dir, &mut metrics,
        )?;
        let (t1, ex1) = run_qemu_once(lock, &out_dir, "esp-wp-fault", "qemu-wp-fault.log", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let q1_ok = t1.contains("PLANT_WP_FAULT: attempting illegal ring-0 write")
            && t1.contains("FATAL EXCEPTION vec=14 err=0x3")
            && !t1.contains("UNEXPECTED_SURVIVAL");
        run_gated(&mut image_gate, q1_ok)?;
        if !q1_ok {
            return Err(format!("FAIL QEMU Planted Fault #1 (WP):\n{t1}"));
        }
        println!("PASS [QEMU Planted Fault #1 — CR0.WP + W^X] Trapped #PF err=0x3 (clean={ex1}).");

        // Planted Fault #2: Per-Owner Column Isolation
        let _ = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-col-fault", &["plant_col_isolation_fault"], &cache_dir, &mut metrics,
        )?;
        let (t2, ex2) = run_qemu_once(lock, &out_dir, "esp-col-fault", "qemu-col-fault.log", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let q2_ok = t2.contains("PLANT_COL_ISOLATION_FAULT: attempting cross-caller read")
            && t2.contains("FATAL EXCEPTION vec=14 err=0x0")
            && !t2.contains("UNEXPECTED_SURVIVAL");
        run_gated(&mut image_gate, q2_ok)?;
        if !q2_ok {
            return Err(format!("FAIL QEMU Planted Fault #2 (Col Isolation):\n{t2}"));
        }
        println!("PASS [QEMU Planted Fault #2 — Column Isolation] Trapped #PF err=0x0 (clean={ex2}).");

        // Planted Fault #3: Post-Seal ECAM Unmap
        let _ = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-ecam-fault", &["plant_ecam_fault"], &cache_dir, &mut metrics,
        )?;
        let (t3, ex3) = run_qemu_once(lock, &out_dir, "esp-ecam-fault", "qemu-ecam-fault.log", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let q3_ok = t3.contains("PLANT_ECAM_FAULT: attempting post-seal ECAM read")
            && t3.contains("FATAL EXCEPTION vec=14 err=0x0")
            && !t3.contains("UNEXPECTED_SURVIVAL");
        run_gated(&mut image_gate, q3_ok)?;
        if !q3_ok {
            return Err(format!("FAIL QEMU Planted Fault #3 (Post-Seal ECAM):\n{t3}"));
        }
        println!("PASS [QEMU Planted Fault #3 — Post-Seal ECAM Unmap] Trapped #PF err=0x0 (clean={ex3}).");

        // Planted Fault #4: Sealed S_RO GDT Write
        let _ = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-gdt-fault", &["plant_gdt_ro_fault"], &cache_dir, &mut metrics,
        )?;
        let (t4, ex4) = run_qemu_once(lock, &out_dir, "esp-gdt-fault", "qemu-gdt-fault.log", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let q4_ok = t4.contains("PLANT_GDT_RO_FAULT: attempting illegal write to sealed S_RO GDT")
            && t4.contains("FATAL EXCEPTION vec=14 err=0x3")
            && !t4.contains("UNEXPECTED_SURVIVAL");
        run_gated(&mut image_gate, q4_ok)?;
        if !q4_ok {
            return Err(format!("FAIL QEMU Planted Fault #4 (Sealed S_RO GDT):\n{t4}"));
        }
        println!("PASS [QEMU Planted Fault #4 — Sealed S_RO GDT] Trapped #PF err=0x3 (clean={ex4}).");
        // Planted Fault #5: Post-Seal DMAR MMIO Unmap (wired into Verus image_gate! M1)
        let _ = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-dmar-fault", &["plant_dmar_fault"], &cache_dir, &mut metrics,
        )?;
        let (t5, ex5) = run_qemu_once(lock, &out_dir, "esp-dmar-fault", "qemu-dmar-fault.log", Duration::from_secs(20))?;
        metrics.qemu_runs += 1;
        let q5_ok = t5.contains("PLANT_DMAR_FAULT:")
            && t5.contains("FATAL EXCEPTION vec=14 err=0x0")
            && t5.contains("cr2=0xfed90000")
            && !t5.contains("UNEXPECTED_SURVIVAL");
        run_gated(&mut image_gate, q5_ok)?;
        if !q5_ok {
            return Err(format!("FAIL QEMU Planted Fault #5 (Post-Seal DMAR):\n{t5}"));
        }
        println!("PASS [QEMU Planted Fault #5 — Post-Seal DMAR Unmap] Trapped #PF err=0x0 cr2=0xfed90000 (clean={ex5}).");

        // Planted Fault #6: Sealed S_RO KPTI_CLEAN_XSAVE_PAGE Ring-0 Write Trap
        let _ = build_kernel_variant(
            lock, root, &out_dir, &rlibs, "esp-xsave-fault", &["plant_xsave_ro_fault"], &cache_dir, &mut metrics,
        )?;
        let (t6, ex6) = run_qemu_once(lock, &out_dir, "esp-xsave-fault", "qemu-xsave-fault.log", Duration::from_secs(25))?;
        metrics.qemu_runs += 1;
        let q6_ok = t6.contains("PLANT_XSAVE_RO_FAULT:")
            && t6.contains("FATAL EXCEPTION vec=14 err=0x3")
            && !t6.contains("UNEXPECTED_SURVIVAL");
        run_gated(&mut image_gate, q6_ok)?;
        if !q6_ok {
            return Err(format!("FAIL QEMU Planted Fault #6 (Sealed S_RO XSAVE):\n{t6}"));
        }
        println!("PASS [QEMU Planted Fault #6 — Sealed S_RO XSAVE] Trapped #PF err=0x3 (clean={ex6}).");
    } else {
        println!("=== [5/6] QEMU Suite Skipped (--no-qemu) ===");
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
    let publish_ok = can_publish(&source_gate, source_key, 1, &image_gate, final_efi_key, 1);
    println!(
        "  RELEASE GATE (Verus O(1) can_publish): source_slots={} (blocking={}), image_slots={} (blocking={}) -> PUBLISH={}",
        source_gate.slot_count(),
        source_gate.blocking_count(),
        image_gate.slot_count(),
        image_gate.blocking_count(),
        if publish_ok { "PERMITTED" } else { "BLOCKED" }
    );
    if !publish_ok {
        return Err("FAIL: Verus release_gate::can_publish BLOCKED publication!".into());
    }
    Ok(())
}

fn print_usage() {
    eprintln!(
        "Usage: createos-build [--lock <path>] <command>\n\
         Commands:\n\
         \x20 check-lock\n\
         \x20 self-test\n\
         \x20 prove\n\
         \x20 build [--no-qemu]\n\
         \x20 probe-m1b [--no-qemu]\n\
         \x20 spike-ring3 [--no-qemu]\n\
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

    let lock = ToolLock::load(&lock_path)?;

    match cmd {
        "check-lock" => {
            let errs = lock.check_all();
            if errs.is_empty() {
                println!("PASS: all locked tool SHA-256 hashes verified.");
                Ok(())
            } else {
                Err(errs.join("\n"))
            }
        }
        "self-test" => run_self_test(&lock),
        "prove" => run_pipeline(&lock, &root, true, false),
        "build" => {
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            run_pipeline(&lock, &root, false, !no_qemu)
        }
        "probe-m1b" => {
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            run_probe_m1b(&lock, &root, !no_qemu)
        }
        "spike-ring3" => {
            let no_qemu = rest.iter().any(|a| a == "--no-qemu");
            run_spike_ring3(&lock, &root, !no_qemu)
        }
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
