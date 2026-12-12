//! CreateOS v2 — Hardened Job Runner, Atomic Content-Addressed Cache,
//! Hard Timeout / Clean Kill, and Compiler `.d` Depfile Enforcement (R3 / Section 2.7).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use crate::json_lock::ToolLock;
use crate::sha256::{sha256_bytes, sha256_file, to_hex, Sha256};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

// ===========================================================================
// Hard Timeout Process Execution (zero pipe deadlock, clean kill on timeout)
// ===========================================================================

#[derive(Debug, Clone)]
pub struct ProcOutput {
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub stdout: String,
    pub stderr: String,
    pub elapsed_ms: u64,
}

// Keep the existing tree walk for descendants created before job assignment.
// A restricted host may deny taskkill /T even for our own children. In that
// case a grandchild can keep the output pipes open long after child.kill().
// The job is used only for cleanup, never to accept a timed-out result.
#[cfg(windows)]
mod timeout_job {
    use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle, RawHandle};
    use std::ptr::null;

    #[link(name = "kernel32")]
    extern "system" {
        fn CreateJobObjectW(attributes: *const std::ffi::c_void, name: *const u16) -> RawHandle;
        fn AssignProcessToJobObject(job: RawHandle, process: RawHandle) -> i32;
        fn TerminateJobObject(job: RawHandle, code: u32) -> i32;
    }

    pub fn attach(child: &std::process::Child) -> Option<OwnedHandle> {
        // SAFETY: null selects default attributes and an unnamed job. The
        // non-null handle is fresh, owned exactly once, and not inherited.
        unsafe {
            let raw = CreateJobObjectW(null(), null());
            if raw.is_null() {
                return None;
            }
            let job = OwnedHandle::from_raw_handle(raw);
            (AssignProcessToJobObject(job.as_raw_handle(), child.as_raw_handle()) != 0)
                .then_some(job)
        }
    }

    pub fn stop(job: &OwnedHandle) {
        // SAFETY: the borrow keeps this runner's private job open for the call.
        unsafe { TerminateJobObject(job.as_raw_handle(), 1); }
    }
}

fn kill_process_tree(pid: u32) {
    #[cfg(windows)]
    {
        let _ = Command::new("taskkill")
            .args(["/F", "/T", "/PID", &pid.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    #[cfg(not(windows))]
    {
        let _ = pid;
    }
}

pub fn run_command_with_timeout(
    exe: &Path,
    args: &[String],
    cwd: Option<&Path>,
    env_overrides: &[(&str, &str)],
    timeout: Duration,
) -> Result<ProcOutput, String> {
    let mut cmd = Command::new(exe);
    cmd.args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    // Scrub ambient solver/compiler/linker hijacking environment variables before applying explicit pins.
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
    for (k, v) in env_overrides {
        cmd.env(k, v);
    }

    let start = Instant::now();
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to spawn {}: {e}", exe.display()))?;
    let child_pid = child.id();
    #[cfg(windows)]
    let job = timeout_job::attach(&child);
    let stop_tree = || {
        kill_process_tree(child_pid);
        #[cfg(windows)]
        if let Some(job) = &job {
            timeout_job::stop(job);
        }
    };

    let mut out_pipe = child.stdout.take();
    let mut err_pipe = child.stderr.take();

    let t_out = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = out_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let t_err = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = err_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });

    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= timeout {
                    timed_out = true;
                    stop_tree();
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                stop_tree();
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("try_wait failed: {e}"));
            }
        }
    };

    let stdout_bytes = t_out.join().unwrap_or_default();
    let stderr_bytes = t_err.join().unwrap_or_default();
    let elapsed_ms = start.elapsed().as_millis() as u64;

    Ok(ProcOutput {
        exit_code: status.and_then(|s| s.code()),
        timed_out,
        stdout: String::from_utf8_lossy(&stdout_bytes).into_owned(),
        stderr: String::from_utf8_lossy(&stderr_bytes).into_owned(),
        elapsed_ms,
    })
}

// ===========================================================================
// Path Normalization & Compiler `.d` Depfile Enforcement (Making Rule R3)
// ===========================================================================

pub fn normalize_path_key(p: &Path) -> String {
    let abs = fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let mut s = abs.to_string_lossy().replace('\\', "/");
    if let Some(stripped) = s.strip_prefix("//?/") {
        s = stripped.to_string();
    }
    s.to_ascii_lowercase()
}

/// Parse a rustc/Makefile `.d` depfile into `(targets, deps)`.
/// Handles escaped spaces (`\ `), line continuations (`\` + newline), and Windows drive letters (`C:\...`).
pub fn parse_depfile(text: &str) -> Result<(Vec<String>, Vec<String>), String> {
    // Join line continuations
    let unfolded = text.replace("\\\r\n", " ").replace("\\\n", " ");
    let mut targets = Vec::new();
    let mut deps = Vec::new();

    for raw_line in unfolded.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        // Find the `:` separating target from deps (skip Windows drive letter `X:` at index 1 or after space)
        let bytes = line.as_bytes();
        let mut colon_idx = None;
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b':' {
                let is_drive = i > 0
                    && bytes[i - 1].is_ascii_alphabetic()
                    && (i == 1 || bytes[i - 2] == b' ')
                    && i + 1 < bytes.len()
                    && (bytes[i + 1] == b'\\' || bytes[i + 1] == b'/');
                if !is_drive {
                    colon_idx = Some(i);
                    break;
                }
            }
            i += 1;
        }
        let cidx = match colon_idx {
            Some(x) => x,
            None => continue,
        };
        let lhs = line[..cidx].trim();
        let rhs = line[cidx + 1..].trim();
        if !lhs.is_empty() {
            targets.push(lhs.to_string());
        }
        // Tokenize rhs respecting `\ ` escaped spaces
        let rb = rhs.as_bytes();
        let mut cur = String::new();
        let mut j = 0;
        while j < rb.len() {
            if rb[j] == b'\\' && j + 1 < rb.len() && rb[j + 1] == b' ' {
                cur.push(' ');
                j += 2;
            } else if rb[j].is_ascii_whitespace() {
                if !cur.is_empty() {
                    deps.push(std::mem::take(&mut cur));
                }
                j += 1;
            } else {
                cur.push(rb[j] as char);
                j += 1;
            }
        }
        if !cur.is_empty() {
            deps.push(cur);
        }
    }
    Ok((targets, deps))
}

/// Enforce R3: every read recorded in `.d` that resides inside `repo_root` MUST be in `declared_inputs`.
/// Returns list of undeclared repo-internal reads (empty = PASS).
pub fn verify_depfile_reads(
    depfile_path: &Path,
    repo_root: &Path,
    declared_inputs: &[PathBuf],
) -> Result<Vec<String>, String> {
    let text = fs::read_to_string(depfile_path)
        .map_err(|e| format!("missing/unreadable .d depfile {}: {e}", depfile_path.display()))?;
    let (_targets, deps) = parse_depfile(&text)?;
    let _ = repo_root;
    let mut allowed: BTreeSet<String> = BTreeSet::new();
    for p in declared_inputs {
        allowed.insert(normalize_path_key(p));
    }

    // HIGH-4: Reject ANY `.d` read not in `declared_inputs` — including out-of-repo `#[path = "..."]`!
    let mut undeclared = Vec::new();
    for d in deps {
        let p = PathBuf::from(&d);
        let norm = normalize_path_key(&p);
        if !allowed.contains(&norm) {
            undeclared.push(d);
        }
    }
    Ok(undeclared)
}

// ===========================================================================
// Scoped Recipe Keys, Canonical All-Output Hashing & Atomic Cache Store
// ===========================================================================

/// Compute a scoped per-job recipe key.
/// Includes job name, tool SHA-256s, canonical args, and sorted declared input hashes.
/// NEVER includes raw OS environment variables!
pub fn compute_recipe_key(
    schema_tag: &str,
    job_name: &str,
    tool_hashes: &BTreeMap<String, String>,
    canonical_args: &[String],
    declared_inputs: &[(String, PathBuf)],
) -> Result<String, String> {
    let mut h = Sha256::new();
    h.update(b"createos-v2-ecs-cache-v1\0");
    h.update(schema_tag.as_bytes());
    h.update(b"\0JOB:");
    h.update(job_name.as_bytes());
    h.update(b"\0TOOLS:");
    for (k, v) in tool_hashes {
        h.update(k.as_bytes());
        h.update(b"=");
        h.update(v.as_bytes());
        h.update(b"\0");
    }
    h.update(b"ARGS:");
    for a in canonical_args {
        h.update(a.as_bytes());
        h.update(b"\0");
    }
    h.update(b"INPUTS:");
    let mut sorted_inputs: Vec<(&str, &Path)> = declared_inputs
        .iter()
        .map(|(label, p)| (label.as_str(), p.as_path()))
        .collect();
    sorted_inputs.sort_by(|a, b| a.0.cmp(b.0));
    for (label, p) in sorted_inputs {
        let fh = sha256_file(p)
            .map_err(|e| format!("cannot hash declared input `{label}` ({}): {e}", p.display()))?;
        h.update(label.as_bytes());
        h.update(b"=");
        h.update(fh.as_bytes());
        h.update(b"\0");
    }
    Ok(h.finalize_hex())
}

/// Compute a canonical fingerprint over ALL declared outputs in sorted name order.
/// Swapping two outputs or changing any byte of any output changes the combined hash!
pub fn compute_outputs_digest(outputs: &[(String, PathBuf)]) -> Result<String, String> {
    let mut sorted: Vec<(&str, &Path)> = outputs
        .iter()
        .map(|(name, p)| (name.as_str(), p.as_path()))
        .collect();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    let mut h = Sha256::new();
    h.update(b"createos-v2-outputs-v1\0");
    for (name, p) in sorted {
        let meta = fs::metadata(p)
            .map_err(|e| format!("missing expected output `{name}` ({}): {e}", p.display()))?;
        let fh = sha256_file(p)
            .map_err(|e| format!("cannot hash output `{name}` ({}): {e}", p.display()))?;
        h.update(name.as_bytes());
        h.update(b":");
        h.update(meta.len().to_string().as_bytes());
        h.update(b":");
        h.update(fh.as_bytes());
        h.update(b"\0");
    }
    Ok(h.finalize_hex())
}

/// Strict line-based manifest format:
///   key=<cache_key>
///   outputs_digest=<combined_sha256>
///   log_sha256=<sha256>
///   out=<name>|<size>|<sha256>
pub fn try_restore_cache(
    cache_dir: &Path,
    cache_key: &str,
    expected_outputs: &[(String, PathBuf)],
) -> Option<(String, String)> {
    let allow_cache = std::env::var_os("CREATEOS_FRESH_BUILD").is_none();
    try_restore_cache_ex(cache_dir, cache_key, expected_outputs, allow_cache)
}

pub fn try_restore_cache_ex(
    cache_dir: &Path,
    cache_key: &str,
    expected_outputs: &[(String, PathBuf)],
    allow_cache: bool,
) -> Option<(String, String)> {
    if !allow_cache {
        return None;
    }
    let entry_dir = cache_dir.join(cache_key);
    let manifest_path = entry_dir.join("manifest.txt");
    let log_path = entry_dir.join("log.txt");
    if !manifest_path.exists() || !log_path.exists() {
        return None;
    }

    let manifest = fs::read_to_string(&manifest_path).ok()?;
    let mut m_key = None;
    let mut m_out_digest = None;
    let mut m_log_sha = None;
    let mut m_outs: BTreeMap<String, (u64, String)> = BTreeMap::new();

    for line in manifest.lines() {
        if let Some(v) = line.strip_prefix("key=") {
            m_key = Some(v.to_string());
        } else if let Some(v) = line.strip_prefix("outputs_digest=") {
            m_out_digest = Some(v.to_string());
        } else if let Some(v) = line.strip_prefix("log_sha256=") {
            m_log_sha = Some(v.to_string());
        } else if let Some(v) = line.strip_prefix("out=") {
            let parts: Vec<&str> = v.split('|').collect();
            if parts.len() != 3 {
                return None;
            }
            let sz = parts[1].parse::<u64>().ok()?;
            m_outs.insert(parts[0].to_string(), (sz, parts[2].to_string()));
        } else if !line.trim().is_empty() {
            return None;
        }
    }

    // Reject foreign-folder / tampered key
    if m_key.as_deref() != Some(cache_key) {
        return None;
    }
    let out_digest = m_out_digest?;
    // Verify log integrity
    let actual_log_sha = sha256_file(&log_path).ok()?;
    if m_log_sha.as_deref() != Some(actual_log_sha.as_str()) {
        return None;
    }

    // Verify exact output set cardinality (reject missing or extra cached outputs)
    if m_outs.len() != expected_outputs.len() {
        return None;
    }

    let mut cached_pairs: Vec<(String, PathBuf)> = Vec::with_capacity(expected_outputs.len());
    for (name, _dest) in expected_outputs {
        let (exp_sz, exp_sha) = m_outs.get(name)?;
        let cached_file = entry_dir.join(name);
        let meta = fs::metadata(&cached_file).ok()?;
        if meta.len() != *exp_sz {
            return None;
        }
        let act_sha = sha256_file(&cached_file).ok()?;
        if act_sha != *exp_sha {
            return None;
        }
        cached_pairs.push((name.clone(), cached_file));
    }

    // Recompute combined canonical outputs digest to defeat swapped-output forgery
    let recomputed = compute_outputs_digest(&cached_pairs).ok()?;
    if recomputed != out_digest {
        return None;
    }

    // Copy verified outputs to destinations atomically (write temp + rename)
    for (name, dest) in expected_outputs {
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).ok()?;
        }
        let src = entry_dir.join(name);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dest = dest.with_extension(format!("tmp.{}.{}", std::process::id(), seq));
        fs::copy(&src, &tmp_dest).ok()?;
        let _ = fs::remove_file(dest);
        fs::rename(&tmp_dest, dest).ok()?;
    }

    let log_txt = fs::read_to_string(&log_path).ok()?;
    Some((log_txt, out_digest))
}

/// Atomically commit verified outputs + manifest into `<cache_dir>/<cache_key>`.
pub fn commit_cache_atomic(
    cache_dir: &Path,
    cache_key: &str,
    outputs: &[(String, PathBuf)],
    log_txt: &str,
) -> Result<String, String> {
    fs::create_dir_all(cache_dir)
        .map_err(|e| format!("failed to create cache dir {}: {e}", cache_dir.display()))?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = cache_dir.join(format!(".tmp.{}.{}.{}", cache_key, std::process::id(), seq));
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("failed to create temp cache dir: {e}"))?;

    let mut manifest = String::new();
    manifest.push_str(&format!("key={cache_key}\n"));

    let mut staged: Vec<(String, PathBuf)> = Vec::with_capacity(outputs.len());
    let mut sorted_outs: Vec<(&str, &Path)> = outputs
        .iter()
        .map(|(n, p)| (n.as_str(), p.as_path()))
        .collect();
    sorted_outs.sort_by(|a, b| a.0.cmp(b.0));

    for (name, src) in &sorted_outs {
        let dst = tmp_dir.join(name);
        fs::copy(src, &dst)
            .map_err(|e| format!("failed to stage cache artifact `{name}`: {e}"))?;
        staged.push(((*name).to_string(), dst));
    }

    let outputs_digest = compute_outputs_digest(&staged)?;
    let log_sha = to_hex(&sha256_bytes(log_txt.as_bytes()));
    fs::write(tmp_dir.join("log.txt"), log_txt.as_bytes())
        .map_err(|e| format!("failed to write cache log: {e}"))?;

    manifest.push_str(&format!("outputs_digest={outputs_digest}\n"));
    manifest.push_str(&format!("log_sha256={log_sha}\n"));
    for (name, staged_path) in &staged {
        let sz = fs::metadata(staged_path)
            .map_err(|e| format!("failed to stat staged `{name}`: {e}"))?
            .len();
        let fh = sha256_file(staged_path)
            .map_err(|e| format!("failed to hash staged `{name}`: {e}"))?;
        manifest.push_str(&format!("out={name}|{sz}|{fh}\n"));
    }
    fs::write(tmp_dir.join("manifest.txt"), manifest.as_bytes())
        .map_err(|e| format!("failed to write cache manifest: {e}"))?;

    let final_dir = cache_dir.join(cache_key);
    if final_dir.exists() {
        let _ = fs::remove_dir_all(&final_dir);
    }
    if let Err(e) = fs::rename(&tmp_dir, &final_dir) {
        let _ = fs::remove_dir_all(&tmp_dir);
        return Err(format!("atomic cache rename failed: {e}"));
    }
    Ok(outputs_digest)
}

// ===========================================================================
// Verus Proof Runner (verus_core & verus_host) with Atomic Cache & Count Gate
// ===========================================================================

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct VerusRunResult {
    pub ok: bool,
    pub cache_hit: bool,
    pub timed_out: bool,
    pub exit_code: Option<i32>,
    pub verified_count: usize,
    pub error_count: usize,
    pub outputs_digest: String,
    pub log: String,
    pub elapsed_ms: u64,
}

pub fn parse_verus_counts(log: &str) -> Option<(usize, usize)> {
    let mut last = None;
    for line in log.lines() {
        if let Some(pos) = line.find("verification results::") {
            let tail = &line[pos + "verification results::".len()..];
            let tokens: Vec<&str> = tail.split_whitespace().collect();
            if tokens.len() >= 4
                && tokens[1].starts_with("verified")
                && tokens[3].starts_with("error")
            {
                if let (Ok(v), Ok(e)) = (tokens[0].parse::<usize>(), tokens[2].parse::<usize>()) {
                    last = Some((v, e));
                }
            }
        }
    }
    last
}

/// Strict SMT rejection check (Fable Bug 4): rejects ok runs, timeouts, exit_code == 0,
/// unparseable / missing-import / syntax failures (no `verification results::`), and checks
/// optional exact `0 verified, 1 errors` + expected function/diagnostic marker.
pub fn is_genuine_smt_rejection_for(
    r: &VerusRunResult,
    expected_marker: Option<&str>,
    require_exact_zero_one: bool,
) -> bool {
    if r.ok || r.timed_out || r.exit_code == Some(0) || r.log.starts_with("TIMEOUT") {
        return false;
    }
    let Some((v, e)) = parse_verus_counts(&r.log) else {
        return false;
    };
    if require_exact_zero_one {
        if v != 0 || e != 1 {
            return false;
        }
    } else if e < 1 {
        return false;
    }
    let has_smt_diag = r.log.contains("assertion failed")
        || r.log.contains("postcondition not satisfied")
        || r.log.contains("precondition not satisfied")
        || r.log.contains("requires not satisfied")
        || r.log.contains("ensures not satisfied")
        || r.log.contains("invariant not satisfied")
        || r.log.contains("decreases not satisfied")
        || r.log.contains("possible arithmetic underflow/overflow")
        || r.log.contains("recommendation not met");
    if !(r.log.contains("error:") && has_smt_diag) {
        return false;
    }
    if let Some(marker) = expected_marker {
        if !r.log.contains(marker) {
            return false;
        }
    }
    true
}

pub fn is_genuine_smt_rejection(r: &VerusRunResult) -> bool {
    is_genuine_smt_rejection_for(r, None, false)
}

pub fn prove_verus_crate(
    lock: &ToolLock,
    mode: &str, // "core" or "host"
    crate_name: &str,
    rs_file: &Path,
    out_dir: &Path,
    cache_dir: &Path,
    imports: &[(String, PathBuf, Option<PathBuf>)],
    export_vir: bool,
    compile_rlib: bool,
    min_verified: usize,
    timeout: Duration,
) -> Result<VerusRunResult, String> {
    let allow_cache = std::env::var_os("CREATEOS_FRESH_BUILD").is_none();
    prove_verus_crate_ex(
        lock,
        mode,
        crate_name,
        rs_file,
        out_dir,
        cache_dir,
        imports,
        export_vir,
        compile_rlib,
        min_verified,
        timeout,
        allow_cache,
        true,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_verus_crate_ex(
    lock: &ToolLock,
    mode: &str, // "core" or "host"
    crate_name: &str,
    rs_file: &Path,
    out_dir: &Path,
    cache_dir: &Path,
    imports: &[(String, PathBuf, Option<PathBuf>)],
    export_vir: bool,
    compile_rlib: bool,
    min_verified: usize,
    timeout: Duration,
    allow_cache: bool,
    commit_cache: bool,
    num_threads: Option<usize>,
) -> Result<VerusRunResult, String> {
    let t_req = Instant::now();
    let (_verus_dir, verus_files) = match mode {
        "core" => (&lock.verus_core_dir, &lock.verus_core_files),
        "host" => (&lock.verus_host_dir, &lock.verus_host_files),
        other => return Err(format!("unknown verus mode `{other}`")),
    };
    let verus_exe = verus_files
        .get("verus.exe")
        .ok_or_else(|| format!("tools.lock missing verus_{mode}/verus.exe"))?
        .path
        .clone();

    let mut tool_hashes: BTreeMap<String, String> = BTreeMap::new();
    tool_hashes.insert("rustc.exe".into(), lock.rustc_exe()?.sha256.clone());
    tool_hashes.insert("sysroot_closure".into(), lock.sysroot_closure_sha256.clone());
    for (k, v) in verus_files {
        tool_hashes.insert(format!("verus_{mode}/{k}"), v.sha256.clone());
    }

    let mut canonical_args = vec![
        format!("mode={mode}"),
        format!("crate={crate_name}"),
        format!("export={export_vir}"),
        format!("compile={compile_rlib}"),
    ];
    let mut declared_inputs: Vec<(String, PathBuf)> = vec![("src".into(), rs_file.to_path_buf())];
    for (imp_name, vir_p, rlib_opt) in imports {
        declared_inputs.push((format!("imp_vir:{imp_name}"), vir_p.clone()));
        if let Some(rp) = rlib_opt {
            declared_inputs.push((format!("imp_rlib:{imp_name}"), rp.clone()));
        }
    }

    let mut expected_outputs: Vec<(String, PathBuf)> = Vec::new();
    let vir_out = out_dir.join(format!("{crate_name}.vir"));
    let rlib_out = out_dir.join(format!("lib{crate_name}.rlib"));
    if export_vir {
        expected_outputs.push((format!("{crate_name}.vir"), vir_out.clone()));
    }
    if compile_rlib {
        expected_outputs.push((format!("lib{crate_name}.rlib"), rlib_out.clone()));
    }

    if mode == "core" && compile_rlib {
        canonical_args.push("target_flags=no_sse_no_vec_abort_opt2".into());
    } else if compile_rlib {
        canonical_args.push("target_flags=host_overflow_opt2".into());
    }
    let schema = if let Some(nt) = num_threads {
        canonical_args.push(format!("num_threads={nt}"));
        "verus-prove-v3"
    } else {
        "verus-prove-v2"
    };

    let job_name = format!("verus:{mode}:{crate_name}");
    let cache_key = compute_recipe_key(
        schema,
        &job_name,
        &tool_hashes,
        &canonical_args,
        &declared_inputs,
    )?;

    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create out_dir {}: {e}", out_dir.display()))?;

    if let Some((log, out_digest)) = try_restore_cache_ex(cache_dir, &cache_key, &expected_outputs, allow_cache) {
        if let Some((v, e)) = parse_verus_counts(&log) {
            if e == 0 && v >= min_verified {
                return Ok(VerusRunResult {
                    ok: true,
                    cache_hit: true,
                    timed_out: false,
                    exit_code: Some(0),
                    verified_count: v,
                    error_count: e,
                    outputs_digest: out_digest,
                    log,
                    elapsed_ms: t_req.elapsed().as_millis() as u64,
                });
            }
        }
    }

    let mut cmd_args: Vec<String> = vec![
        "--sysroot".into(),
        lock.sysroot_dir.to_string_lossy().into_owned(),
        rs_file.to_string_lossy().into_owned(),
        "--crate-name".into(),
        crate_name.into(),
        "--crate-type".into(),
        "lib".into(),
        "--triggers-mode".into(),
        "silent".into(),
    ];
    if let Some(nt) = num_threads {
        cmd_args.push("--num-threads".into());
        cmd_args.push(nt.to_string());
    }
    let mut dep_dirs: Vec<PathBuf> = Vec::new();
    for (imp_name, vir_p, rlib_opt) in imports {
        cmd_args.push("--import".into());
        cmd_args.push(format!("{imp_name}={}", vir_p.display()));
        if let Some(rp) = rlib_opt {
            cmd_args.push("--extern".into());
            cmd_args.push(format!("{imp_name}={}", rp.display()));
            if let Some(parent) = rp.parent() {
                let pb = parent.to_path_buf();
                if !dep_dirs.contains(&pb) {
                    dep_dirs.push(pb);
                }
            }
        }
    }
    for dd in &dep_dirs {
        cmd_args.push("-L".into());
        cmd_args.push(format!("dependency={}", dd.display()));
    }
    if export_vir {
        cmd_args.push("--export".into());
        cmd_args.push(vir_out.to_string_lossy().into_owned());
    }
    if compile_rlib {
        cmd_args.push("--compile".into());
        cmd_args.push("-C".into());
        cmd_args.push("overflow-checks=on".into());
        cmd_args.push("-C".into());
        cmd_args.push("opt-level=2".into());
        if mode == "core" {
            cmd_args.extend(
                [
                    "-C", "panic=abort",
                    "-C", "target-feature=-sse,-sse2",
                    "-C", "no-vectorize-loops",
                    "-C", "no-vectorize-slp",
                ]
                .iter()
                .map(|s| (*s).to_string()),
            );
        }
        cmd_args.push("-o".into());
        cmd_args.push(rlib_out.to_string_lossy().into_owned());
    }

    let z3_path = if mode == "core" {
        lock.z3_exe()?.path.to_string_lossy().into_owned()
    } else {
        lock.z3_host_exe()?.path.to_string_lossy().into_owned()
    };
    let res = run_command_with_timeout(
        &verus_exe,
        &cmd_args,
        Some(out_dir),
        &[
            ("RUSTUP_TOOLCHAIN", &lock.toolchain_name),
            ("VERUS_Z3_PATH", &z3_path),
        ],
        timeout,
    )?;

    let combined = format!("{}{}", res.stdout, res.stderr);
    if res.timed_out {
        return Ok(VerusRunResult {
            ok: false,
            cache_hit: false,
            timed_out: true,
            exit_code: None,
            verified_count: 0,
            error_count: 1,
            outputs_digest: String::new(),
            log: format!("TIMEOUT after {}ms\n{}", res.elapsed_ms, combined),
            elapsed_ms: res.elapsed_ms,
        });
    }

    let (v, e) = parse_verus_counts(&combined).unwrap_or((0, 1));
    let ok = res.exit_code == Some(0) && e == 0 && v >= min_verified;

    if ok {
        let out_digest = if commit_cache {
            commit_cache_atomic(cache_dir, &cache_key, &expected_outputs, &combined)?
        } else {
            compute_outputs_digest(&expected_outputs)?
        };
        Ok(VerusRunResult {
            ok: true,
            cache_hit: false,
            timed_out: false,
            exit_code: res.exit_code,
            verified_count: v,
            error_count: e,
            outputs_digest: out_digest,
            log: combined,
            elapsed_ms: res.elapsed_ms,
        })
    } else {
        Ok(VerusRunResult {
            ok: false,
            cache_hit: false,
            timed_out: false,
            exit_code: res.exit_code,
            verified_count: v,
            error_count: if e == 0 { 1 } else { e },
            outputs_digest: String::new(),
            log: combined,
            elapsed_ms: res.elapsed_ms,
        })
    }
}

// ===========================================================================
// Hardened rustc Compile with Mandatory `.d` Depfile Enforcement (R3)
// ===========================================================================

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct RustcRunResult {
    pub ok: bool,
    pub cache_hit: bool,
    pub outputs_digest: String,
    pub undeclared_reads: Vec<String>,
    pub log: String,
    pub elapsed_ms: u64,
}

pub fn compile_rustc_with_depfile(
    lock: &ToolLock,
    repo_root: &Path,
    job_name: &str,
    src_file: &Path,
    extra_declared_inputs: &[PathBuf],
    rustc_args: &[String],
    outputs: &[(String, PathBuf)],
    depfile_path: &Path,
    cache_dir: &Path,
    timeout: Duration,
) -> Result<RustcRunResult, String> {
    let mut tool_hashes: BTreeMap<String, String> = BTreeMap::new();
    tool_hashes.insert("rustc.exe".into(), lock.rustc_exe()?.sha256.clone());
    tool_hashes.insert("sysroot_closure".into(), lock.sysroot_closure_sha256.clone());
    tool_hashes.insert("rust-lld.exe".into(), lock.lld_exe()?.sha256.clone());

    let mut declared_inputs_labeled: Vec<(String, PathBuf)> =
        vec![("src".into(), src_file.to_path_buf())];
    let mut all_declared_paths: Vec<PathBuf> = vec![src_file.to_path_buf()];
    for (idx, p) in extra_declared_inputs.iter().enumerate() {
        declared_inputs_labeled.push((format!("dep_{idx}"), p.clone()));
        all_declared_paths.push(p.clone());
    }

    let cache_key = compute_recipe_key(
        "rustc-depfile-v3",
        job_name,
        &tool_hashes,
        rustc_args,
        &declared_inputs_labeled,
    )?;

    if let Some((log, out_digest)) = try_restore_cache(cache_dir, &cache_key, outputs) {
        return Ok(RustcRunResult {
            ok: true,
            cache_hit: true,
            outputs_digest: out_digest,
            undeclared_reads: Vec::new(),
            log,
            elapsed_ms: 0,
        });
    }

    if let Some(p) = depfile_path.parent() {
        let _ = fs::create_dir_all(p);
    }
    let _ = fs::remove_file(depfile_path);

    // Primary output is always outputs[0]
    let primary_out = outputs
        .first()
        .ok_or_else(|| "compile_rustc_with_depfile requires at least one output".to_string())?;
    if let Some(p) = primary_out.1.parent() {
        let _ = fs::create_dir_all(p);
    }
    let _ = fs::remove_file(&primary_out.1);

    let mut cmd_args = vec![
        "--sysroot".into(),
        lock.sysroot_dir.to_string_lossy().into_owned(),
    ];
    cmd_args.extend(rustc_args.iter().cloned());
    cmd_args.push(format!(
        "--emit=dep-info={},link={}",
        depfile_path.display(),
        primary_out.1.display()
    ));
    cmd_args.push(src_file.to_string_lossy().into_owned());

    let emitted_d = depfile_path.to_path_buf();

    let res = run_command_with_timeout(
        &lock.rustc_exe()?.path,
        &cmd_args,
        None,
        &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
        timeout,
    )?;

    let combined = format!("{}{}", res.stdout, res.stderr);
    if res.timed_out || res.exit_code != Some(0) {
        return Ok(RustcRunResult {
            ok: false,
            cache_hit: false,
            outputs_digest: String::new(),
            undeclared_reads: Vec::new(),
            log: if res.timed_out {
                format!("TIMEOUT after {}ms\n{}", res.elapsed_ms, combined)
            } else {
                combined
            },
            elapsed_ms: res.elapsed_ms,
        });
    }

    if !emitted_d.exists() {
        return Err(format!(
            "R3 VIOLATION: rustc did not emit depfile {}",
            emitted_d.display()
        ));
    }
    // depfile already emitted directly to depfile_path

    // Enforce R3: zero undeclared repo-internal reads!
    let undeclared = verify_depfile_reads(&emitted_d, repo_root, &all_declared_paths)?;
    if !undeclared.is_empty() {
        // NEVER cache a job with undeclared reads!
        return Ok(RustcRunResult {
            ok: false,
            cache_hit: false,
            outputs_digest: String::new(),
            undeclared_reads: undeclared,
            log: combined,
            elapsed_ms: res.elapsed_ms,
        });
    }

    let out_digest = commit_cache_atomic(cache_dir, &cache_key, outputs, &combined)?;
    Ok(RustcRunResult {
        ok: true,
        cache_hit: false,
        outputs_digest: out_digest,
        undeclared_reads: Vec::new(),
        log: combined,
        elapsed_ms: res.elapsed_ms,
    })
}
