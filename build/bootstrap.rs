//! CreateOS v2 — Zero-Dependency Cross-Platform Pure-Rust Bootstrapper.
//!
//! Works identically on Windows, Linux, and macOS via either:
//!   - `cargo xtask <self-test|prove|build|check-lock>`  (recommended)
//!   - `rustc build/bootstrap.rs -o out/xtask && ./out/xtask <cmd>` (standalone)
//!
//! Zero Python, zero PowerShell, zero Bash, zero external crates.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::SystemTime;

fn exe_name(stem: &str) -> String {
    if cfg!(windows) {
        format!("{stem}.exe")
    } else {
        stem.to_string()
    }
}

fn find_repo_root() -> Result<PathBuf, String> {
    if let Ok(r) = env::var("CREATEOS_ROOT") {
        let p = PathBuf::from(r);
        if p.join("tools").join("tools.lock.json").exists() {
            return Ok(p);
        }
    }
    if let Ok(m) = env::var("CARGO_MANIFEST_DIR") {
        if let Some(parent) = Path::new(&m).parent() {
            if parent.join("tools").join("tools.lock.json").exists() {
                return Ok(parent.to_path_buf());
            }
        }
    }
    if let Ok(cwd) = env::current_dir() {
        let mut cur = Some(cwd.as_path());
        while let Some(d) = cur {
            if d.join("tools").join("tools.lock.json").exists() {
                return Ok(d.to_path_buf());
            }
            cur = d.parent();
        }
    }
    if let Ok(exe) = env::current_exe() {
        let mut cur = exe.parent();
        while let Some(d) = cur {
            if d.join("tools").join("tools.lock.json").exists() {
                return Ok(d.to_path_buf());
            }
            cur = d.parent();
        }
    }
    Err("could not locate CreateOS v2 repo root (tools/tools.lock.json)".into())
}

/// Minimal strict extractor for a string value of `"key": "value"` inside a named JSON section.
fn extract_json_str_after(text: &str, anchor: &str, key: &str) -> Result<String, String> {
    let start = text
        .find(anchor)
        .ok_or_else(|| format!("tools.lock.json missing section {anchor}"))?;
    let sub = &text[start + anchor.len()..];
    let pat = format!("\"{key}\"");
    let kpos = sub
        .find(&pat)
        .ok_or_else(|| format!("tools.lock.json missing key {key} after {anchor}"))?;
    let after_key = &sub[kpos + pat.len()..];
    let colon = after_key
        .find(':')
        .ok_or_else(|| format!("malformed JSON after {key}"))?;
    let after_colon = after_key[colon + 1..].trim_start();
    if !after_colon.starts_with('"') {
        return Err(format!("expected string value for {key}"));
    }
    let bytes = after_colon.as_bytes();
    let mut out = String::new();
    let mut i = 1usize;
    while i < bytes.len() {
        let c = bytes[i];
        i += 1;
        if c == b'"' {
            return Ok(out);
        }
        if c == b'\\' && i < bytes.len() {
            let esc = bytes[i];
            i += 1;
            match esc {
                b'\\' => out.push('\\'),
                b'"' => out.push('"'),
                b'/' => out.push('/'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                other => out.push(other as char),
            }
        } else {
            out.push(c as char);
        }
    }
    Err(format!("unterminated JSON string for {key}"))
}

fn newest_rs_mtime(dir: &Path) -> Result<SystemTime, String> {
    let mut newest = SystemTime::UNIX_EPOCH;
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let p = entry.path();
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if p.is_dir() {
            if name == "target" {
                continue;
            }
            let sub = newest_rs_mtime(&p)?;
            if sub > newest {
                newest = sub;
            }
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            if let Ok(mt) = fs::metadata(&p).and_then(|m| m.modified()) {
                if mt > newest {
                    newest = mt;
                }
            }
        }
    }
    Ok(newest)
}

fn run_checked(cmd: &mut Command, label: &str) -> Result<(), String> {
    let status = cmd
        .status()
        .map_err(|e| format!("failed to spawn {label}: {e}"))?;
    if !status.success() {
        return Err(format!("{label} exited with status {status}"));
    }
    Ok(())
}

fn expand_env_vars(raw: &str) -> Result<String, String> {
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while let Some(start) = rest.find("${") {
        out.push_str(&rest[..start]);
        let after = &rest[start + 2..];
        let end = after
            .find('}')
            .ok_or_else(|| format!("unclosed ${{...}} placeholder in {raw}"))?;
        let var = &after[..end];
        let val = env::var(var)
            .ok()
            .filter(|v| !v.is_empty())
            .ok_or_else(|| {
                format!(
                    "environment variable `{var}` is unset or empty (required by tools.lock.json; set `{var}`, create gitignored tools/tools.lock.local.json, or set CREATEOS_TOOLS_LOCK)"
                )
            })?;
        out.push_str(&val);
        rest = &after[end + 1..];
    }
    out.push_str(rest);
    Ok(out)
}

fn resolve_lock_path(root: &Path) -> PathBuf {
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

fn real_main() -> Result<i32, String> {
    let root = find_repo_root()?;
    let lock_path = resolve_lock_path(&root);
    let lock_txt = fs::read_to_string(&lock_path)
        .map_err(|e| format!("failed to read {}: {e}", lock_path.display()))?;

    let toolchain_name = extract_json_str_after(&lock_txt, "\"toolchain\"", "name")?;
    let rustc_path = PathBuf::from(expand_env_vars(&extract_json_str_after(&lock_txt, "\"rustc.exe\"", "path")?)?);
    let verus_host_dir = PathBuf::from(expand_env_vars(&extract_json_str_after(&lock_txt, "\"verus_host\"", "dir")?)?);
    let verus_host_exe = verus_host_dir.join(exe_name("verus"));

    let ver_out = root.join("out").join("build-verified");
    let eng_out = root.join("out").join("build-engine");
    let engine_exe = eng_out.join(exe_name("createos-build"));

    fs::create_dir_all(&ver_out).map_err(|e| e.to_string())?;
    fs::create_dir_all(&eng_out).map_err(|e| e.to_string())?;

    let needs_bootstrap = match fs::metadata(&engine_exe).and_then(|m| m.modified()) {
        Ok(exe_mtime) => {
            let newest_src = newest_rs_mtime(&root.join("build"))?;
            let lock_mtime = fs::metadata(&lock_path)
                .and_then(|m| m.modified())
                .unwrap_or(SystemTime::UNIX_EPOCH);
            newest_src > exe_mtime || lock_mtime > exe_mtime
        }
        Err(_) => true,
    };

    if needs_bootstrap {
        println!("=== Bootstrapping Pure-Rust + Verus Build Engine (zero shell scripts) ===");
        for crate_name in ["release_gate", "cost_gate", "ecs_graph"] {
            let src = root
                .join("build")
                .join("verified")
                .join(format!("{crate_name}.rs"));
            let vir = ver_out.join(format!("{crate_name}.vir"));
            let rlib = ver_out.join(format!("lib{crate_name}.rlib"));
            let mut cmd = Command::new(&verus_host_exe);
            cmd.env("RUSTUP_TOOLCHAIN", &toolchain_name)
                .arg(&src)
                .args(["--crate-name", crate_name, "--crate-type", "lib", "--triggers-mode", "silent"])
                .arg("--export")
                .arg(&vir)
                .args(["--compile", "-C", "overflow-checks=on", "-C", "opt-level=2", "-o"])
                .arg(&rlib);
            run_checked(&mut cmd, &format!("verus-host build/verified/{crate_name}.rs"))?;
        }

        let mut cmd = Command::new(&rustc_path);
        cmd.env("RUSTUP_TOOLCHAIN", &toolchain_name)
            .args([
                "--edition", "2021",
                "-C", "overflow-checks=on",
                "-C", "opt-level=2",
                "-D", "warnings",
                "--extern",
            ])
            .arg(format!("ecs_graph={}", ver_out.join("libecs_graph.rlib").display()))
            .arg("--extern")
            .arg(format!("release_gate={}", ver_out.join("librelease_gate.rlib").display()))
            .arg("--extern")
            .arg(format!("cost_gate={}", ver_out.join("libcost_gate.rlib").display()))
            .arg("-L")
            .arg(format!("dependency={}", verus_host_dir.display()))
            .arg(root.join("build").join("src").join("main.rs"))
            .arg("-o")
            .arg(&engine_exe);
        run_checked(&mut cmd, "rustc build/src/main.rs")?;
    }

    let mut fwd_args: Vec<String> = env::args().skip(1).collect();
    if fwd_args.is_empty() {
        fwd_args.push("build".into());
    }

    let status = Command::new(&engine_exe)
        .env("CREATEOS_ROOT", &root)
        .args(&fwd_args)
        .status()
        .map_err(|e| format!("failed to run {}: {e}", engine_exe.display()))?;

    Ok(status.code().unwrap_or(1))
}

fn main() {
    match real_main() {
        Ok(code) => process::exit(code),
        Err(e) => {
            eprintln!("BOOTSTRAP ERROR: {e}");
            process::exit(1);
        }
    }
}
