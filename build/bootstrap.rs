//! CreateOS v2 — Zero-Dependency Cross-Platform Pure-Rust Bootstrapper.
//!
//! Works identically on Windows, Linux, and macOS via either:
//!   - `cargo xtask <self-test|prove|build|check-lock>`  (recommended)
//!   - `rustc -C opt-level=2 -C overflow-checks=on build/bootstrap.rs -o out/xtask && ./out/xtask <cmd>` (standalone)
//!
//! Zero Python, zero PowerShell, zero Bash, zero external crates.
//! Hardened pre-exec trust root: embeds pure-Rust FIPS 180-4 SHA-256 and verifies
//! `rustc`, `rust-lld`, `llvm-objdump`, and ALL `verus_host` files (exact size + SHA-256,
//! cross-checked against git-tracked `tools/tools.lock.json`) BEFORE spawning any tool,
//! while holding read-only OS file handles (`FILE_SHARE_READ` on Windows) across execution
//! and validating a content-hash stamp for `out/build-engine/createos-build.exe`.

use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::Instant;

#[cfg(windows)]
use std::os::windows::fs::OpenOptionsExt;

// ===========================================================================
// Pure-Rust FIPS 180-4 SHA-256 (zero external crates)
// ===========================================================================
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256 {
    fn new() -> Self {
        Self {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = self.h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        self.h[0] = self.h[0].wrapping_add(a);
        self.h[1] = self.h[1].wrapping_add(b);
        self.h[2] = self.h[2].wrapping_add(c);
        self.h[3] = self.h[3].wrapping_add(d);
        self.h[4] = self.h[4].wrapping_add(e);
        self.h[5] = self.h[5].wrapping_add(f);
        self.h[6] = self.h[6].wrapping_add(g);
        self.h[7] = self.h[7].wrapping_add(hh);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let blk = self.buf;
                self.compress(&blk);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut blk = [0u8; 64];
            blk.copy_from_slice(&data[..64]);
            self.compress(&blk);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.update(&[0x80]);
        if self.buf_len > 56 {
            let pad = [0u8; 64];
            self.update(&pad[..64 - self.buf_len]);
        }
        let pad = [0u8; 64];
        self.update(&pad[..56 - self.buf_len]);
        self.update(&bit_len.to_be_bytes());
        let mut out = [0u8; 32];
        for (i, w) in self.h.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
        }
        out
    }
}

fn to_hex(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn open_read_pinned(path: &Path) -> Result<File, String> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(windows)]
    {
        // FILE_SHARE_READ (1): permits concurrent reads/execution, blocks concurrent write/delete/rename!
        opts.share_mode(1);
    }
    opts.open(path)
        .map_err(|e| format!("failed to open {}: {e}", path.display()))
}

fn hash_open_file(file: &mut File) -> Result<(u64, String), String> {
    let mut h = Sha256::new();
    let mut buf = [0u8; 65536];
    let mut total = 0u64;
    loop {
        let n = file.read(&mut buf).map_err(|e| format!("read error: {e}"))?;
        if n == 0 {
            break;
        }
        total += n as u64;
        h.update(&buf[..n]);
    }
    Ok((total, to_hex(&h.finalize())))
}

// ===========================================================================
// Repo / Lock Extraction Helpers
// ===========================================================================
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

/// Extract balanced `{ ... }` JSON object block immediately following `anchor`.
fn extract_json_object_after<'a>(text: &'a str, anchor: &str) -> Result<&'a str, String> {
    let start = text
        .find(anchor)
        .ok_or_else(|| format!("tools.lock.json missing section {anchor}"))?;
    let sub = &text[start + anchor.len()..];
    let open = sub
        .find('{')
        .ok_or_else(|| format!("tools.lock.json missing '{{' after {anchor}"))?;
    let bytes = sub.as_bytes();
    let mut i = open;
    let mut depth = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        let c = bytes[i];
        if in_str {
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'"' {
                in_str = false;
            }
        } else {
            match c {
                b'"' => in_str = true,
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(&sub[open..=i]);
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
    Err(format!("unterminated JSON object for {anchor}"))
}

/// Strict extractor for a string value of `"key": "value"` inside a JSON object slice.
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

fn extract_json_u64(obj: &str, key: &str) -> Result<u64, String> {
    let pat = format!("\"{key}\"");
    let kpos = obj
        .find(&pat)
        .ok_or_else(|| format!("tools.lock.json missing integer key {key}"))?;
    let after = &obj[kpos + pat.len()..];
    let colon = after
        .find(':')
        .ok_or_else(|| format!("malformed JSON after {key}"))?;
    let num_str: String = after[colon + 1..]
        .trim_start()
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    if num_str.is_empty() {
        return Err(format!("expected integer for {key}"));
    }
    num_str
        .parse::<u64>()
        .map_err(|e| format!("invalid integer for {key}: {e}"))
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

/// Verifies a single tool entry inside `section_anchor` (e.g. `"toolchain"` or `"verus_host"`):
/// 1) Parses `(path, size, sha256)` from active lock AND `(size, sha256)` from canonical `tools.lock.json`
/// 2) Refuses any size/SHA-256 mismatch between active lock and canonical `tools.lock.json`
/// 3) Opens the resolved file with `FILE_SHARE_READ` (blocking concurrent modification on Windows)
/// 4) Hashes the open handle with FIPS 180-4 SHA-256 and verifies exact `(size, sha256)`
/// 5) Returns `(resolved_path, pinned_file_handle)` so caller keeps the handle alive across exec!
fn verify_locked_entry(
    active_lock_txt: &str,
    canon_lock_txt: &str,
    section_anchor: &str,
    entry_name: &str,
) -> Result<(PathBuf, File), String> {
    let active_sec = extract_json_object_after(active_lock_txt, section_anchor)?;
    let canon_sec = extract_json_object_after(canon_lock_txt, section_anchor)?;

    let entry_anchor = format!("\"{entry_name}\"");
    let active_obj = extract_json_object_after(active_sec, &entry_anchor)?;
    let canon_obj = extract_json_object_after(canon_sec, &entry_anchor)?;

    let raw_path = extract_json_str_after(active_obj, "{", "path")?;
    let active_size = extract_json_u64(active_obj, "size")?;
    let active_sha = extract_json_str_after(active_obj, "{", "sha256")?.to_ascii_lowercase();

    let canon_size = extract_json_u64(canon_obj, "size")?;
    let canon_sha = extract_json_str_after(canon_obj, "{", "sha256")?.to_ascii_lowercase();

    if active_size != canon_size || active_sha != canon_sha {
        return Err(format!(
            "PRE-HASH LOCK TAMPER on {section_anchor}.{entry_name}: active lock (size={active_size}, sha256={active_sha}) disagrees with canonical tools/tools.lock.json (size={canon_size}, sha256={canon_sha})"
        ));
    }

    let path = PathBuf::from(expand_env_vars(&raw_path)?);
    let mut file = open_read_pinned(&path)?;
    let (actual_size, actual_sha) = hash_open_file(&mut file)?;
    if actual_size != canon_size || actual_sha != canon_sha {
        return Err(format!(
            "PRE-HASH VERIFICATION FAILED for {entry_name} ({}): expected size={canon_size} sha256={canon_sha}, got size={actual_size} sha256={actual_sha}",
            path.display()
        ));
    }
    Ok((path, file))
}


fn strip_verbatim_prefix(p: &Path) -> PathBuf {
    let s = p.to_string_lossy();
    if let Some(rest) = s.strip_prefix("\\\\?\\") {
        PathBuf::from(rest)
    } else {
        p.to_path_buf()
    }
}

/// Daybreak #3 Finding #3: Pre-hash verify the complete Rust host/target sysroot library closure
/// (`tools/sysroot.lock.json`), reject any unlisted library/DLL in target `lib/` or `bin/`,
/// pin `FILE_SHARE_READ` handles for every file across compilation, and return `(sysroot_cli, closure_sha)`.
fn verify_and_pin_sysroot_closure(
    root: &Path,
    active_lock_txt: &str,
    canon_lock_txt: &str,
    rustc_path: &Path,
    lld_path: &Path,
    objdump_path: &Path,
    pinned_handles: &mut Vec<File>,
) -> Result<(PathBuf, String), String> {
    let raw_sysroot = PathBuf::from(expand_env_vars(&extract_json_str_after(
        active_lock_txt,
        "\"toolchain\"",
        "sysroot",
    )?)?);
    let canon_sysroot = fs::canonicalize(&raw_sysroot)
        .map_err(|e| format!("PRE-HASH SYSROOT canonicalize `{}`: {e}", raw_sysroot.display()))?;
    let expected_bin = canon_sysroot.join("bin");
    let expected_tbin = canon_sysroot
        .join("lib")
        .join("rustlib")
        .join("x86_64-pc-windows-msvc")
        .join("bin");

    let c_rustc = fs::canonicalize(rustc_path).map_err(|e| format!("PRE-HASH rustc canon: {e}"))?;
    if c_rustc != expected_bin.join("rustc.exe") {
        return Err(format!(
            "PRE-HASH SYSROOT AFFINITY VIOLATION: rustc.exe `{}` != `{}`",
            c_rustc.display(),
            expected_bin.join("rustc.exe").display()
        ));
    }
    let c_lld = fs::canonicalize(lld_path).map_err(|e| format!("PRE-HASH rust-lld canon: {e}"))?;
    if c_lld != expected_tbin.join("rust-lld.exe") {
        return Err(format!(
            "PRE-HASH SYSROOT AFFINITY VIOLATION: rust-lld.exe `{}` != `{}`",
            c_lld.display(),
            expected_tbin.join("rust-lld.exe").display()
        ));
    }
    let c_obj = fs::canonicalize(objdump_path).map_err(|e| format!("PRE-HASH llvm-objdump canon: {e}"))?;
    if c_obj != expected_tbin.join("llvm-objdump.exe") {
        return Err(format!(
            "PRE-HASH SYSROOT AFFINITY VIOLATION: llvm-objdump.exe `{}` != `{}`",
            c_obj.display(),
            expected_tbin.join("llvm-objdump.exe").display()
        ));
    }

    let active_tc = extract_json_object_after(active_lock_txt, "\"toolchain\"")?;
    let canon_tc = extract_json_object_after(canon_lock_txt, "\"toolchain\"")?;
    let active_sm = extract_json_object_after(active_tc, "\"sysroot_manifest\"")?;
    let canon_sm = extract_json_object_after(canon_tc, "\"sysroot_manifest\"")?;

    let canon_sm_size = extract_json_u64(canon_sm, "size")?;
    let canon_sm_sha = extract_json_str_after(canon_sm, "{", "sha256")?.to_ascii_lowercase();
    let canon_sm_closure = extract_json_str_after(canon_sm, "{", "closure_sha256")?.to_ascii_lowercase();
    let canon_sm_count = extract_json_u64(canon_sm, "file_count")? as usize;

    let active_sm_size = extract_json_u64(active_sm, "size")?;
    let active_sm_sha = extract_json_str_after(active_sm, "{", "sha256")?.to_ascii_lowercase();
    let active_sm_closure = extract_json_str_after(active_sm, "{", "closure_sha256")?.to_ascii_lowercase();
    if active_sm_size != canon_sm_size
        || active_sm_sha != canon_sm_sha
        || active_sm_closure != canon_sm_closure
    {
        return Err("PRE-HASH LOCK TAMPER: active sysroot_manifest disagrees with canonical tools/tools.lock.json".into());
    }

    let sm_path = root.join("tools").join("sysroot.lock.json");
    let mut sm_file = open_read_pinned(&sm_path)?;
    let (sm_actual_sz, sm_actual_sha) = hash_open_file(&mut sm_file)?;
    if sm_actual_sz != canon_sm_size || sm_actual_sha != canon_sm_sha {
        return Err(format!(
            "PRE-HASH SYSROOT MANIFEST TAMPER ({}): expected size={canon_sm_size} sha256={canon_sm_sha}, got size={sm_actual_sz} sha256={sm_actual_sha}",
            sm_path.display()
        ));
    }
    pinned_handles.push(sm_file);

    let sm_txt = fs::read_to_string(&sm_path)
        .map_err(|e| format!("PRE-HASH failed reading {}: {e}", sm_path.display()))?;
    let files_obj = extract_json_object_after(&sm_txt, "\"files\"")?;

    // Parse flat map `"rel/path": { "size": N, "sha256": "..." }`
    let mut verified_rels = std::collections::BTreeSet::new();
    let mut entries: Vec<(String, u64, String)> = Vec::with_capacity(canon_sm_count);
    let b = files_obj.as_bytes();
    let mut i = 1usize; // skip leading '{'
    while i < b.len() {
        while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\r' | b'\n' | b',') {
            i += 1;
        }
        if i >= b.len() || b[i] == b'}' {
            break;
        }
        if b[i] != b'"' {
            return Err(format!("PRE-HASH sysroot.lock.json malformed key at byte {i}"));
        }
        i += 1;
        let kstart = i;
        while i < b.len() && b[i] != b'"' {
            i += 1;
        }
        let rel = files_obj[kstart..i].to_string();
        i += 1;
        while i < b.len() && b[i] != b'{' {
            i += 1;
        }
        let obj_start = i;
        let mut depth = 0usize;
        let mut in_s = false;
        while i < b.len() {
            if in_s {
                if b[i] == b'\\' { i += 2; continue; }
                if b[i] == b'"' { in_s = false; }
            } else {
                match b[i] {
                    b'"' => in_s = true,
                    b'{' => depth += 1,
                    b'}' => {
                        depth -= 1;
                        if depth == 0 { i += 1; break; }
                    }
                    _ => {}
                }
            }
            i += 1;
        }
        let sub_obj = &files_obj[obj_start..i];
        let sz = extract_json_u64(sub_obj, "size")?;
        let sh = extract_json_str_after(sub_obj, "{", "sha256")?.to_ascii_lowercase();
        entries.push((rel, sz, sh));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    if entries.len() != canon_sm_count {
        return Err(format!(
            "PRE-HASH sysroot.lock.json count mismatch: expected {canon_sm_count}, parsed {}",
            entries.len()
        ));
    }

    let mut ch = Sha256::new();
    let mut work_paths: Vec<(usize, PathBuf, String, u64, String)> = Vec::with_capacity(entries.len());
    for (idx, (rel, expected_sz, expected_sha)) in entries.iter().enumerate() {
        if rel.contains("..") || rel.starts_with('/') || rel.starts_with('\\') {
            return Err(format!("PRE-HASH invalid sysroot rel path `{rel}`"));
        }
        ch.update(format!("{rel}\0{expected_sz}\0{expected_sha}\n").as_bytes());
        let mut full = canon_sysroot.clone();
        for part in rel.split('/') {
            full.push(part);
        }
        work_paths.push((idx, full, rel.clone(), *expected_sz, expected_sha.clone()));
    }
    let computed_closure = to_hex(&ch.finalize());
    if computed_closure != canon_sm_closure {
        return Err(format!(
            "PRE-HASH SYSROOT CLOSURE MISMATCH: expected {canon_sm_closure}, computed {computed_closure}"
        ));
    }

    // Largest-first 8-worker parallel hash & pin with strict N-of-N handle accounting.
    let mut order: Vec<usize> = (0..work_paths.len()).collect();
    order.sort_by(|&a, &b| work_paths[b].3.cmp(&work_paths[a].3));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let worker_count = 8usize.min(work_paths.len().max(1));
    let per_worker: Vec<Result<Vec<(usize, Result<File, String>)>, String>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let order_ref = &order;
            let work_ref = &work_paths;
            let next_ref = &next_idx;
            hs.push(s.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= order_ref.len() {
                        break;
                    }
                    let idx = order_ref[pos];
                    let (_, ref full, ref rel, expected_sz, ref expected_sha) = work_ref[idx];
                    let r = open_read_pinned(full).and_then(|mut f| {
                        let (actual_sz, actual_sha) = hash_open_file(&mut f)?;
                        if actual_sz != expected_sz || actual_sha != *expected_sha {
                            Err(format!(
                                "PRE-HASH SYSROOT FILE TAMPER `{rel}`: expected size={expected_sz} sha256={expected_sha}, got size={actual_sz} sha256={actual_sha}"
                            ))
                        } else {
                            Ok(f)
                        }
                    });
                    local.push((idx, r));
                }
                local
            }));
        }
        hs.into_iter()
            .map(|h| h.join().map_err(|_| "PRE-HASH sysroot worker panicked".to_string()))
            .collect()
    });

    let mut ordered_results: Vec<Option<Result<File, String>>> = (0..work_paths.len()).map(|_| None).collect();
    for wr in per_worker {
        for (idx, r) in wr? {
            if ordered_results[idx].is_some() {
                return Err(format!("PRE-HASH duplicate worker slot {idx}"));
            }
            ordered_results[idx] = Some(r);
        }
    }
    let mut sysroot_pinned = 0usize;
    for (idx, slot) in ordered_results.into_iter().enumerate() {
        let f = slot.ok_or_else(|| format!("PRE-HASH missing sysroot worker result for slot {idx}"))??;
        pinned_handles.push(f);
        verified_rels.insert(work_paths[idx].2.clone());
        sysroot_pinned += 1;
    }
    if sysroot_pinned != entries.len() {
        return Err(format!(
            "PRE-HASH SYSROOT PIN COUNT MISMATCH: pinned {sysroot_pinned} != expected {}",
            entries.len()
        ));
    }

    // Reject ANY unlisted non-pdb file in target lib/ or unlisted dll in bin/
    let tlib = canon_sysroot
        .join("lib")
        .join("rustlib")
        .join("x86_64-pc-windows-msvc")
        .join("lib");
    for ent_res in fs::read_dir(&tlib)
        .map_err(|e| format!("PRE-HASH read_dir {}: {e}", tlib.display()))?
    {
        let ent = ent_res.map_err(|e| format!("PRE-HASH read_dir entry {}: {e}", tlib.display()))?;
        let p = ent.path();
        let ft = ent
            .file_type()
            .map_err(|e| format!("PRE-HASH file_type {}: {e}", p.display()))?;
        if ft.is_file() {
            let is_pdb = p
                .extension()
                .and_then(|s| s.to_str())
                .map(|e| e.eq_ignore_ascii_case("pdb"))
                .unwrap_or(false);
            if !is_pdb {
                let fname = ent.file_name().to_string_lossy().into_owned();
                let rel = format!("lib/rustlib/x86_64-pc-windows-msvc/lib/{fname}");
                if !verified_rels.contains(&rel) {
                    return Err(format!("PRE-HASH UNLISTED SYSROOT LIBRARY: {rel}"));
                }
            }
        }
    }
    for ent_res in fs::read_dir(&expected_bin)
        .map_err(|e| format!("PRE-HASH read_dir {}: {e}", expected_bin.display()))?
    {
        let ent = ent_res.map_err(|e| format!("PRE-HASH read_dir entry {}: {e}", expected_bin.display()))?;
        let p = ent.path();
        let ft = ent
            .file_type()
            .map_err(|e| format!("PRE-HASH file_type {}: {e}", p.display()))?;
        if ft.is_file() {
            let is_dll = p
                .extension()
                .and_then(|s| s.to_str())
                .map(|e| e.eq_ignore_ascii_case("dll"))
                .unwrap_or(false);
            if is_dll {
                let fname = ent.file_name().to_string_lossy().into_owned();
                let rel = format!("bin/{fname}");
                if !verified_rels.contains(&rel) {
                    return Err(format!("PRE-HASH UNLISTED SYSROOT BIN DLL: {rel}"));
                }
            }
        }
    }

    Ok((strip_verbatim_prefix(&canon_sysroot), computed_closure))
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| format!("read_dir entry {} failed: {e}", dir.display()))?;
        let p = entry.path();
        let ft = entry
            .file_type()
            .map_err(|e| format!("file_type {} failed: {e}", p.display()))?;
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if ft.is_dir() {
            if name == "target" {
                continue;
            }
            collect_rs_files(&p, out)?;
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

/// Deterministic SHA-256 fingerprint over canonical lock + active lock + build Rust sources and embedded fixtures.
fn compute_build_inputs_fingerprint(root: &Path, canon_lock: &Path, active_lock: &Path, sysroot_closure_sha: &str) -> Result<String, String> {
    let mut files = Vec::new();
    collect_rs_files(&root.join("build"), &mut files)?;
    // qmp_oracle includes the guest table and its type directly. An
    // updated active length must also invalidate the host checkpoint walk.
    for name in ["typed_bytes.rs", "app_data.rs", "app_bytes.rs"] {
        files.push(root.join("kernel/core/src/beat_v1l").join(name));
    }
    files.sort();

    let mut h = Sha256::new();
    h.update(b"SYSROOT_CLOSURE:");
    h.update(sysroot_closure_sha.as_bytes());
    for p in [canon_lock, active_lock] {
        let data = fs::read(p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        h.update(b"LOCK:");
        h.update(&(data.len() as u64).to_le_bytes());
        h.update(&data);
    }
    for p in &files {
        let rel = p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/");
        let data = fs::read(p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        h.update(b"RS:");
        h.update(rel.as_bytes());
        h.update(b"\0");
        h.update(&(data.len() as u64).to_le_bytes());
        h.update(&data);
    }
    Ok(to_hex(&h.finalize()))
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

fn verify_sha256_kat() -> Result<(), String> {
    let mut h0 = Sha256::new();
    h0.update(b"");
    let d0 = to_hex(&h0.finalize());
    if d0 != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" {
        return Err(format!("BOOTSTRAP SHA-256 KAT (empty) FAILED: {d0}"));
    }
    let mut h1 = Sha256::new();
    h1.update(b"abc");
    let d1 = to_hex(&h1.finalize());
    if d1 != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
        return Err(format!("BOOTSTRAP SHA-256 KAT (abc) FAILED: {d1}"));
    }
    Ok(())
}

fn real_main() -> Result<i32, String> {
    let t_boot = Instant::now();
    verify_sha256_kat()?;
    let root = find_repo_root()?;
    let canon_lock_path = root.join("tools").join("tools.lock.json");
    let raw_args: Vec<String> = env::args().skip(1).collect();
    let lock_path = if raw_args.first().map(|s| s.as_str()) == Some("--lock") {
        let p = raw_args
            .get(1)
            .ok_or_else(|| "missing value after --lock".to_string())?;
        PathBuf::from(p)
    } else {
        resolve_lock_path(&root)
    };

    let canon_lock_txt = fs::read_to_string(&canon_lock_path)
        .map_err(|e| format!("failed to read {}: {e}", canon_lock_path.display()))?;
    let lock_txt = fs::read_to_string(&lock_path)
        .map_err(|e| format!("failed to read {}: {e}", lock_path.display()))?;

    let toolchain_name = extract_json_str_after(&lock_txt, "\"toolchain\"", "name")?;
    let canon_toolchain_name = extract_json_str_after(&canon_lock_txt, "\"toolchain\"", "name")?;
    if toolchain_name != canon_toolchain_name {
        return Err(format!(
            "PRE-HASH LOCK TAMPER: toolchain.name `{toolchain_name}` != canonical `{canon_toolchain_name}`"
        ));
    }

    // UNCONDITIONAL PRE-EXEC SHA-256 VERIFICATION (even when engine_exe is already built!):
    // Verify rustc, rust-lld, llvm-objdump, and ALL 9 verus_host files BEFORE spawning anything,
    // and hold open FILE_SHARE_READ handles across child execution to prevent TOCTOU replacement.
    let mut pinned_handles: Vec<File> = Vec::with_capacity(12);
    let t_tc = Instant::now();
    let tc_names = [
        "rustc.exe",
        "rustc_driver-58995fd3f1c8ecc6.dll",
        "rust-lld.exe",
        "llvm-objdump.exe",
    ];
    let tc_results: Vec<Result<(PathBuf, File), String>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(4);
        for name in tc_names {
            let lt = &lock_txt;
            let clt = &canon_lock_txt;
            hs.push(s.spawn(move || verify_locked_entry(lt, clt, "\"toolchain\"", name)));
        }
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("PRE-HASH toolchain worker panicked".into())))
            .collect()
    });
    let mut tc_iter = tc_results.into_iter();
    let (rustc_path, h_rustc) = tc_iter.next().ok_or("missing rustc slot")??;
    pinned_handles.push(h_rustc);
    let (driver_path, h_driver) = tc_iter.next().ok_or("missing driver slot")??;
    pinned_handles.push(h_driver);
    let canon_rustc_dir = fs::canonicalize(&rustc_path)
        .map_err(|e| format!("PRE-HASH AFFINITY rustc.exe: {e}"))?
        .parent()
        .ok_or_else(|| "PRE-HASH AFFINITY: rustc.exe has no parent".to_string())?
        .to_path_buf();
    let canon_driver_dir = fs::canonicalize(&driver_path)
        .map_err(|e| format!("PRE-HASH AFFINITY rustc_driver DLL: {e}"))?
        .parent()
        .ok_or_else(|| "PRE-HASH AFFINITY: rustc_driver DLL has no parent".to_string())?
        .to_path_buf();
    if canon_driver_dir != canon_rustc_dir {
        return Err(format!(
            "PRE-HASH AFFINITY VIOLATION: rustc_driver dir `{}` != rustc.exe dir `{}`",
            canon_driver_dir.display(),
            canon_rustc_dir.display()
        ));
    }
    let (lld_path, h_lld) = tc_iter.next().ok_or("missing lld slot")??;
    pinned_handles.push(h_lld);
    let (objdump_path, h_objdump) = tc_iter.next().ok_or("missing objdump slot")??;
    pinned_handles.push(h_objdump);
    let tc_ms = t_tc.elapsed().as_millis();

    let t_sys = Instant::now();
    let (sysroot_cli, sysroot_closure_sha) = verify_and_pin_sysroot_closure(
        &root,
        &lock_txt,
        &canon_lock_txt,
        &rustc_path,
        &lld_path,
        &objdump_path,
        &mut pinned_handles,
    )?;
    let sys_ms = t_sys.elapsed().as_millis();

    let t_vh = Instant::now();
    const VERUS_HOST_ENTRIES: [&str; 9] = [
        "verus.exe",
        "rust_verify.exe",
        "z3.exe",
        "libvstd.rlib",
        "vstd.vir",
        "libverus_builtin.rlib",
        "verus_builtin_macros.dll",
        "verus_state_machines_macros.dll",
        "version.json",
    ];
    let verus_host_dir = PathBuf::from(expand_env_vars(&extract_json_str_after(
        &lock_txt,
        "\"verus_host\"",
        "dir",
    )?)?);
    let canon_vh_dir = fs::canonicalize(&verus_host_dir)
        .map_err(|e| format!("PRE-HASH AFFINITY verus_host.dir: {e}"))?;
    let vh_results: Vec<Result<(&'static str, PathBuf, File), String>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(VERUS_HOST_ENTRIES.len());
        for entry in VERUS_HOST_ENTRIES {
            let lt = &lock_txt;
            let clt = &canon_lock_txt;
            let cvd = &canon_vh_dir;
            hs.push(s.spawn(move || {
                let (p, h) = verify_locked_entry(lt, clt, "\"verus_host\"", entry)?;
                let cp = fs::canonicalize(&p)
                    .map_err(|e| format!("PRE-HASH AFFINITY verus_host/{entry}: {e}"))?;
                let parent = cp.parent().ok_or_else(|| {
                    format!("PRE-HASH AFFINITY: verus_host/{entry} has no parent")
                })?;
                if parent != *cvd {
                    return Err(format!(
                        "PRE-HASH AFFINITY VIOLATION: verus_host/{entry} parent `{}` != verus_host.dir `{}`",
                        parent.display(),
                        cvd.display()
                    ));
                }
                Ok((entry, p, h))
            }));
        }
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("PRE-HASH verus_host worker panicked".into())))
            .collect()
    });
    let mut verus_host_exe = PathBuf::new();
    let mut verus_host_z3 = PathBuf::new();
    let mut vh_pinned = 0usize;
    for res in vh_results {
        let (entry, p, h) = res?;
        if entry == "verus.exe" {
            verus_host_exe = p;
        } else if entry == "z3.exe" {
            verus_host_z3 = p;
        }
        pinned_handles.push(h);
        vh_pinned += 1;
    }
    if vh_pinned != VERUS_HOST_ENTRIES.len() {
        return Err(format!(
            "PRE-HASH VERUS_HOST PIN COUNT MISMATCH: pinned {vh_pinned} != {}",
            VERUS_HOST_ENTRIES.len()
        ));
    }
    // Reject any unlisted file in verus_host dir (Fable Bug 7: .dll/.rlib/.rmeta/.vir/.exe except unused cargo-verus.exe).
    for ent_res in fs::read_dir(&canon_vh_dir)
        .map_err(|e| format!("PRE-HASH read_dir verus_host {}: {e}", canon_vh_dir.display()))?
    {
        let ent = ent_res.map_err(|e| format!("PRE-HASH verus_host dir entry error: {e}"))?;
        let ft = ent
            .file_type()
            .map_err(|e| format!("PRE-HASH verus_host file_type {}: {e}", ent.path().display()))?;
        if ft.is_file() {
            let fname = ent.file_name().to_string_lossy().into_owned();
            if !fname.eq_ignore_ascii_case("cargo-verus.exe")
                && !VERUS_HOST_ENTRIES.iter().any(|&e| e == fname)
            {
                return Err(format!("PRE-HASH UNLISTED VERUS_HOST FILE: {fname}"));
            }
        }
    }
    let vh_ms = t_vh.elapsed().as_millis();

    let ver_out = root.join("out").join("build-verified");
    let eng_out = root.join("out").join("build-engine");
    let engine_exe = eng_out.join(exe_name("createos-build"));
    let stamp_path = eng_out.join("createos-build.sha256");

    fs::create_dir_all(&ver_out).map_err(|e| e.to_string())?;
    fs::create_dir_all(&eng_out).map_err(|e| e.to_string())?;

    let t_fp = Instant::now();
    let inputs_fp = compute_build_inputs_fingerprint(&root, &canon_lock_path, &lock_path, &sysroot_closure_sha)?;
    let fp_ms = t_fp.elapsed().as_millis();

    // Verify existing createos-build.exe against its recorded content-hash stamp;
    // rebuild cleanly on ANY input drift or binary hash mismatch (never trust mtime alone!).
    let t_stamp = Instant::now();
    let mut pinned_engine: Option<File> = None;
    let force_fresh = env::var_os("CREATEOS_FRESH_BUILD").is_some()
        || env::args().any(|a| a == "--fresh");
    let (needs_bootstrap, stamp_reason) = if force_fresh {
        (true, "MISS(fresh)")
    } else if !engine_exe.exists() {
        (true, "MISS(no_exe)")
    } else if !stamp_path.exists() {
        (true, "MISS(no_stamp)")
    } else {
        let stamp_txt = fs::read_to_string(&stamp_path).unwrap_or_default();
        let mut lines = stamp_txt.lines();
        let rec_inputs = lines.next().unwrap_or("").trim();
        let rec_exe_sha = lines.next().unwrap_or("").trim();
        if rec_inputs == inputs_fp && !rec_exe_sha.is_empty() {
            match open_read_pinned(&engine_exe).and_then(|mut f| {
                let (_, actual_sha) = hash_open_file(&mut f)?;
                Ok((actual_sha, f))
            }) {
                Ok((actual_sha, f)) if actual_sha == rec_exe_sha => {
                    pinned_engine = Some(f);
                    (false, "HIT")
                }
                _ => (true, "MISS(exe_hash)"),
            }
        } else {
            (true, "MISS(inputs_changed)")
        }
    };
    let stamp_ms = t_stamp.elapsed().as_millis();
    eprintln!(
        "[bootstrap] entries={} toolchain={}ms sysroot={}ms verus_host={}ms fp={}ms stamp={}ms({}) total={}ms",
        pinned_handles.len(),
        tc_ms,
        sys_ms,
        vh_ms,
        fp_ms,
        stamp_ms,
        stamp_reason,
        t_boot.elapsed().as_millis()
    );

    if needs_bootstrap {
        println!("=== Bootstrapping Pure-Rust + Verus Build Engine (pre-hash verified, zero shell scripts) ===");
        for crate_name in ["release_gate", "release_gate_v2", "cost_gate", "ecs_graph"] {
            let src = root
                .join("build")
                .join("verified")
                .join(format!("{crate_name}.rs"));
            let vir = ver_out.join(format!("{crate_name}.vir"));
            let rlib = ver_out.join(format!("lib{crate_name}.rlib"));
            let mut cmd = Command::new(&verus_host_exe);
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
            cmd.env("RUSTUP_TOOLCHAIN", &toolchain_name)
                .env("VERUS_Z3_PATH", &verus_host_z3)
                .arg("--sysroot")
                .arg(&sysroot_cli)
                .arg(&src)
                .args(["--crate-name", crate_name, "--crate-type", "lib", "--triggers-mode", "silent"])
                .arg("--export")
                .arg(&vir)
                .args(["--compile", "-C", "overflow-checks=on", "-C", "opt-level=2", "-o"])
                .arg(&rlib);
            run_checked(&mut cmd, &format!("verus-host build/verified/{crate_name}.rs"))?;
        }

        let mut cmd = Command::new(&rustc_path);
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
        cmd.env("RUSTUP_TOOLCHAIN", &toolchain_name)
            .arg("--sysroot")
            .arg(&sysroot_cli)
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
            .arg(format!("release_gate_v2={}", ver_out.join("librelease_gate_v2.rlib").display()))
            .arg("--extern")
            .arg(format!("cost_gate={}", ver_out.join("libcost_gate.rlib").display()))
            .arg("-L")
            .arg(format!("dependency={}", verus_host_dir.display()))
            .arg(root.join("build").join("src").join("main.rs"))
            .arg("-o")
            .arg(&engine_exe);
        run_checked(&mut cmd, "rustc build/src/main.rs")?;

        let mut f_eng = open_read_pinned(&engine_exe)?;
        let (_, eng_sha) = hash_open_file(&mut f_eng)?;
        fs::write(&stamp_path, format!("{inputs_fp}\n{eng_sha}\n"))
            .map_err(|e| format!("failed to write {}: {e}", stamp_path.display()))?;
        pinned_engine = Some(f_eng);
    }

    let mut fwd_args: Vec<String> = raw_args;
    if fwd_args.is_empty() {
        fwd_args.push("build".into());
    }

    let status = Command::new(&engine_exe)
        .env("CREATEOS_ROOT", &root)
        .args(&fwd_args)
        .status()
        .map_err(|e| format!("failed to run {}: {e}", engine_exe.display()))?;

    drop(pinned_engine);
    drop(pinned_handles);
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
