//! Minimal strict JSON parser + `tools/tools.lock.json` loader + Gate 1 SHA-256 tool lock verifier.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::path::{Path, PathBuf};

#[cfg(windows)]
use std::os::windows::fs::OpenOptionsExt;

use crate::sha256::sha256_file;

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self {
            JsonVal::Obj(m) => Ok(m),
            _ => Err("expected JSON object".into()),
        }
    }
    pub fn as_str(&self) -> Result<&str, String> {
        match self {
            JsonVal::Str(s) => Ok(s.as_str()),
            _ => Err("expected JSON string".into()),
        }
    }
    pub fn as_u64(&self) -> Result<u64, String> {
        match self {
            JsonVal::Num(n) => Ok(*n),
            _ => Err("expected JSON unsigned integer".into()),
        }
    }
    pub fn get(&self, key: &str) -> Result<&JsonVal, String> {
        self.as_obj()?
            .get(key)
            .ok_or_else(|| format!("missing JSON key `{key}`"))
    }
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.b.get(self.i).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => Ok(JsonVal::Str(self.parse_str()?)),
            Some(b't') => {
                self.expect_lit(b"true")?;
                Ok(JsonVal::Bool(true))
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                Ok(JsonVal::Bool(false))
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                Ok(JsonVal::Null)
            }
            Some(c) if c.is_ascii_digit() => self.parse_u64(),
            other => Err(format!("unexpected JSON token at {}: {:?}", self.i, other)),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        self.skip_ws();
        if self.b[self.i..].starts_with(lit) {
            self.i += lit.len();
            Ok(())
        } else {
            Err(format!("expected literal at {}", self.i))
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.b.get(self.i) != Some(&b'"') {
            return Err(format!("expected '\"' at {}", self.i));
        }
        self.i += 1;
        let mut raw = Vec::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return String::from_utf8(raw).map_err(|e| format!("invalid UTF-8 string: {e}"));
            }
            if c == b'\\' {
                if self.i >= self.b.len() {
                    return Err("unterminated escape".into());
                }
                let esc = self.b[self.i];
                self.i += 1;
                match esc {
                    b'"' => raw.push(b'"'),
                    b'\\' => raw.push(b'\\'),
                    b'/' => raw.push(b'/'),
                    b'n' => raw.push(b'\n'),
                    b'r' => raw.push(b'\r'),
                    b't' => raw.push(b'\t'),
                    b'b' => raw.push(0x08),
                    b'f' => raw.push(0x0c),
                    b'u' => {
                        if self.i + 4 > self.b.len() {
                            return Err("short \\u escape".into());
                        }
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4])
                            .map_err(|e| e.to_string())?;
                        let code = u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?;
                        let ch = char::from_u32(code).ok_or("invalid unicode scalar")?;
                        let mut buf = [0u8; 4];
                        raw.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        self.i += 4;
                    }
                    _ => return Err(format!("unknown escape \\{}", esc as char)),
                }
            } else {
                raw.push(c);
            }
        }
        Err("unterminated string".into())
    }

    fn parse_u64(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let start = self.i;
        while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
            self.i += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|e| e.to_string())?;
        let n = s.parse::<u64>().map_err(|e| e.to_string())?;
        Ok(JsonVal::Num(n))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        self.i += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.i)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        self.i += 1; // '{'
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at {}", self.i));
            }
            self.i += 1;
            let v = self.parse_val()?;
            map.insert(k, v);
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.i)),
            }
        }
    }
}

pub fn parse_json(text: &str) -> Result<JsonVal, String> {
    let mut p = Parser { b: text.as_bytes(), i: 0 };
    let v = p.parse_val()?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err(format!("trailing JSON bytes at {}", p.i));
    }
    Ok(v)
}

#[derive(Debug, Clone)]
pub struct LockedFile {
    pub path: PathBuf,
    pub size: u64,
    pub sha256: String,
}

#[derive(Debug)]
pub struct ToolLock {
    pub lock_path: PathBuf,
    pub lock_sha256: String,
    pub toolchain_name: String,
    /// Canonicalized Rust sysroot directory (Daybreak #3 Finding #3), passed explicitly via `--sysroot`.
    pub sysroot_dir: PathBuf,
    /// Canonical SHA-256 digest over the complete locked Rust sysroot library closure (`tools/sysroot.lock.json`).
    pub sysroot_closure_sha256: String,
    /// Complete host/target sysroot library closure (`lib/rustlib/x86_64-pc-windows-msvc/lib/*` + `bin/*.dll`).
    pub sysroot_files: BTreeMap<String, LockedFile>,
    pub toolchain_binaries: BTreeMap<String, LockedFile>,
    pub verus_core_dir: PathBuf,
    pub verus_core_files: BTreeMap<String, LockedFile>,
    pub verus_host_dir: PathBuf,
    pub verus_host_files: BTreeMap<String, LockedFile>,
    /// Canonicalized QEMU directory, enforced for binary + DLL closure affinity.
    pub qemu_dir: PathBuf,
    /// Canonical SHA-256 digest over the complete locked QEMU runtime DLL closure (	ools/qemu.lock.json).
    pub qemu_closure_sha256: String,
    /// Complete QEMU runtime DLL closure (<qemu_dir>/*.dll).
    pub qemu_dll_files: BTreeMap<String, LockedFile>,
    pub qemu_files: BTreeMap<String, LockedFile>,
    /// Open read-only `FILE_SHARE_READ` handles retained across the build run to eliminate
    /// check-then-exec TOCTOU replacement of toolchain, sysroot libraries, Verus, QEMU, and OVMF (NEON-1 / DB3-3).
    pinned_handles: std::sync::Mutex<Vec<File>>,
}

fn strip_verbatim_prefix(p: &Path) -> PathBuf {
    let s = p.to_string_lossy();
    if let Some(rest) = s.strip_prefix("\\\\?\\") {
        PathBuf::from(rest)
    } else {
        p.to_path_buf()
    }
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
        let val = std::env::var(var)
            .ok()
            .filter(|v| !v.is_empty())
            .ok_or_else(|| {
                format!(
                    "environment variable `{var}` is unset or empty (required by tools.lock.json; set `{var}`, create gitignored tools/tools.lock.local.json, or pass --lock / CREATEOS_TOOLS_LOCK)"
                )
            })?;
        out.push_str(&val);
        rest = &after[end + 1..];
    }
    out.push_str(rest);
    Ok(out)
}

fn parse_file_map(v: &JsonVal) -> Result<BTreeMap<String, LockedFile>, String> {
    let mut out = BTreeMap::new();
    for (name, entry) in v.as_obj()? {
        let path = PathBuf::from(expand_env_vars(entry.get("path")?.as_str()?)?);
        let size = entry.get("size")?.as_u64()?;
        let sha256 = entry.get("sha256")?.as_str()?.to_string();
        out.insert(name.clone(), LockedFile { path, size, sha256 });
    }
    Ok(out)
}

fn parse_canonical_digests(v: &JsonVal) -> Result<BTreeMap<String, (u64, String)>, String> {
    let mut out = BTreeMap::new();
    for (name, entry) in v.as_obj()? {
        let size = entry.get("size")?.as_u64()?;
        let sha256 = entry.get("sha256")?.as_str()?.to_ascii_lowercase();
        out.insert(name.clone(), (size, sha256));
    }
    Ok(out)
}

fn verify_group_against_canonical(
    group: &str,
    active: &BTreeMap<String, LockedFile>,
    canon: &BTreeMap<String, (u64, String)>,
) -> Result<(), String> {
    if active.len() != canon.len() {
        return Err(format!(
            "LOCK TAMPER in `{group}`: active lock has {} entries, canonical tools/tools.lock.json has {}",
            active.len(),
            canon.len()
        ));
    }
    for (name, (c_size, c_sha)) in canon {
        let a = active.get(name).ok_or_else(|| {
            format!("LOCK TAMPER in `{group}`: missing canonical entry `{name}`")
        })?;
        if a.size != *c_size || a.sha256.to_ascii_lowercase() != *c_sha {
            return Err(format!(
                "LOCK TAMPER in `{group}/{name}`: active (size={}, sha256={}) != canonical tools/tools.lock.json (size={c_size}, sha256={c_sha})",
                a.size, a.sha256
            ));
        }
    }
    Ok(())
}

fn open_read_pinned(path: &Path) -> Result<File, String> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(windows)]
    {
        opts.share_mode(1); // FILE_SHARE_READ: allow exec/reads, deny write/delete/rename
    }
    opts.open(path)
        .map_err(|e| format!("failed to open locked tool {}: {e}", path.display()))
}

fn hash_open_file_hex(file: &mut File) -> Result<(u64, String), String> {
    let mut h = crate::sha256::Sha256::new();
    let mut buf = vec![0u8; 1 << 18];
    let mut total = 0u64;
    loop {
        let n = file.read(&mut buf).map_err(|e| format!("read error: {e}"))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
        total += n as u64;
    }
    Ok((total, crate::sha256::to_hex(&h.finalize())))
}

impl ToolLock {
    pub fn load(lock_path: &Path, canonical_lock_path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(lock_path)
            .map_err(|e| format!("failed to read {}: {e}", lock_path.display()))?;
        let lock_sha256 = sha256_file(lock_path).map_err(|e| format!("failed hashing {}: {e}", lock_path.display()))?;
        let root = parse_json(&text)?;
        let tc = root.get("toolchain")?;
        let toolchain_name = tc.get("name")?.as_str()?.to_string();
        let toolchain_binaries = parse_file_map(tc.get("binaries")?)?;
        let vc = root.get("verus_core")?;
        let verus_core_dir = PathBuf::from(expand_env_vars(vc.get("dir")?.as_str()?)?);
        let verus_core_files = parse_file_map(vc.get("files")?)?;
        let vh = root.get("verus_host")?;
        let verus_host_dir = PathBuf::from(expand_env_vars(vh.get("dir")?.as_str()?)?);
        let verus_host_files = parse_file_map(vh.get("files")?)?;
        let qm = root.get("qemu")?;
        let raw_qemu_dir = PathBuf::from(expand_env_vars(qm.get("dir")?.as_str()?)?);
        let qemu_files = parse_file_map(qm.get("files")?)?;

        // NEON-1: Unconditionally cross-check EVERY entry's (size, sha256) against git-tracked
        // canonical `tools/tools.lock.json` so `--lock` / `tools.lock.local.json` can NEVER
        // substitute tool digests (paths only!).
        let canon_text = fs::read_to_string(canonical_lock_path).map_err(|e| {
            format!("failed to read canonical {}: {e}", canonical_lock_path.display())
        })?;
        let canon_root = parse_json(&canon_text)?;
        let canon_tc = canon_root.get("toolchain")?;
        let canon_tc_name = canon_tc.get("name")?.as_str()?;
        if toolchain_name != canon_tc_name {
            return Err(format!(
                "LOCK TAMPER: toolchain.name `{toolchain_name}` != canonical `{canon_tc_name}`"
            ));
        }
        verify_group_against_canonical(
            "toolchain",
            &toolchain_binaries,
            &parse_canonical_digests(canon_tc.get("binaries")?)?,
        )?;
        verify_group_against_canonical(
            "verus_core",
            &verus_core_files,
            &parse_canonical_digests(canon_root.get("verus_core")?.get("files")?)?,
        )?;
        verify_group_against_canonical(
            "verus_host",
            &verus_host_files,
            &parse_canonical_digests(canon_root.get("verus_host")?.get("files")?)?,
        )?;
        verify_group_against_canonical(
            "qemu",
            &qemu_files,
            &parse_canonical_digests(canon_root.get("qemu")?.get("files")?)?,
        )?;

        // NEON-9: Enforce strict directory affinity so `--lock` cannot decouple `verus_*.dir`
        // (passed to `-L dependency=...`) or `rustc_driver-*.dll` from the verified executable dirs.
        let canon_dir = |p: &Path, label: &str| -> Result<PathBuf, String> {
            fs::canonicalize(p).map_err(|e| format!("LOCK AFFINITY: failed to canonicalize {label} ({}): {e}", p.display()))
        };
        let check_dir_affinity = |group: &str, dir: &Path, files: &BTreeMap<String, LockedFile>| -> Result<(), String> {
            let expected_dir = canon_dir(dir, &format!("{group}.dir"))?;
            for (name, lf) in files {
                let fp = canon_dir(&lf.path, &format!("{group}/{name}"))?;
                let parent = fp.parent().ok_or_else(|| format!("LOCK AFFINITY: {group}/{name} has no parent dir"))?;
                if parent != expected_dir {
                    return Err(format!(
                        "LOCK AFFINITY VIOLATION in `{group}/{name}`: parent `{}` != `{group}.dir` `{}`",
                        parent.display(),
                        expected_dir.display()
                    ));
                }
            }
            Ok(())
        };
        check_dir_affinity("verus_core", &verus_core_dir, &verus_core_files)?;
        check_dir_affinity("verus_host", &verus_host_dir, &verus_host_files)?;

        // Daybreak #3 Finding #3: Bind and canonicalize the selected Rust sysroot, verify
        // every toolchain binary lives at its exact canonical path under `sysroot_dir`, and
        // load + cross-check the complete canonical `tools/sysroot.lock.json` library closure.
        let raw_sysroot = PathBuf::from(expand_env_vars(tc.get("sysroot")?.as_str()?)?);
        let canon_sysroot = canon_dir(&raw_sysroot, "toolchain.sysroot")?;
        let expected_bin_dir = canon_sysroot.join("bin");
        let expected_tbin_dir = canon_sysroot
            .join("lib")
            .join("rustlib")
            .join("x86_64-pc-windows-msvc")
            .join("bin");

        let rustc_lf = toolchain_binaries
            .get("rustc.exe")
            .ok_or_else(|| "tools.lock.json missing toolchain/rustc.exe".to_string())?;
        let rustc_canon = canon_dir(&rustc_lf.path, "toolchain/rustc.exe")?;
        if rustc_canon != expected_bin_dir.join("rustc.exe") {
            return Err(format!(
                "LOCK AFFINITY VIOLATION: rustc.exe `{}` != expected `{}`",
                rustc_canon.display(),
                expected_bin_dir.join("rustc.exe").display()
            ));
        }
        let mut saw_driver = false;
        for (name, lf) in &toolchain_binaries {
            let fp = canon_dir(&lf.path, &format!("toolchain/{name}"))?;
            if name.starts_with("rustc_driver-") && name.ends_with(".dll") {
                saw_driver = true;
                if fp != expected_bin_dir.join(name) {
                    return Err(format!(
                        "LOCK AFFINITY VIOLATION in `toolchain/{name}`: `{}` != `{}`",
                        fp.display(),
                        expected_bin_dir.join(name).display()
                    ));
                }
            } else if name == "rust-lld.exe" || name == "llvm-objdump.exe" {
                if fp != expected_tbin_dir.join(name) {
                    return Err(format!(
                        "LOCK AFFINITY VIOLATION in `toolchain/{name}`: `{}` != `{}`",
                        fp.display(),
                        expected_tbin_dir.join(name).display()
                    ));
                }
            }
        }
        if !saw_driver {
            return Err("LOCK AFFINITY: tools.lock.json missing pinned rustc_driver-*.dll".into());
        }

        // Cross-check canonical `toolchain.sysroot_manifest` entry against `tools/sysroot.lock.json`
        let canon_sm = canon_tc.get("sysroot_manifest")?;
        let canon_sm_size = canon_sm.get("size")?.as_u64()?;
        let canon_sm_sha = canon_sm.get("sha256")?.as_str()?.to_ascii_lowercase();
        let canon_sm_closure = canon_sm.get("closure_sha256")?.as_str()?.to_ascii_lowercase();
        let canon_sm_count = canon_sm.get("file_count")?.as_u64()? as usize;
        let active_sm = tc.get("sysroot_manifest")?;
        if active_sm.get("size")?.as_u64()? != canon_sm_size
            || active_sm.get("sha256")?.as_str()?.to_ascii_lowercase() != canon_sm_sha
            || active_sm.get("closure_sha256")?.as_str()?.to_ascii_lowercase() != canon_sm_closure
        {
            return Err("LOCK TAMPER: active toolchain.sysroot_manifest disagrees with canonical tools/tools.lock.json".into());
        }
        let sysroot_manifest_path = canonical_lock_path
            .parent()
            .ok_or_else(|| "canonical lock has no parent dir".to_string())?
            .join("sysroot.lock.json");
        let mut sm_file = open_read_pinned(&sysroot_manifest_path)?;
        let (sm_actual_size, sm_actual_sha) = hash_open_file_hex(&mut sm_file)?;
        if sm_actual_size != canon_sm_size || sm_actual_sha != canon_sm_sha {
            return Err(format!(
                "SYSROOT MANIFEST TAMPER ({}): expected size={canon_sm_size} sha256={canon_sm_sha}, got size={sm_actual_size} sha256={sm_actual_sha}",
                sysroot_manifest_path.display()
            ));
        }
        let sm_text = fs::read_to_string(&sysroot_manifest_path)
            .map_err(|e| format!("failed to read {}: {e}", sysroot_manifest_path.display()))?;
        let sm_root = parse_json(&sm_text)?;
        if sm_root.get("toolchain")?.as_str()? != canon_tc_name {
            return Err("SYSROOT MANIFEST toolchain mismatch".into());
        }
        let sm_files_obj = sm_root.get("files")?.as_obj()?;
        if sm_files_obj.len() != canon_sm_count || sm_files_obj.is_empty() {
            return Err(format!(
                "SYSROOT MANIFEST count mismatch: expected {canon_sm_count}, got {}",
                sm_files_obj.len()
            ));
        }
        let mut sysroot_files = BTreeMap::new();
        let mut closure_hasher = crate::sha256::Sha256::new();
        for (rel, val) in sm_files_obj {
            if rel.contains("..") || rel.starts_with('/') || rel.starts_with('\\') {
                return Err(format!("SYSROOT MANIFEST invalid relative path: `{rel}`"));
            }
            let sz = val.get("size")?.as_u64()?;
            let sh = val.get("sha256")?.as_str()?.to_ascii_lowercase();
            closure_hasher.update(format!("{rel}\0{sz}\0{sh}\n").as_bytes());
            let mut full = canon_sysroot.clone();
            for part in rel.split('/') {
                full.push(part);
            }
            sysroot_files.insert(rel.clone(), LockedFile { path: full, size: sz, sha256: sh });
        }
        let computed_closure = crate::sha256::to_hex(&closure_hasher.finalize());
        if computed_closure != canon_sm_closure {
            return Err(format!(
                "SYSROOT MANIFEST closure_sha256 mismatch: expected {canon_sm_closure}, computed {computed_closure}"
            ));
        }

        // Enforce strict QEMU directory affinity and cross-check + load `tools/qemu.lock.json`
        // so the host QMP oracle cannot load tampered or unlisted runtime DLLs from `qemu.dir`.
        let canon_qemu_dir = canon_dir(&raw_qemu_dir, "qemu.dir")?;
        let qemu_exe_lf = qemu_files
            .get("qemu-system-x86_64.exe")
            .ok_or_else(|| "tools.lock.json missing qemu/qemu-system-x86_64.exe".to_string())?;
        let qemu_exe_canon = canon_dir(&qemu_exe_lf.path, "qemu/qemu-system-x86_64.exe")?;
        if qemu_exe_canon != canon_qemu_dir.join("qemu-system-x86_64.exe") {
            return Err(format!(
                "LOCK AFFINITY VIOLATION in `qemu/qemu-system-x86_64.exe`: `{}` != `{}`",
                qemu_exe_canon.display(),
                canon_qemu_dir.join("qemu-system-x86_64.exe").display()
            ));
        }
        let ovmf_lf = qemu_files
            .get("edk2-x86_64-code.fd")
            .ok_or_else(|| "tools.lock.json missing qemu/edk2-x86_64-code.fd".to_string())?;
        let ovmf_canon = canon_dir(&ovmf_lf.path, "qemu/edk2-x86_64-code.fd")?;
        let expected_ovmf = canon_qemu_dir.join("share").join("edk2-x86_64-code.fd");
        if ovmf_canon != expected_ovmf {
            return Err(format!(
                "LOCK AFFINITY VIOLATION in `qemu/edk2-x86_64-code.fd`: `{}` != `{}`",
                ovmf_canon.display(),
                expected_ovmf.display()
            ));
        }

        let canon_qm = canon_root.get("qemu")?;
        let canon_qdm = canon_qm.get("dll_manifest")?;
        let canon_qdm_size = canon_qdm.get("size")?.as_u64()?;
        let canon_qdm_sha = canon_qdm.get("sha256")?.as_str()?.to_ascii_lowercase();
        let canon_qdm_closure = canon_qdm.get("closure_sha256")?.as_str()?.to_ascii_lowercase();
        let canon_qdm_count = canon_qdm.get("file_count")?.as_u64()? as usize;
        let active_qdm = qm.get("dll_manifest")?;
        if active_qdm.get("size")?.as_u64()? != canon_qdm_size
            || active_qdm.get("sha256")?.as_str()?.to_ascii_lowercase() != canon_qdm_sha
            || active_qdm.get("closure_sha256")?.as_str()?.to_ascii_lowercase() != canon_qdm_closure
            || active_qdm.get("file_count")?.as_u64()? as usize != canon_qdm_count
        {
            return Err("LOCK TAMPER: active qemu.dll_manifest disagrees with canonical tools/tools.lock.json".into());
        }
        let qemu_manifest_path = canonical_lock_path
            .parent()
            .ok_or_else(|| "canonical lock has no parent dir".to_string())?
            .join("qemu.lock.json");
        let mut qm_file = open_read_pinned(&qemu_manifest_path)?;
        let (qm_actual_size, qm_actual_sha) = hash_open_file_hex(&mut qm_file)?;
        if qm_actual_size != canon_qdm_size || qm_actual_sha != canon_qdm_sha {
            return Err(format!(
                "QEMU DLL MANIFEST TAMPER ({}): expected size={canon_qdm_size} sha256={canon_qdm_sha}, got size={qm_actual_size} sha256={qm_actual_sha}",
                qemu_manifest_path.display()
            ));
        }
        let qm_text = fs::read_to_string(&qemu_manifest_path)
            .map_err(|e| format!("failed to read {}: {e}", qemu_manifest_path.display()))?;
        let qm_root = parse_json(&qm_text)?;
        let qm_files_obj = qm_root.get("files")?.as_obj()?;
        if qm_files_obj.len() != canon_qdm_count || qm_files_obj.is_empty() {
            return Err(format!(
                "QEMU DLL MANIFEST count mismatch: expected {canon_qdm_count}, got {}",
                qm_files_obj.len()
            ));
        }
        let mut qemu_dll_files = BTreeMap::new();
        let mut qemu_closure_hasher = crate::sha256::Sha256::new();
        for (rel, val) in qm_files_obj {
            if rel.contains("..") || rel.contains('/') || rel.contains('\\') || !rel.to_ascii_lowercase().ends_with(".dll") {
                return Err(format!("QEMU DLL MANIFEST invalid DLL entry: `{rel}`"));
            }
            let sz = val.get("size")?.as_u64()?;
            let sh = val.get("sha256")?.as_str()?.to_ascii_lowercase();
            qemu_closure_hasher.update(format!("{rel}\0{sz}\0{sh}\n").as_bytes());
            let full = canon_qemu_dir.join(rel);
            qemu_dll_files.insert(rel.clone(), LockedFile { path: full, size: sz, sha256: sh });
        }
        let computed_qemu_closure = crate::sha256::to_hex(&qemu_closure_hasher.finalize());
        if computed_qemu_closure != canon_qdm_closure {
            return Err(format!(
                "QEMU DLL MANIFEST closure_sha256 mismatch: expected {canon_qdm_closure}, computed {computed_qemu_closure}"
            ));
        }

        let sysroot_dir = strip_verbatim_prefix(&canon_sysroot);
        let qemu_dir = strip_verbatim_prefix(&canon_qemu_dir);

        Ok(Self {
            lock_path: lock_path.to_path_buf(),
            lock_sha256,
            toolchain_name,
            sysroot_dir,
            sysroot_closure_sha256: computed_closure,
            sysroot_files,
            toolchain_binaries,
            verus_core_dir,
            verus_core_files,
            verus_host_dir,
            verus_host_files,
            qemu_dir,
            qemu_closure_sha256: computed_qemu_closure,
            qemu_dll_files,
            qemu_files,
            pinned_handles: std::sync::Mutex::new(Vec::new()),
        })
    }

    pub fn rustc_exe(&self) -> Result<&LockedFile, String> {
        self.toolchain_binaries
            .get("rustc.exe")
            .ok_or_else(|| "tools.lock.json missing rustc.exe".into())
    }

    pub fn objdump_exe(&self) -> Result<&LockedFile, String> {
        self.toolchain_binaries
            .get("llvm-objdump.exe")
            .ok_or_else(|| "tools.lock.json missing llvm-objdump.exe".into())
    }

    pub fn lld_exe(&self) -> Result<&LockedFile, String> {
        self.toolchain_binaries
            .get("rust-lld.exe")
            .ok_or_else(|| "tools.lock.json missing rust-lld.exe".into())
    }

    pub fn qemu_exe(&self) -> Result<&LockedFile, String> {
        self.qemu_files
            .get("qemu-system-x86_64.exe")
            .ok_or_else(|| "tools.lock.json missing qemu-system-x86_64.exe".into())
    }

    pub fn ovmf_fd(&self) -> Result<&LockedFile, String> {
        self.qemu_files
            .get("edk2-x86_64-code.fd")
            .ok_or_else(|| "tools.lock.json missing edk2-x86_64-code.fd".into())
    }

    pub fn z3_exe(&self) -> Result<&LockedFile, String> {
        self.verus_core_files
            .get("z3.exe")
            .ok_or_else(|| "tools.lock.json missing verus_core/z3.exe".into())
    }

    pub fn z3_host_exe(&self) -> Result<&LockedFile, String> {
        self.verus_host_files
            .get("z3.exe")
            .ok_or_else(|| "tools.lock.json missing verus_host/z3.exe".into())
    }

    /// Gate 1: Verify exact byte size and SHA-256 of EVERY locked binary & artifact directly
    /// over open `FILE_SHARE_READ` handles, and retain those handles for the lifetime of `ToolLock`
    /// to prevent check-then-exec TOCTOU replacement (NEON-1).
    /// Directory membership audit over sysroot `lib/`, sysroot `bin/`, `qemu.dir`,
    /// `verus_core_dir`, and `verus_host_dir`. Called after pinning in `check_all` and again
    /// before reporting success in single-session `verify-step` (Fable Inv #6).
    pub fn verify_dirs_clean(&self) -> Vec<String> {
        let mut errors = Vec::new();
        let tlib_dir = self
            .sysroot_dir
            .join("lib")
            .join("rustlib")
            .join("x86_64-pc-windows-msvc")
            .join("lib");
        match fs::read_dir(&tlib_dir) {
            Ok(rd) => {
                for ent_res in rd {
                    let ent = match ent_res {
                        Ok(e) => e,
                        Err(e) => {
                            errors.push(format!("FAILED entry in sysroot target lib dir {}: {e}", tlib_dir.display()));
                            continue;
                        }
                    };
                    let p = ent.path();
                    let ft = match ent.file_type() {
                        Ok(t) => t,
                        Err(e) => {
                            errors.push(format!("FAILED file_type {}: {e}", p.display()));
                            continue;
                        }
                    };
                    if ft.is_file() {
                        let is_pdb = p
                            .extension()
                            .and_then(|s| s.to_str())
                            .map(|e| e.eq_ignore_ascii_case("pdb"))
                            .unwrap_or(false);
                        if !is_pdb {
                            let fname = ent.file_name().to_string_lossy().into_owned();
                            let rel = format!("lib/rustlib/x86_64-pc-windows-msvc/lib/{fname}");
                            if !self.sysroot_files.contains_key(&rel) {
                                errors.push(format!("UNLISTED SYSROOT LIBRARY: {rel}"));
                            }
                        }
                    }
                }
            }
            Err(e) => errors.push(format!("FAILED reading sysroot target lib dir {}: {e}", tlib_dir.display())),
        }
        let bin_dir = self.sysroot_dir.join("bin");
        match fs::read_dir(&bin_dir) {
            Ok(rd) => {
                for ent_res in rd {
                    let ent = match ent_res {
                        Ok(e) => e,
                        Err(e) => {
                            errors.push(format!("FAILED entry in sysroot bin dir {}: {e}", bin_dir.display()));
                            continue;
                        }
                    };
                    let p = ent.path();
                    let ft = match ent.file_type() {
                        Ok(t) => t,
                        Err(e) => {
                            errors.push(format!("FAILED file_type {}: {e}", p.display()));
                            continue;
                        }
                    };
                    if ft.is_file() {
                        let is_dll = p
                            .extension()
                            .and_then(|s| s.to_str())
                            .map(|e| e.eq_ignore_ascii_case("dll"))
                            .unwrap_or(false);
                        if is_dll {
                            let fname = ent.file_name().to_string_lossy().into_owned();
                            let rel = format!("bin/{fname}");
                            if !self.sysroot_files.contains_key(&rel) {
                                errors.push(format!("UNLISTED SYSROOT BIN DLL: {rel}"));
                            }
                        }
                    }
                }
            }
            Err(e) => errors.push(format!("FAILED reading sysroot bin dir {}: {e}", bin_dir.display())),
        }

        // Reject ANY unlisted `.dll` in `qemu.dir`, and ANY unlisted file (`.dll`, `.rlib`,
        // `.rmeta`, `.vir`, `.exe`, etc., except unused shipped `cargo-verus.exe`) in
        // `verus_core_dir` and `verus_host_dir`.
        for (dir_label, dir_path, map, dll_only) in [
            ("QEMU", &self.qemu_dir, &self.qemu_dll_files, true),
            ("VERUS_CORE", &self.verus_core_dir, &self.verus_core_files, false),
            ("VERUS_HOST", &self.verus_host_dir, &self.verus_host_files, false),
        ] {
            match fs::read_dir(dir_path) {
                Ok(rd) => {
                    for ent_res in rd {
                        let ent = match ent_res {
                            Ok(e) => e,
                            Err(e) => {
                                errors.push(format!("FAILED entry in {dir_label} dir {}: {e}", dir_path.display()));
                                continue;
                            }
                        };
                        let p = ent.path();
                        let ft = match ent.file_type() {
                            Ok(t) => t,
                            Err(e) => {
                                errors.push(format!("FAILED file_type {}: {e}", p.display()));
                                continue;
                            }
                        };
                        if ft.is_file() {
                            let fname = ent.file_name().to_string_lossy().into_owned();
                            if dll_only {
                                let is_dll = p
                                    .extension()
                                    .and_then(|s| s.to_str())
                                    .map(|e| e.eq_ignore_ascii_case("dll"))
                                    .unwrap_or(false);
                                if is_dll && !map.contains_key(&fname) {
                                    errors.push(format!("UNLISTED {dir_label} DLL: {fname}"));
                                }
                            } else if !fname.eq_ignore_ascii_case("cargo-verus.exe")
                                && !map.contains_key(&fname)
                            {
                                errors.push(format!("UNLISTED {dir_label} FILE: {fname}"));
                            }
                        }
                    }
                }
                Err(e) => errors.push(format!("FAILED reading {dir_label} dir {}: {e}", dir_path.display())),
            }
        }
        errors
    }

    pub fn check_all(&self) -> Vec<String> {
        let t_g1 = std::time::Instant::now();
        let groups: [(&str, &BTreeMap<String, LockedFile>); 6] = [
            ("toolchain", &self.toolchain_binaries),
            ("sysroot", &self.sysroot_files),
            ("verus_core", &self.verus_core_files),
            ("verus_host", &self.verus_host_files),
            ("qemu", &self.qemu_files),
            ("qemu_dll", &self.qemu_dll_files),
        ];
        let mut items: Vec<(String, &LockedFile)> = Vec::new();
        for (gname, map) in groups {
            for (name, info) in map {
                items.push((format!("{gname}/{name}"), info));
            }
        }
        let total_entries = items.len();
        // Largest-first 8-worker parallel hash & pin with safe same-canonical-path dedup
        // (Fable 5.2 rules: open & pin first handle with FILE_SHARE_READ, canonicalize AFTER pin,
        // skip re-hash ONLY when canonical path + expected size + expected sha256 match identically,
        // and still open & retain a separate pinned handle for every duplicate slot so handles == entries).
        let mut order: Vec<usize> = (0..total_entries).collect();
        order.sort_by(|&a, &b| items[b].1.size.cmp(&items[a].1.size));

        let mut errors = Vec::new();
        let mut first_by_canon: BTreeMap<String, (usize, u64, String)> = BTreeMap::new();
        let mut hash_indices: Vec<usize> = Vec::with_capacity(total_entries);
        let mut dedup_pairs: Vec<(usize, usize)> = Vec::new();
        for &idx in &order {
            let (ref label, info) = items[idx];
            let exp_sha = info.sha256.to_ascii_lowercase();
            match fs::canonicalize(&info.path) {
                Ok(cp) => {
                    let key = cp.to_string_lossy().to_ascii_lowercase();
                    if let Some(&(primary_idx, p_sz, ref p_sha)) = first_by_canon.get(&key) {
                        if p_sz != info.size || *p_sha != exp_sha {
                            errors.push(format!(
                                "CONFLICTING LOCK EXPECTATIONS ON SAME PATH {label}: primary slot {primary_idx} vs slot {idx}"
                            ));
                            hash_indices.push(idx);
                        } else {
                            dedup_pairs.push((idx, primary_idx));
                        }
                    } else {
                        first_by_canon.insert(key, (idx, info.size, exp_sha));
                        hash_indices.push(idx);
                    }
                }
                Err(_) => hash_indices.push(idx),
            }
        }

        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let worker_count = 8usize.min(hash_indices.len().max(1));
        let per_worker: Vec<Result<Vec<(usize, Result<(u64, File, String), String>)>, String>> = std::thread::scope(|s| {
            let mut hs = Vec::with_capacity(worker_count);
            for _ in 0..worker_count {
                let hash_ref = &hash_indices;
                let items_ref = &items;
                let next_ref = &next_idx;
                hs.push(s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if pos >= hash_ref.len() {
                            break;
                        }
                        let idx = hash_ref[pos];
                        let (ref label, info) = items_ref[idx];
                        let r = match open_read_pinned(&info.path) {
                            Err(_) => Err(format!("MISSING locked tool {label}: {}", info.path.display())),
                            Ok(mut f) => match hash_open_file_hex(&mut f) {
                                Err(e) => Err(format!("HASH ERROR {label}: {e}")),
                                Ok((actual_size, actual_sha)) => {
                                    if actual_size != info.size {
                                        Err(format!(
                                            "SIZE MISMATCH {label}: expected {}, got {actual_size}",
                                            info.size
                                        ))
                                    } else if actual_sha != info.sha256.to_ascii_lowercase() {
                                        Err(format!(
                                            "SHA-256 MISMATCH {label}: expected {}..., got {}...",
                                            &info.sha256[..16.min(info.sha256.len())],
                                            &actual_sha[..16.min(actual_sha.len())]
                                        ))
                                    } else {
                                        let post_pin_canon = fs::canonicalize(&info.path)
                                            .map(|c| c.to_string_lossy().to_ascii_lowercase())
                                            .unwrap_or_default();
                                        Ok((actual_size, f, post_pin_canon))
                                    }
                                }
                            },
                        };
                        local.push((idx, r));
                    }
                    local
                }));
            }
            hs.into_iter()
                .map(|h| h.join().map_err(|_| "Gate 1 hash worker panicked".to_string()))
                .collect()
        });

        let mut slots: Vec<Option<Result<(u64, File, String), String>>> =
            (0..total_entries).map(|_| None).collect();
        for wr in per_worker {
            match wr {
                Ok(vec) => {
                    for (idx, r) in vec {
                        if slots[idx].is_some() {
                            errors.push(format!("GATE 1 DUPLICATE WORKER SLOT {idx}"));
                        } else {
                            slots[idx] = Some(r);
                        }
                    }
                }
                Err(e) => errors.push(e),
            }
        }
        // Resolve same-path duplicate entries AFTER primary handles are pinned: re-canonicalize under pin,
        // verify exact identity, and open an independent FILE_SHARE_READ handle for each duplicate slot.
        let mut skipped_rehash = 0usize;
        for (dup_idx, primary_idx) in dedup_pairs {
            let (ref label, info) = items[dup_idx];
            let primary_canon = match slots[primary_idx] {
                Some(Ok((_, _, ref c))) if !c.is_empty() => Some(c.clone()),
                _ => None,
            };
            let res = match (primary_canon, open_read_pinned(&info.path)) {
                (Some(pc), Ok(f)) => {
                    let dup_canon = fs::canonicalize(&info.path)
                        .map(|c| c.to_string_lossy().to_ascii_lowercase())
                        .unwrap_or_default();
                    if dup_canon == pc {
                        skipped_rehash += 1;
                        Ok((info.size, f, dup_canon))
                    } else {
                        // Ambiguous path changed: fall back to full hash immediately
                        let mut f2 = f;
                        match hash_open_file_hex(&mut f2) {
                            Ok((sz, sha)) if sz == info.size && sha == info.sha256.to_ascii_lowercase() => {
                                Ok((sz, f2, dup_canon))
                            }
                            Ok((sz, _)) => Err(format!("DEDUP FALLBACK MISMATCH {label}: size={sz}")),
                            Err(e) => Err(format!("DEDUP FALLBACK HASH ERROR {label}: {e}")),
                        }
                    }
                }
                (_, Err(_)) => Err(format!("MISSING locked tool {label}: {}", info.path.display())),
                (None, Ok(_)) => Err(format!("PRIMARY PIN FAILED FOR DEDUP {label}")),
            };
            slots[dup_idx] = Some(res);
        }

        let hashed_count = total_entries.saturating_sub(skipped_rehash);
        let mut handles = Vec::with_capacity(total_entries);
        let mut total_bytes = 0u64;
        for (idx, slot) in slots.into_iter().enumerate() {
            match slot {
                Some(Ok((sz, f, _))) => {
                    total_bytes = total_bytes.saturating_add(sz);
                    handles.push(f);
                }
                Some(Err(e)) => errors.push(e),
                None => errors.push(format!("GATE 1 MISSING WORKER RESULT FOR SLOT {idx}")),
            }
        }
        if errors.is_empty() && handles.len() != total_entries {
            errors.push(format!(
                "PIN COUNT MISMATCH: pinned {} handles for {} locked entries",
                handles.len(),
                total_entries
            ));
        }
        if errors.is_empty() && hashed_count + skipped_rehash != total_entries {
            errors.push(format!(
                "HASH ACCOUNTING MISMATCH: hashed({hashed_count}) + skipped({skipped_rehash}) != {total_entries}"
            ));
        }

        // Retain all verified FILE_SHARE_READ handles before auditing directory membership.
        match self.pinned_handles.lock() {
            Ok(mut guard) => *guard = handles,
            Err(_) => errors.push("GATE 1 PINNED HANDLES MUTEX POISONED".into()),
        }
        errors.extend(self.verify_dirs_clean());

        eprintln!(
            "[gate1] entries={} hashed={} skipped={} bytes={} errors={} ms={}",
            total_entries,
            hashed_count,
            skipped_rehash,
            total_bytes,
            errors.len(),
            t_g1.elapsed().as_millis()
        );
        errors
    }
}