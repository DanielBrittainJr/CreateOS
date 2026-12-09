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
    pub toolchain_binaries: BTreeMap<String, LockedFile>,
    pub verus_core_dir: PathBuf,
    pub verus_core_files: BTreeMap<String, LockedFile>,
    pub verus_host_dir: PathBuf,
    pub verus_host_files: BTreeMap<String, LockedFile>,
    pub qemu_files: BTreeMap<String, LockedFile>,
    /// Open read-only `FILE_SHARE_READ` handles retained across the build run to eliminate
    /// check-then-exec TOCTOU replacement of toolchain, Verus, QEMU, and OVMF artifacts (NEON-1).
    pinned_handles: std::cell::RefCell<Vec<File>>,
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

        let rustc_lf = toolchain_binaries
            .get("rustc.exe")
            .ok_or_else(|| "tools.lock.json missing toolchain/rustc.exe".to_string())?;
        let rustc_canon = canon_dir(&rustc_lf.path, "toolchain/rustc.exe")?;
        let rustc_parent = rustc_canon
            .parent()
            .ok_or_else(|| "LOCK AFFINITY: rustc.exe has no parent dir".to_string())?;
        let mut saw_driver = false;
        for (name, lf) in &toolchain_binaries {
            if name.starts_with("rustc_driver-") && name.ends_with(".dll") {
                saw_driver = true;
                let dp = canon_dir(&lf.path, &format!("toolchain/{name}"))?;
                let dparent = dp.parent().ok_or_else(|| format!("LOCK AFFINITY: {name} has no parent dir"))?;
                if dparent != rustc_parent {
                    return Err(format!(
                        "LOCK AFFINITY VIOLATION in `toolchain/{name}`: parent `{}` != rustc.exe dir `{}`",
                        dparent.display(),
                        rustc_parent.display()
                    ));
                }
            }
        }
        if !saw_driver {
            return Err("LOCK AFFINITY: tools.lock.json missing pinned rustc_driver-*.dll".into());
        }

        Ok(Self {
            lock_path: lock_path.to_path_buf(),
            lock_sha256,
            toolchain_name,
            toolchain_binaries,
            verus_core_dir,
            verus_core_files,
            verus_host_dir,
            verus_host_files,
            qemu_files,
            pinned_handles: std::cell::RefCell::new(Vec::new()),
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

    /// Gate 1: Verify exact byte size and SHA-256 of EVERY locked binary & artifact directly
    /// over open `FILE_SHARE_READ` handles, and retain those handles for the lifetime of `ToolLock`
    /// to prevent check-then-exec TOCTOU replacement (NEON-1).
    pub fn check_all(&self) -> Vec<String> {
        let mut errors = Vec::new();
        let mut handles = Vec::new();
        let groups: [(&str, &BTreeMap<String, LockedFile>); 4] = [
            ("toolchain", &self.toolchain_binaries),
            ("verus_core", &self.verus_core_files),
            ("verus_host", &self.verus_host_files),
            ("qemu", &self.qemu_files),
        ];
        for (gname, map) in groups {
            for (name, info) in map {
                let label = format!("{gname}/{name}");
                let mut f = match open_read_pinned(&info.path) {
                    Ok(f) => f,
                    Err(_) => {
                        errors.push(format!("MISSING locked tool {label}: {}", info.path.display()));
                        continue;
                    }
                };
                match hash_open_file_hex(&mut f) {
                    Ok((actual_size, actual_sha)) => {
                        if actual_size != info.size {
                            errors.push(format!(
                                "SIZE MISMATCH {label}: expected {}, got {actual_size}",
                                info.size
                            ));
                            continue;
                        }
                        if actual_sha != info.sha256.to_ascii_lowercase() {
                            errors.push(format!(
                                "SHA-256 MISMATCH {label}: expected {}..., got {}...",
                                &info.sha256[..16.min(info.sha256.len())],
                                &actual_sha[..16.min(actual_sha.len())]
                            ));
                            continue;
                        }
                        handles.push(f);
                    }
                    Err(e) => errors.push(format!("HASH ERROR {label}: {e}")),
                }
            }
        }
        *self.pinned_handles.borrow_mut() = handles;
        errors
    }
}