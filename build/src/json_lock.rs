//! Minimal strict JSON parser + `tools/tools.lock.json` loader + Gate 1 SHA-256 tool lock verifier.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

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

#[derive(Debug, Clone)]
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

impl ToolLock {
    pub fn load(lock_path: &Path) -> Result<Self, String> {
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

    /// Gate 1: Verify exact byte size and SHA-256 of EVERY locked binary & artifact.
    pub fn check_all(&self) -> Vec<String> {
        let mut errors = Vec::new();
        let groups: [(&str, &BTreeMap<String, LockedFile>); 4] = [
            ("toolchain", &self.toolchain_binaries),
            ("verus_core", &self.verus_core_files),
            ("verus_host", &self.verus_host_files),
            ("qemu", &self.qemu_files),
        ];
        for (gname, map) in groups {
            for (name, info) in map {
                let label = format!("{gname}/{name}");
                let meta = match fs::metadata(&info.path) {
                    Ok(m) => m,
                    Err(_) => {
                        errors.push(format!("MISSING locked tool {label}: {}", info.path.display()));
                        continue;
                    }
                };
                if meta.len() != info.size {
                    errors.push(format!(
                        "SIZE MISMATCH {label}: expected {}, got {}",
                        info.size,
                        meta.len()
                    ));
                    continue;
                }
                match sha256_file(&info.path) {
                    Ok(actual) => {
                        if actual != info.sha256 {
                            errors.push(format!(
                                "SHA-256 MISMATCH {label}: expected {}..., got {}...",
                                &info.sha256[..16.min(info.sha256.len())],
                                &actual[..16.min(actual.len())]
                            ));
                        }
                    }
                    Err(e) => errors.push(format!("HASH ERROR {label}: {e}")),
                }
            }
        }
        errors
    }
}