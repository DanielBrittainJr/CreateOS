#!/usr/bin/env python3
"""
CreateOS v2 — M0 Mechanical Guardrails & Proof Gate Runner

Zero external dependencies (Python 3 stdlib + locked rustc/verus/llvm-objdump).
Implements all M0 gates from JOINT-FINAL-RECOMMENDATIONS-2026-12-07.md:
  1. SHA-256 tool lock verification (tools.lock.json)
  2. Trust-attribute / escape-hatch / float / asm-ratchet scanner
  3. Full-.vir SHA-256 content-hashed Verus proof runner (no mtime/size, no cut_for)
  4. Anti-vacuity plant verifier (assert(false) must fail)
  5. Post-link .efi SSE/AVX/MMX/x87 binary scanner (llvm-objdump)
  6. PE/COFF .pdata/.xdata UNWIND_CODE stack-frame depth gate
  7. Built-in planted-fault self-test suite (--self-test)
"""

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_LOCK = HERE / "tools.lock.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_lock(lock_path: Path) -> dict:
    with open(lock_path, "r", encoding="utf-8") as f:
        return json.load(f)


# ---------------------------------------------------------------------------
# Gate 1: SHA-256 Tool Lock Verification
# ---------------------------------------------------------------------------
def check_lock(lock_path: Path) -> list[str]:
    lock = load_lock(lock_path)
    errors = []
    entries = []
    for name, info in lock["toolchain"]["binaries"].items():
        entries.append((f"toolchain/{name}", info))
    for group in ("verus_core", "verus_host", "qemu"):
        for name, info in lock[group]["files"].items():
            entries.append((f"{group}/{name}", info))

    for label, info in entries:
        p = Path(info["path"])
        if not p.exists():
            errors.append(f"MISSING locked tool {label}: {p}")
            continue
        actual_size = p.stat().st_size
        if actual_size != info["size"]:
            errors.append(f"SIZE MISMATCH {label}: expected {info['size']}, got {actual_size}")
            continue
        actual_hash = sha256_file(p)
        if actual_hash != info["sha256"]:
            errors.append(f"SHA-256 MISMATCH {label}: expected {info['sha256'][:16]}..., got {actual_hash[:16]}...")
    return errors


# ---------------------------------------------------------------------------
# Gate 2: Trust-Attribute, Escape-Hatch, Float & Asm-Ratchet Scanner
# ---------------------------------------------------------------------------
def strip_rust_comments_and_strings(src: str) -> str:
    """Replace comments and string literals with spaces while preserving line numbers."""
    out = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        # Line comment
        if ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        # Block comment (supports Rust nesting)
        elif ch == "/" and nxt == "*":
            depth = 1
            out.extend([" ", " "])
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    out.extend([" ", " "])
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    out.extend([" ", " "])
                    i += 2
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
        # Raw string r#"..."#
        elif ch == "r" and (nxt == '"' or nxt == "#"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                out.extend(" " * (j - i + 1))
                i = j + 1
                end_seq = '"' + ("#" * hashes)
                while i < n and not src.startswith(end_seq, i):
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
                if i < n:
                    out.extend(" " * len(end_seq))
                    i += len(end_seq)
            else:
                out.append(ch)
                i += 1
        # Normal string
        elif ch == '"':
            out.append(" ")
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else " ")
                    out.append(" ")
                    i += 2
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            if i < n:
                out.append(" ")
                i += 1
        # Char literal (avoid lifetimes like 'a)
        elif ch == "'" and i + 2 < n and (src[i + 1] == "\\" or src[i + 2] == "'"):
            out.append(" ")
            i += 1
            if i < n and src[i] == "\\":
                out.append(" ")
                i += 1
            while i < n and src[i] != "'" and src[i] != "\n":
                out.append(" ")
                i += 1
            if i < n and src[i] == "'":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


FORBIDDEN_PATTERNS = [
    ("assume", re.compile(r"\bassume\s*\(")),
    ("admit", re.compile(r"\badmit\s*\(")),
    ("external", re.compile(r"\b(?:verifier|verus)\s*::\s*external\b")),
    ("external_body", re.compile(r"\bexternal_body\b")),
    ("external_fn_specification", re.compile(r"\bexternal_fn_specification\b")),
    ("assume_specification", re.compile(r"\bassume_specification\b")),
    ("external_type_specification", re.compile(r"\bexternal_type_specification\b")),
    ("exec_allows_no_decreases_clause", re.compile(r"\bexec_allows_no_decreases_clause\b")),
    ("verus_keep_ghost", re.compile(r"\bverus_keep_ghost\b")),
    ("cut_for", re.compile(r"\bcut_for\b")),
    ("include_macro", re.compile(r"\binclude(?:_str|_bytes)?\s*!")),
    ("macro_rules", re.compile(r"\bmacro_rules\s*!")),
    ("use_alias", re.compile(r"\buse\b[^;\n]*\bas\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("asm", re.compile(r"\b(?:core\s*::\s*arch\s*::\s*)?(?:global_)?asm\s*!")),
]

KERNEL_FLOAT_PATTERN = re.compile(r"\b(f32|f64)\b")



def count_honest_asm_lines(raw: str) -> int:
    """Count non-empty lines inside every `asm!(...)` and `global_asm!(...)` block honestly."""
    total = 0
    for m in re.finditer(r"\b(?:core\s*::\s*arch\s*::\s*)?(?:global_)?asm\s*!\s*\(", raw):
        i = m.end()
        depth = 1
        while i < len(raw) and depth > 0:
            ch = raw[i]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            i += 1
        block = raw[m.end() : i - 1]
        for ln in block.splitlines():
            s = ln.strip()
            if s and not s.startswith("//") and s not in ('r#"', '"#', 'r"', '"'):
                total += 1
    return total


def scan_trust_file(
    path: Path,
    ban_floats: bool = True,
    allow_rules: set[str] | None = None,
) -> tuple[list[str], int]:
    """Return (violations, asm_line_count)."""
    allow = allow_rules or set()
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_rust_comments_and_strings(raw)
    violations = []
    asm_lines = count_honest_asm_lines(raw)

    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for tag, pat in FORBIDDEN_PATTERNS:
            if pat.search(line):
                if tag not in allow:
                    violations.append(f"{path}:{lineno}: forbidden `{tag}`: {raw.splitlines()[lineno-1].strip()}")
        if ban_floats and "floats" not in allow and KERNEL_FLOAT_PATTERN.search(line):
            violations.append(f"{path}:{lineno}: forbidden kernel float type: {raw.splitlines()[lineno-1].strip()}")
    return violations, asm_lines


# ---------------------------------------------------------------------------
# Gate 3: Full-.vir SHA-256 Content-Hashed Verus Proof Runner
# ---------------------------------------------------------------------------
def prove_with_cache(
    lock_path: Path,
    rs_file: Path,
    crate_name: str,
    out_dir: Path,
    cache_dir: Path,
    mode: str = "core",
    imports: list[tuple[str, Path, Path]] | None = None,
    export_vir: bool = False,
    compile_rlib: bool = False,
) -> tuple[bool, str, bool]:
    """
    Run Verus with full SHA-256 content caching (rs + all imported .vir + all locked Verus/Z3/vstd hashes).
    Returns (ok, output_text, cache_hit).
    """
    lock = load_lock(lock_path)
    verus_group = lock["verus_core"] if mode == "core" else lock["verus_host"]
    verus_dir = Path(verus_group["dir"])
    verus_exe = verus_dir / "verus.exe"

    imports = imports or []
    h = hashlib.sha256()
    h.update(b"createos-v2-proof-cache-v4\0")
    h.update(mode.encode() + b"\0")
    h.update(crate_name.encode() + b"\0")
    h.update(f"export={export_vir};compile={compile_rlib}\0".encode())
    h.update(lock["toolchain"]["binaries"]["rustc.exe"]["sha256"].encode() + b"\0")
    for fname in sorted(verus_group["files"]):
        h.update(fname.encode() + b"=" + verus_group["files"][fname]["sha256"].encode() + b"\0")
    h.update(b"SRC:" + sha256_file(rs_file).encode() + b"\0")
    for name, vir_path, rlib_path in sorted(imports, key=lambda x: x[0]):
        h.update(f"IMP:{name}:".encode() + sha256_file(vir_path).encode() + b"\0")
        if rlib_path and rlib_path.exists():
            h.update(f"RLIB:{name}:".encode() + sha256_file(rlib_path).encode() + b"\0")
    cache_key = h.hexdigest()

    out_dir.mkdir(parents=True, exist_ok=True)
    cache_entry = cache_dir / cache_key
    vir_out = out_dir / f"{crate_name}.vir"
    rlib_out = out_dir / f"lib{crate_name}.rlib"

    manifest_path = cache_entry / "artifacts.json"
    if (cache_entry / "OK").exists() and manifest_path.exists():
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            cache_valid = manifest.get("key") == cache_key
            if cache_valid and export_vir:
                cv = cache_entry / f"{crate_name}.vir"
                cache_valid = cv.exists() and sha256_file(cv) == manifest.get("vir_sha256")
            if cache_valid and compile_rlib:
                cr = cache_entry / f"lib{crate_name}.rlib"
                cache_valid = cr.exists() and sha256_file(cr) == manifest.get("rlib_sha256")
        except Exception:
            cache_valid = False
        if cache_valid:
            if export_vir:
                vir_out.write_bytes((cache_entry / f"{crate_name}.vir").read_bytes())
            if compile_rlib:
                rlib_out.write_bytes((cache_entry / f"lib{crate_name}.rlib").read_bytes())
            return True, (cache_entry / "log.txt").read_text(encoding="utf-8"), True

    cmd = [
        str(verus_exe),
        str(rs_file),
        "--crate-name", crate_name,
        "--crate-type", "lib",
        "--triggers-mode", "silent",
    ]
    for name, vir_path, rlib_path in imports:
        cmd.extend(["--import", f"{name}={vir_path}"])
        if rlib_path:
            cmd.extend(["--extern", f"{name}={rlib_path}"])
    if export_vir:
        cmd.extend(["--export", str(vir_out)])
    if compile_rlib:
        cmd.extend(["--compile", "-C", "panic=abort", "-C", "overflow-checks=on", "-C", "opt-level=2", "-C", "target-feature=-sse,-sse2", "-C", "no-vectorize-loops", "-C", "no-vectorize-slp", "-o", str(rlib_out)])

    env = os.environ.copy()
    env["RUSTUP_TOOLCHAIN"] = lock["toolchain"]["name"]
    proc = subprocess.run(cmd, cwd=str(out_dir), env=env, capture_output=True, text=True)
    combined = (proc.stdout or "") + (proc.stderr or "")
    ok = proc.returncode == 0
    if ok:
        cache_entry.mkdir(parents=True, exist_ok=True)
        (cache_entry / "log.txt").write_text(combined, encoding="utf-8")
        manifest = {"key": cache_key}
        if export_vir and vir_out.exists():
            cv = cache_entry / f"{crate_name}.vir"
            cv.write_bytes(vir_out.read_bytes())
            manifest["vir_sha256"] = sha256_file(cv)
        if compile_rlib and rlib_out.exists():
            cr = cache_entry / f"lib{crate_name}.rlib"
            cr.write_bytes(rlib_out.read_bytes())
            manifest["rlib_sha256"] = sha256_file(cr)
        (cache_entry / "artifacts.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
        (cache_entry / "OK").write_text(cache_key, encoding="utf-8")
    return ok, combined, False


# ---------------------------------------------------------------------------
# Gate 5: Post-Link .efi SSE / AVX / MMX / x87 Scanner (via locked llvm-objdump)
# ---------------------------------------------------------------------------
SIMD_FP_REG_RE = re.compile(r"(?:\b(?:xmm[0-9]{1,2}|ymm[0-9]{1,2}|zmm[0-9]{1,2}|mm[0-7])\b|\bst\([0-7]\))", re.IGNORECASE)
SIMD_FP_MNEM_RE = re.compile(
    r"\t(v[a-z0-9]+|movaps|movups|movapd|movupd|movdqa|movdqu|movss|movsd|"
    r"addps|addpd|addss|addsd|subps|subpd|mulps|mulpd|divps|divpd|"
    r"xorps|xorpd|pxor|pand|por|pshuf[a-z]*|punpck[a-z]*|ldmxcsr|stmxcsr|fxsave|fxrstor|xsave|xrstor|"
    r"fld|fst|fstp|fadd|fmul|fdiv|fsub|fninit|finit)\b",
    re.IGNORECASE,
)


SYMBOL_HDR_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:")


def scan_efi_sse(lock_path: Path, efi_path: Path, allow_max_ldmxcsr: int = 0) -> list[str]:
    lock = load_lock(lock_path)
    objdump = lock["toolchain"]["binaries"]["llvm-objdump.exe"]["path"]
    proc = subprocess.run(
        [objdump, "-d", "--x86-asm-syntax=intel", str(efi_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    hits = []
    ldmxcsr_seen = 0
    for line in proc.stdout.splitlines():
        if ":" not in line or "\t" not in line:
            continue
        if SIMD_FP_REG_RE.search(line) or SIMD_FP_MNEM_RE.search(line):
            if (
                allow_max_ldmxcsr > 0
                and ldmxcsr_seen < allow_max_ldmxcsr
                and not SIMD_FP_REG_RE.search(line)
                and re.search(r"\tldmxcsr\b", line, re.IGNORECASE)
            ):
                ldmxcsr_seen += 1
                continue
            hits.append(line.strip())
    return hits


# ---------------------------------------------------------------------------
# Gate 6: PE/COFF .pdata / .xdata UNWIND_CODE Stack-Frame Gate
# ---------------------------------------------------------------------------
def inspect_efi_stack(efi_path: Path, max_single_frame_bytes: int = 8192) -> dict:
    data = efi_path.read_bytes()
    pe_off = struct.unpack_from("<I", data, 0x3C)[0]
    if data[pe_off : pe_off + 4] != b"PE\0\0":
        raise ValueError(f"{efi_path}: not a PE image")
    machine, nsec, _, _, _, opt_size, _ = struct.unpack_from("<HHIIIHH", data, pe_off + 4)
    if machine != 0x8664:
        raise ValueError(f"{efi_path}: unexpected PE machine {hex(machine)}")
    opt_off = pe_off + 24
    magic = struct.unpack_from("<H", data, opt_off)[0]
    if magic != 0x20B:
        raise ValueError(f"{efi_path}: not PE32+ (magic={hex(magic)})")
    dd_off = opt_off + 112
    exc_rva, exc_size = struct.unpack_from("<II", data, dd_off + 3 * 8)

    sec_off = opt_off + opt_size
    secs = []
    for i in range(nsec):
        s = sec_off + i * 40
        name = data[s : s + 8].rstrip(b"\0").decode("ascii", "replace")
        vsize, vrva, rsize, rptr, _, _, _, _, sflags = struct.unpack_from("<IIIIIIHHI", data, s + 8)
        secs.append((name, vrva, vsize, rptr, rsize, sflags))

    def rva_to_off(rva: int):
        for _, vrva, vsize, rptr, rsize, _ in secs:
            if vrva <= rva < vrva + max(vsize, rsize):
                return rptr + (rva - vrva)
        return None

    frames = []
    violations = []
    if exc_rva and exc_size:
        poff = rva_to_off(exc_rva)
        for i in range(exc_size // 12):
            beg, end, uw = struct.unpack_from("<III", data, poff + i * 12)
            uoff = rva_to_off(uw)
            if uoff is None:
                violations.append(f"fn[{i}] {hex(beg)}..{hex(end)}: unwind RVA {hex(uw)} unmapped")
                continue
            ver_flags, prolog, ncodes, _frame_reg = struct.unpack_from("<BBBB", data, uoff)
            flags = ver_flags >> 3
            codes = [struct.unpack_from("<H", data, uoff + 4 + 2 * j)[0] for j in range(ncodes)]
            sb = 0
            j = 0
            while j < ncodes:
                c = codes[j]
                op = (c >> 8) & 0xF
                info = (c >> 12) & 0xF
                if op == 0:  # UWOP_PUSH_NONVOL
                    sb += 8
                    j += 1
                elif op == 1:  # UWOP_ALLOC_LARGE
                    if info == 0:
                        sb += codes[j + 1] * 8
                        j += 2
                    else:
                        sb += codes[j + 1] | (codes[j + 2] << 16)
                        j += 3
                elif op == 2:  # UWOP_ALLOC_SMALL
                    sb += info * 8 + 8
                    j += 1
                elif op in (4, 6, 8):  # SAVE_NONVOL, EPILOG/SAVE_XMM128
                    j += 2
                elif op in (5, 7, 9):  # SAVE_NONVOL_FAR, SAVE_XMM128_FAR
                    j += 3
                elif op == 10:  # UWOP_PUSH_MACHFRAME
                    sb += 48 if info == 1 else 40
                    j += 1
                else:
                    j += 1
            # Chained unwind info (UNW_FLAG_CHAININFO = 4)
            if flags & 4:
                violations.append(f"fn[{i}] {hex(beg)}..{hex(end)}: chained UNWIND_INFO not yet supported (must audit)")
            frames.append({"begin": beg, "end": end, "prolog": prolog, "stack_bytes": sb})
            if sb > max_single_frame_bytes:
                violations.append(
                    f"fn[{i}] {hex(beg)}..{hex(end)}: frame {sb}B exceeds ceiling {max_single_frame_bytes}B"
                )
    if len(frames) == 0:
        violations.append("no .pdata unwind entries found (missing unwind table)")
    max_bytes = max((f["stack_bytes"] for f in frames), default=0)
    return {
        "entry_count": len(frames),
        "max_single_frame_bytes": max_bytes,
        "frames": frames,
        "violations": violations,
    }


# ---------------------------------------------------------------------------
# Gate 7: Planted-Fault Self-Test Suite
# ---------------------------------------------------------------------------
def run_self_test(lock_path: Path) -> int:
    print("=== M0 GATE SELF-TEST SUITE ===")
    # 1. Lock check
    lock_errs = check_lock(lock_path)
    if lock_errs:
        print("FAIL [Gate 1: tools.lock.json]:", lock_errs)
        return 1
    print("PASS [Gate 1: tools.lock.json] All locked tool SHA-256 hashes match.")

    with tempfile.TemporaryDirectory(prefix="createos-m0-selftest-") as tmp:
        tdir = Path(tmp)

        # 2. Planted trust escapes MUST be caught
        plants = {
            "assume.rs": "fn f() { assume(false); }\n",
            "ext_body.rs": "#[verifier::external_body]\nfn f() {}\n",
            "ghost_split.rs": "#[cfg(verus_keep_ghost)]\nfn f() {}\n",
            "kernel_float.rs": "fn f(x: f32) -> f32 { x }\n",
            "no_decreases.rs": "#[verifier::exec_allows_no_decreases_clause]\nfn f() {}\n",
        }
        for name, code in plants.items():
            p = tdir / name
            p.write_text(code, encoding="utf-8")
            v, _ = scan_trust_file(p, ban_floats=True)
            if not v:
                print(f"FAIL [Gate 2: trust plant {name}]: NOT CAUGHT!")
                return 1
        # Clean file with comment mentioning `assume(` must pass
        clean = tdir / "clean.rs"
        clean.write_text("// comment mentioning assume(false) and f32\nfn ok(x: u64) -> u64 { x }\n", encoding="utf-8")
        v, _ = scan_trust_file(clean, ban_floats=True)
        if v:
            print(f"FAIL [Gate 2: clean file false positive]: {v}")
            return 1
        print("PASS [Gate 2: trust scanner] Caught all 5 planted escapes; clean file passed.")
        for sample in ("  1000: 66 48 0f 6e c0\tmovq xmm0, rax", "  1005: c5 f5 ef c9\tvpxor ymm1, ymm1, ymm1", "  100a: d9 c0\tfld st(0)", "  100c: 0f 29 3c 24\tmovaps [rsp], xmm15"):
            if not SIMD_FP_REG_RE.search(sample):
                print(f"FAIL [Gate 5: SIMD/FP reg regex missed]: {sample}")
                return 1

        # 3. Verus proof + SHA-256 cache + anti-vacuity plant
        good_rs = tdir / "good.rs"
        good_rs.write_text(
            "use vstd::prelude::*;\nverus! {\npub fn add_one(x: u32) -> (r: u32) requires x < 100 ensures r == x + 1 { x + 1 }\n}\n",
            encoding="utf-8",
        )
        ok1, log1, hit1 = prove_with_cache(
            lock_path, good_rs, "good", tdir / "out1", tdir / "cache", mode="core", export_vir=True, compile_rlib=True
        )
        if not ok1 or hit1:
            print(f"FAIL [Gate 3: first prove]: ok={ok1} hit={hit1}\n{log1}")
            return 1
        ok2, log2, hit2 = prove_with_cache(
            lock_path, good_rs, "good", tdir / "out2", tdir / "cache", mode="core", export_vir=True, compile_rlib=True
        )
        if not ok2 or not hit2:
            print(f"FAIL [Gate 3: cached prove]: ok={ok2} hit={hit2}\n{log2}")
            return 1

        # Anti-vacuity plant: assert(false) MUST fail
        bad_rs = tdir / "vacuity_plant.rs"
        bad_rs.write_text(
            "use vstd::prelude::*;\nverus! {\npub proof fn must_fail() { assert(false); }\n}\n",
            encoding="utf-8",
        )
        ok_bad, _, _ = prove_with_cache(lock_path, bad_rs, "vacuity_plant", tdir / "out3", tdir / "cache", mode="core")
        if ok_bad:
            print("FAIL [Gate 4: anti-vacuity plant]: assert(false) was NOT rejected!")
            return 1
        print("PASS [Gate 3 & 4: Verus SHA-256 cache + anti-vacuity] Miss -> Hit verified; assert(false) rejected.")

        # 4. Build two tiny .efi binaries to self-test Gate 5 (SSE scanner) & Gate 6 (.pdata stack gate)
        lock = load_lock(lock_path)
        env = os.environ.copy()
        env["RUSTUP_TOOLCHAIN"] = lock["toolchain"]["name"]

        efi_src = tdir / "efi_test.rs"
        efi_src.write_text(
            """#![no_std]
#![no_main]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut u8, val: i32, n: usize) -> *mut u8 {
    let mut i = 0;
    while i < n { *dst.add(i) = val as u8; i += 1; }
    dst
}
#[inline(never)]
fn work(x: u64) -> u64 {
    let mut buf = [0u64; 64];
    buf[(x & 63) as usize] = x.wrapping_add(1);
    core::hint::black_box(&buf);
    buf[0]
}
#[no_mangle]
pub extern "efiapi" fn efi_main(_h: usize, _st: usize) -> usize { work(3) as usize }
""",
            encoding="utf-8",
        )
        base_args = [
            "rustc", "--edition", "2021", "--target", "x86_64-pc-windows-msvc",
            "-C", "panic=abort", "-C", "overflow-checks=on", "-C", "opt-level=2",
            "-C", "linker=rust-lld", "-C", "linker-flavor=lld-link",
            "-C", "link-arg=/subsystem:efi_application", "-C", "link-arg=/entry:efi_main",
            "-C", "link-arg=/nodefaultlib", "-C", "link-arg=/Brepro", "-C", "link-arg=/DEBUG:NONE",
        ]
        # (a) Planted SSE-leaking .efi (without no-vectorize flags) MUST be caught by Gate 5
        sse_efi = tdir / "sse_plant.efi"
        subprocess.run(base_args + [str(efi_src), "-o", str(sse_efi)], env=env, check=True, capture_output=True)
        sse_hits = scan_efi_sse(lock_path, sse_efi)
        if not sse_hits:
            print("FAIL [Gate 5: SSE plant]: expected auto-vectorized SSE hits in sse_plant.efi, got 0!")
            return 1

        # (b) Clean no-vectorize .efi MUST have 0 SSE/AVX hits and valid .pdata stack frame
        clean_efi = tdir / "clean.efi"
        subprocess.run(
            base_args + ["-C", "no-vectorize-loops", "-C", "no-vectorize-slp", "-D", "warnings", str(efi_src), "-o", str(clean_efi)],
            env=env,
            check=True,
            capture_output=True,
        )
        clean_hits = scan_efi_sse(lock_path, clean_efi)
        if clean_hits:
            print(f"FAIL [Gate 5: clean.efi]: unexpected SSE hits: {clean_hits[:5]}")
            return 1
        print(f"PASS [Gate 5: post-link .efi SSE scanner] Caught {len(sse_hits)} SSE ops in plant; 0 in clean.efi.")

        # (c) Gate 6: stack frame check — must pass at 4096B ceiling and FAIL when ceiling is 256B
        st_ok = inspect_efi_stack(clean_efi, max_single_frame_bytes=4096)
        st_fail = inspect_efi_stack(clean_efi, max_single_frame_bytes=256)
        if st_ok["violations"] or st_ok["entry_count"] == 0 or not st_fail["violations"]:
            print(f"FAIL [Gate 6: .pdata stack gate]: ok={st_ok} fail={st_fail}")
            return 1
        print(
            f"PASS [Gate 6: PE/COFF .pdata stack gate] Parsed {st_ok['entry_count']} entry "
            f"(max={st_ok['max_single_frame_bytes']}B); rejected 256B plant."
        )

    print("=== ALL 6 M0 GATES PASSED SELF-TEST ===")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="CreateOS v2 M0 Mechanical Guardrails")
    ap.add_argument("--lock", type=Path, default=DEFAULT_LOCK)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check-lock")
    sub.add_parser("self-test")

    p_trust = sub.add_parser("check-trust")
    p_trust.add_argument("files", nargs="+", type=Path)
    p_trust.add_argument("--allow", default="")
    p_trust.add_argument("--max-asm-lines", type=int, default=0)

    p_efi = sub.add_parser("check-efi")
    p_efi.add_argument("efi", type=Path)
    p_efi.add_argument("--max-frame-bytes", type=int, default=4096)
    p_efi.add_argument("--allow-max-ldmxcsr", type=int, default=0)

    args = ap.parse_args()
    if args.cmd == "self-test":
        return run_self_test(args.lock)
    if args.cmd == "check-lock":
        errs = check_lock(args.lock)
        if errs:
            for e in errs:
                print("FAIL:", e)
            return 1
        print("OK: all locked tool SHA-256 hashes verified.")
        return 0
    if args.cmd == "check-trust":
        allow = {x.strip() for x in args.allow.split(",") if x.strip()}
        all_v = []
        total_asm = 0
        for f in args.files:
            v, a = scan_trust_file(f, ban_floats=True, allow_rules=allow)
            all_v.extend(v)
            total_asm += a
        if total_asm > args.max_asm_lines:
            all_v.append(f"asm line ratchet exceeded: {total_asm} > {args.max_asm_lines}")
        if all_v:
            for e in all_v:
                print("FAIL:", e)
            return 1
        print(f"OK: {len(args.files)} file(s) clean (asm lines: {total_asm}/{args.max_asm_lines}).")
        return 0
    if args.cmd == "check-efi":
        hits = scan_efi_sse(args.lock, args.efi, allow_max_ldmxcsr=args.allow_max_ldmxcsr)
        st = inspect_efi_stack(args.efi, max_single_frame_bytes=args.max_frame_bytes)
        bad = False
        if hits:
            print(f"FAIL: {len(hits)} SSE/AVX/x87 instruction(s) found in {args.efi}:")
            for h in hits[:10]:
                print("  ", h)
            bad = True
        if st["violations"]:
            print(f"FAIL: stack gate violations in {args.efi}:")
            for v in st["violations"]:
                print("  ", v)
            bad = True
        if bad:
            return 1
        print(
            f"OK: {args.efi.name} has 0 SSE/AVX/x87 ops; "
            f"{st['entry_count']} .pdata fn(s), max frame {st['max_single_frame_bytes']}B <= {args.max_frame_bytes}B."
        )
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
