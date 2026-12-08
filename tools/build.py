#!/usr/bin/env python3
"""
CreateOS v2 — Single-Command Reproducible Prove, Build, M0-Gate & QEMU Test Runner.
"""

import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLS = ROOT / "tools"
LOCK = TOOLS / "tools.lock.json"
OUT = ROOT / "out"

sys.path.insert(0, str(TOOLS))
import m0_gate  # noqa: E402


def prove_all() -> Path:
    print("=== [1/5] M0 Tool Lock & Trust Scanner ===")
    errs = m0_gate.check_lock(LOCK)
    if errs:
        for e in errs:
            print("FAIL:", e)
        sys.exit(1)
    print("OK: all locked tool SHA-256 hashes verified.")

    verified_file = ROOT / "verified" / "boot_guards.rs"
    v, asm_lines = m0_gate.scan_trust_file(verified_file, ban_floats=True)
    if v or asm_lines > 0:
        print(f"FAIL trust scan on {verified_file}: {v} (asm={asm_lines})")
        sys.exit(1)
    print(f"OK: {verified_file.name} clean (0 escapes, 0 floats, 0 asm lines).")

    print("=== [2/5] Verus-Core Proof + SHA-256 .vir Cache + Compile .rlib ===")
    ver_out = OUT / "verified"
    cache_dir = OUT / "proof-cache"
    ver_out.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)

    ok, log_txt, hit = m0_gate.prove_with_cache(
        LOCK,
        verified_file,
        "boot_guards",
        ver_out,
        cache_dir,
        mode="core",
        export_vir=True,
        compile_rlib=True,
    )
    print(f"[{'CACHE HIT' if hit else 'VERIFIED'}] {log_txt.strip()}")
    if not ok:
        sys.exit(1)
    return ver_out / "libboot_guards.rlib"


def build_kernel(rlib_boot_guards: Path) -> Path:
    print("=== [3/5] Compile M2a Kernel Linking Verus-Proved libboot_guards.rlib ===")
    lock = m0_gate.load_lock(LOCK)
    verus_core_dir = lock["verus_core"]["dir"]
    kernel_src = ROOT / "kernel" / "src" / "main.rs"

    v, asm_lines = m0_gate.scan_trust_file(
        kernel_src,
        ban_floats=True,
        allow_rules={"unsafe", "asm"},
    )
    MAX_M2A_ASM_LINES = 160
    if v:
        print(f"FAIL trust scan on {kernel_src}: {v}")
        sys.exit(1)
    if asm_lines > MAX_M2A_ASM_LINES:
        print(f"FAIL kernel asm-line ratchet: {asm_lines} > {MAX_M2A_ASM_LINES}")
        sys.exit(1)
    print(f"OK: kernel/src/main.rs clean (asm lines: {asm_lines}/{MAX_M2A_ASM_LINES}, 0 floats, 0 proof escapes).")

    esp_boot = OUT / "esp" / "EFI" / "BOOT"
    esp_boot.mkdir(parents=True, exist_ok=True)
    efi_out = esp_boot / "BOOTX64.EFI"
    map_out = OUT / "kernel.map"

    env = os.environ.copy()
    env["RUSTUP_TOOLCHAIN"] = lock["toolchain"]["name"]
    cmd = [
        lock["toolchain"]["binaries"]["rustc.exe"]["path"],
        "--edition", "2021",
        "--target", "x86_64-pc-windows-msvc",
        "-C", "panic=abort",
        "-C", "overflow-checks=on",
        "-C", "opt-level=2",
        "-C", "target-feature=-sse,-sse2",
        "-C", "no-vectorize-loops",
        "-C", "no-vectorize-slp",
        "-C", "linker=rust-lld",
        "-C", "linker-flavor=lld-link",
        "-C", "link-arg=/subsystem:efi_application",
        "-C", "link-arg=/entry:efi_main",
        "-C", "link-arg=/nodefaultlib",
        "-C", "link-arg=/Brepro",
        "-C", "link-arg=/DEBUG:NONE",
        "-C", f"link-arg=/map:{map_out}",
        "--extern", f"boot_guards={rlib_boot_guards}",
        "-L", f"dependency={verus_core_dir}",
        str(kernel_src),
        "-o", str(efi_out),
    ]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if proc.stdout:
        print(proc.stdout.strip())
    if proc.stderr:
        print(proc.stderr.strip())
    if proc.returncode != 0:
        sys.exit(proc.returncode)
    print(f"Built: {efi_out} ({efi_out.stat().st_size} bytes)")

    print("=== [4/5] M0 Post-Link .efi Binary Gates (SSE/AVX + .pdata Stack Depth) ===")
    hits = m0_gate.scan_efi_sse(LOCK, efi_out, allow_max_ldmxcsr=1)
    st = m0_gate.inspect_efi_stack(efi_out, max_single_frame_bytes=4096)
    if hits:
        print(f"FAIL: {len(hits)} disallowed SSE/AVX/x87 ops in {efi_out}:")
        for h in hits[:15]:
            print("  ", h)
        sys.exit(1)
    if st["violations"]:
        print(f"FAIL: stack gate violations: {st['violations']}")
        sys.exit(1)
    print(
        f"OK: {efi_out.name} has 0 disallowed SSE/AVX/x87 ops (1 audited ldmxcsr); "
        f"{st['entry_count']} .pdata fn(s), max frame {st['max_single_frame_bytes']}B <= 4096B."
    )
    return efi_out


def run_qemu() -> None:
    print("=== [5/5] Booting M2a Kernel in QEMU (Q35 + OVMF + Intel VT-d) ===")
    lock = m0_gate.load_lock(LOCK)
    qemu_exe = lock["qemu"]["files"]["qemu-system-x86_64.exe"]["path"]
    ovmf_fd = lock["qemu"]["files"]["edk2-x86_64-code.fd"]["path"]
    esp_dir = OUT / "esp"
    serial_log = OUT / "qemu-m2a-serial.log"
    if serial_log.exists():
        serial_log.unlink()

    cmd = [
        qemu_exe,
        "-machine", "q35,kernel-irqchip=split",
        "-device", "intel-iommu",
        "-cpu", "Skylake-Client",
        "-m", "256M",
        "-drive", f"if=pflash,format=raw,readonly=on,file={ovmf_fd}",
        "-drive", f"format=raw,file=fat:rw:{esp_dir}",
        "-serial", f"file:{serial_log}",
        "-display", "none",
        "-no-reboot",
    ]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    deadline = time.time() + 30.0
    while proc.poll() is None and time.time() < deadline:
        time.sleep(0.25)
    exited_clean = proc.poll() is not None
    if not exited_clean:
        proc.kill()
        proc.wait()

    txt = serial_log.read_text(encoding="utf-8", errors="replace") if serial_log.exists() else ""
    print(txt)
    required = [
        "EXIT_BOOT_SERVICES: OK",
        "CPU_GUARDS: OK",
        "GDT_TSS_IDT: OK",
        "APIC_INIT: OK",
        "BEAT 1:",
        "BEAT 15:",
        "OPTION_A_CHECK: PASS",
        "=== M2A HEARTBEAT COMPLETE ===",
    ]
    missing = [r for r in required if r not in txt]
    if missing:
        print(f"FAIL: missing required QEMU markers: {missing}")
        sys.exit(1)
    print(f"PASS: M2a QEMU verification succeeded (clean ACPI poweroff={exited_clean}).")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-qemu", action="store_true")
    args = ap.parse_args()
    rlib = prove_all()
    build_kernel(rlib)
    if not args.no_qemu:
        run_qemu()
    return 0


if __name__ == "__main__":
    sys.exit(main())
