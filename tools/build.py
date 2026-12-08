#!/usr/bin/env python3
"""
CreateOS v2 — Single-Command Reproducible Prove, Build, M0-Gate & QEMU Hardware-Wall Runner.
"""

import argparse
import os
import re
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


VERIFIED_CRATES = [
    ("boot_guards", ROOT / "verified" / "boot_guards.rs"),
    ("ptable", ROOT / "verified" / "ptable.rs"),
    ("slots", ROOT / "verified" / "slots.rs"),
]


def prove_all() -> dict[str, Path]:
    print("=== [1/6] M0 Tool Lock & Trust Scanner ===")
    errs = m0_gate.check_lock(LOCK)
    if errs:
        for e in errs:
            print("FAIL:", e)
        sys.exit(1)
    print("OK: all locked tool SHA-256 hashes verified.")

    all_verified_rs = sorted((ROOT / "verified").rglob("*.rs"))
    if not all_verified_rs:
        print("FAIL: no .rs files found under verified/")
        sys.exit(1)
    for src in all_verified_rs:
        v, asm_lines = m0_gate.scan_trust_file(src, ban_floats=True)
        if v or asm_lines > 0:
            print(f"FAIL trust scan on {src}: {v} (asm={asm_lines})")
            sys.exit(1)
        print(f"OK: {src.relative_to(ROOT)} clean (0 escapes, 0 floats, 0 asm lines).")

    print("=== [2/6] Verus-Core Proofs + SHA-256 .vir Cache + Compile .rlib ===")
    ver_out = OUT / "verified"
    cache_dir = OUT / "proof-cache"
    ver_out.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)

    rlibs: dict[str, Path] = {}
    for crate_name, src in VERIFIED_CRATES:
        ok, log_txt, hit = m0_gate.prove_with_cache(
            LOCK,
            src,
            crate_name,
            ver_out,
            cache_dir,
            mode="core",
            export_vir=True,
            compile_rlib=True,
        )
        summary = [ln for ln in log_txt.splitlines() if "verification results::" in ln]
        msg = summary[-1].strip() if summary else log_txt.strip().splitlines()[-1]
        print(f"  [{crate_name}] [{'CACHE HIT' if hit else 'VERIFIED'}] {msg}")
        if not ok:
            print(log_txt)
            sys.exit(1)
        m = re.search(r"verification results::\s*(\d+)\s+verified,\s*(\d+)\s+errors", msg)
        if not m or int(m.group(2)) != 0 or int(m.group(1)) < 5:
            print(f"FAIL: unexpected verification count in [{crate_name}]: {msg}")
            sys.exit(1)
        rlibs[crate_name] = ver_out / f"lib{crate_name}.rlib"
    return rlibs


def build_kernel(rlibs: dict[str, Path], esp_subdir: str = "esp", extra_cfgs: list[str] | None = None, check_gates: bool = True) -> Path:
    lock = m0_gate.load_lock(LOCK)
    verus_core_dir = lock["verus_core"]["dir"]
    kernel_src = ROOT / "kernel" / "src" / "main.rs"

    if check_gates:
        print("=== [3/6] Compile M2b Kernel Linking Verus-Proved Crates ===")
        v, asm_lines = m0_gate.scan_trust_file(
            kernel_src,
            ban_floats=True,
            allow_rules={"unsafe", "asm"},
        )
        MAX_M2B_ASM_LINES = 160
        if v:
            print(f"FAIL trust scan on {kernel_src}: {v}")
            sys.exit(1)
        if asm_lines > MAX_M2B_ASM_LINES:
            print(f"FAIL kernel asm-line ratchet: {asm_lines} > {MAX_M2B_ASM_LINES}")
            sys.exit(1)
        print(f"OK: kernel/src/main.rs clean (asm lines: {asm_lines}/{MAX_M2B_ASM_LINES}, 0 floats, 0 proof escapes).")

    esp_boot = OUT / esp_subdir / "EFI" / "BOOT"
    esp_boot.mkdir(parents=True, exist_ok=True)
    efi_out = esp_boot / "BOOTX64.EFI"
    map_out = OUT / f"kernel-{esp_subdir}.map"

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
    ]
    for cname, rpath in rlibs.items():
        cmd += ["--extern", f"{cname}={rpath}"]
    for cfg in (extra_cfgs or []):
        cmd += ["--cfg", cfg]
    cmd += [
        "-L", f"dependency={verus_core_dir}",
        str(kernel_src),
        "-o", str(efi_out),
    ]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        if proc.stdout:
            print(proc.stdout.strip())
        if proc.stderr:
            print(proc.stderr.strip())
        sys.exit(proc.returncode)

    if check_gates:
        print(f"Built: {efi_out} ({efi_out.stat().st_size} bytes)")
        print("=== [4/6] M0 Post-Link .efi Binary Gates (SSE/AVX + .pdata Stack Depth) ===")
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
        if map_out.exists() and "__CxxFrameHandler3" in map_out.read_text(encoding="utf-8", errors="replace"):
            print(f"FAIL: __CxxFrameHandler3 survived in {map_out} (dead panic stub was NOT stripped!)")
            sys.exit(1)
        print(
            f"OK: {efi_out.name} has 0 disallowed SSE/AVX/x87 ops (1 audited ldmxcsr); "
            f"{st['entry_count']} .pdata fn(s), max frame {st['max_single_frame_bytes']}B <= 4096B; "
            f"__CxxFrameHandler3 stripped."
        )
    return efi_out


def run_qemu_once(esp_subdir: str, log_name: str, timeout_s: float = 30.0) -> tuple[str, bool]:
    lock = m0_gate.load_lock(LOCK)
    qemu_exe = lock["qemu"]["files"]["qemu-system-x86_64.exe"]["path"]
    ovmf_fd = lock["qemu"]["files"]["edk2-x86_64-code.fd"]["path"]
    esp_dir = OUT / esp_subdir
    serial_log = OUT / log_name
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
    deadline = time.time() + timeout_s
    while proc.poll() is None and time.time() < deadline:
        time.sleep(0.2)
    exited_clean = proc.poll() is not None
    if not exited_clean:
        proc.kill()
        proc.wait()
    txt = serial_log.read_text(encoding="utf-8", errors="replace") if serial_log.exists() else ""
    return txt, exited_clean


def run_qemu_suite(rlibs: dict[str, Path]) -> None:
    print("=== [5/6] Booting M2b Kernel in QEMU (Q35 + OVMF + Intel VT-d) ===")
    txt, exited_clean = run_qemu_once("esp", "qemu-m2b-serial.log", timeout_s=30.0)
    print(txt)
    required = [
        "EXIT_BOOT_SERVICES: OK",
        "CPU_GUARDS: OK",
        "GDT_TSS_IDT: OK",
        "M2B_PAGING_PAT: OK pat=0x7040600070106 cr0_wp=1",
        "APIC_INIT: OK",
        "BLOCK_ADMIT: OK len=34 phase=RX expected_sum=16800",
        "BEAT 1: sum=16800 colB_ok=1",
        "BEAT 15: sum=16800 colB_ok=1",
        "OPTION_A_CHECK: PASS",
        "SPURIOUS_IRQS: 0",
        "=== M2B HARDWARE-WALL COMPLETE ===",
    ]
    missing = [r for r in required if r not in txt]
    if missing:
        print(f"FAIL: missing required M2b QEMU markers: {missing}")
        sys.exit(1)
    print(f"PASS: M2b normal boot succeeded (clean ACPI poweroff={exited_clean}).")

    print("=== [6/6] Negative Planted-Fault Hardware-Wall QEMU Proofs ===")
    # Test 1: Ring-0 write to RX BLOCK_CODE_PAGE must trap #PF err=0x3 (P=1, W=1)
    build_kernel(rlibs, esp_subdir="esp-wp-fault", extra_cfgs=["plant_wp_fault"], check_gates=False)
    t1, ex1 = run_qemu_once("esp-wp-fault", "qemu-m2b-wp-fault.log", timeout_s=20.0)
    if (
        "PLANT_WP_FAULT: attempting illegal ring-0 write" not in t1
        or "FATAL EXCEPTION vec=14 err=0x3" not in t1
        or "UNEXPECTED_SURVIVAL" in t1
    ):
        print("FAIL planted WP fault test! Output:\n", t1)
        sys.exit(1)
    print(f"PASS [Planted Fault #1 — CR0.WP + W^X]: trapped #PF vec=14 err=0x3 (clean shutdown={ex1}).")

    # Test 2: Cross-caller read of unmapped COL_B must trap #PF err=0x0 (P=0, R=0)
    build_kernel(
        rlibs,
        esp_subdir="esp-col-fault",
        extra_cfgs=["plant_col_isolation_fault"],
        check_gates=False,
    )
    t2, ex2 = run_qemu_once("esp-col-fault", "qemu-m2b-col-fault.log", timeout_s=20.0)
    if (
        "PLANT_COL_ISOLATION_FAULT: attempting cross-caller read" not in t2
        or "FATAL EXCEPTION vec=14 err=0x0" not in t2
        or "UNEXPECTED_SURVIVAL" in t2
    ):
        print("FAIL planted column-isolation fault test! Output:\n", t2)
        sys.exit(1)
    print(f"PASS [Planted Fault #2 — Per-Owner Column Isolation]: trapped #PF vec=14 err=0x0 (clean shutdown={ex2}).")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-qemu", action="store_true")
    args = ap.parse_args()
    rlibs = prove_all()
    build_kernel(rlibs)
    if not args.no_qemu:
        run_qemu_suite(rlibs)
    return 0


if __name__ == "__main__":
    sys.exit(main())
