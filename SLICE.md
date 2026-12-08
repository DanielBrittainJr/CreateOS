# Active Slice — Slice 2: M1b Security Hardware Probe & Unproved Uniform Ring-3 KPTI Silicon Spike

**Target:** Lock real silicon facts on QEMU and MSI Stealth 16 Studio A13VG (Intel i7-13620H) before writing the Verus-proved sealed kernel (`Slice 3+`). Zero guesses on hardware, GDT/TSS, KPTI, `VERW`, SMEP/SMAP/UMIP, CR0/CR4, DMAR, or PCIe BME.

## Pass / Fail Checks (5)

1. **M1b Read-Only Security Hardware Probe (`probes/m1b_probe.rs`):** Builds via `cargo xtask probe-m1b` with 0 SIMD/x87, valid `.pdata`, runs cleanly in QEMU and on bare-metal MSI Stealth 16 (strictly read-only, writes `\m1b-probe-out.txt` on USB boot volume, cold-reboots back to Windows), and records exact silicon findings in `docs/M1B-SECURITY-HARDWARE-REPORT.md` + raw capture in `docs/raw/m1b-probe-out-laptop.txt`.
2. **Unproved Uniform Ring-3 KPTI & Exit-by-Fault Spike (`probes/ring3_spike.rs`):** Builds via `cargo xtask spike-ring3` passing Gate 5 (0 SIMD/x87), Gate 5b (`.kpti <= 4,096 B`, privileged opcode census), and Gate 6 (`.pdata` stack frame check).
3. **8-in-1 Silicon Verification (QEMU + MSI Stealth 16):** Single boot verifies all 8 security facts end-to-end:
   - (1) Two-step GDT seal (`0x2B` `USER_DS`, `0x33` `USER_CS`, `0x18` `TSS64`, alias zeroed, limit `55`, `ltr`, `.kgdt` `S_RO`) + 7-page KPTI `PML4_DOM[0]` + `.kpti <= 4,096 B`.
   - (2) Normal Ring-3 block (`add rax, 42; ret` -> `EXIT_VA = 0x80_0000_0000`) traps `#PF` (`vec=14, err=0x14, rip==cr2==EXIT_VA, cs==0x33, rax==42`) + measures TSC cycle cost with/without `verw word ptr [rip + KPTI_VERW_SEL]` (`0x10` on `S_RO` `.kgdt`).
   - (3) `std; ret` (`P0-1`) cleared by mandatory `cld; clac` on Ring-0 entry (`DF=0, AC=0`).
   - (4) Hostile kernel read -> `#PF err=0x4` contained.
   - (5) Hostile `cli` & `rdtsc` (`CR4.TSD=1`) -> `#GP` contained.
   - (6) Hostile `movaps xmm0, xmm0` (`CR0.EM=1, TS=1, CR4.OSFXSR=0`, `P0-3`) -> `#UD`/`#NM` contained.
   - (7) Hostile `syscall` (`EFER.SCE=0`) -> `#UD` contained.
   - (8) Hostile `jmp $` preempted by LAPIC TSC-Deadline (`vec=0x20, cs==0x33`), Rust sends xAPIC EOI while `IF=0` (`P0-4`), plus Ring-0 `SS=0` idle `sti; hlt; cli` timer wake.
4. **Bare-Metal Visual & Telemetry Proof:** MSI Stealth 16 boots `probes/ring3_spike.rs`, displays 8/8 PASS blocks + TSC/VERW telemetry on GOP HUD, and cleanly reboots back to Windows.
5. **Zero Regression on Slice 1:** `cargo xtask self-test` (7/7 suites) and `cargo xtask build` (`201 verified`, `PUBLISH=PERMITTED`) remain green before committing Slice 2.
