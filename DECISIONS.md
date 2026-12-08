# CreateOS v2 — Locked Architectural Decisions

**Locked:** 2026-12-08 (Rex + Fable 5.2 + Neon xhigh joint review)

1. **Repository location:** `F:\creation-os-v2` (clean rewrite; `F:\creation-os` and `F:\creation-os-trials` remain untouched read-only references).
2. **Overrun policy (`Option A`):**
   - `IF = 0` inside block execution.
   - TSC compare is beat truth; LAPIC timer interrupt is a wake-up hint.
   - On overrun: Shed remaining callers for the current beat.
   - Blame filter via bare-metal `MSR_SMI_COUNT` (`0x34`) `[Measurement: confirmed readable, 0 SMIs/5s steady-state on MSI Stealth 16]`: overruns with `smi_delta > 0` are tagged `"machine"` and never penalize the block; **3 consecutive non-SMI overruns** permanently Quarantine the culprit block.
   - No 50 ms NMI watchdog in v1 (x86 cores have one LAPIC timer, already dedicated to the 60 Hz beat).
3. **Subnormal floating-point policy (`MXCSR`):**
   - **`FTZ = 1, DAZ = 1`** enabled from Day 1 (`MXCSR = 0x9FC0`: all 6 FP exceptions masked + flush-to-zero + denormals-are-zero) for deterministic worst-case timing.
4. **Block validator proof scope (`M4`, `validator.rs`):**
   - Formally prove **safety, memory bounds, work limits, and termination (`T1`–`T10`)** in Verus for arbitrary compiled blocks.
   - Validate source-to-machine numerical equivalence via differential decoder tests + Kennedy unit-scaling + bare-metal hardware-wall runs.
5. **Display timing contract (v1):**
   - Locked **60 Hz beat** (`48,640,000` TSC ticks/beat exact on MSI Stealth 16's `2,918,400,000 Hz` crystal TSC).
   - Stated honestly as **"pixels written to GOP framebuffer before deadline"** (not tear-free display until a dedicated vsync/display driver exists).
6. **Hardware truth (`M1` complete):**
   - Full bare-metal measurements recorded in `docs/LAPTOP-HARDWARE-REPORT.md` and `docs/raw/m1-probe-out-laptop.txt`.
