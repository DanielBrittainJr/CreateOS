# CreateOS v2

**CreateOS v2** is a bare-metal x86-64 UEFI isolation kernel prototype and pure-Rust build/release engine whose core policy, paging, capability, Intel VT-d encoding, deterministic multi-domain scheduling, and x86-64/AVX2 machine-code validation crates are formally verified in [Verus](https://github.com/verus-lang/verus).

> **Scope (Milestone 1):** CreateOS v2 is **not** a complete general-purpose operating system yet. It is a boot-time isolation microkernel foundation with verified decision logic called from a 3-layer `#![no_std]` UEFI kernel: Layer 1 `kernel/hal/src/` (11 files, sole crate permitted `unsafe`/`asm!`, `275/275` inline/global asm lines), Layer 2 `kernel/core/src/` (4 files, `#![forbid(unsafe_code)]` + `rustc -F unsafe-code`, `0` `unsafe`/`asm!`), and Layer 3 `kernel/src/main.rs` (32-line UEFI entry). It now executes a live 2-domain KPTI Producer->Consumer pipeline on a guarded Ring-0 stack (`KSTACK_GUARDED`) under a Verus-proved fixed-cap DAG beat scheduler (`verified/sched.rs`), but there is still no dynamic memory allocator, filesystem, SMP bring-up, audio driver, or general userland yet. See [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the exact proved-vs-trusted boundary.

## Key Architectural Properties

1. **Gate 8 — Total Public Boundary (`no requires` on `pub` exec functions):** Unverified kernel callers cannot be trusted to satisfy verification preconditions. Gate 8 mechanically enforces zero `requires` clauses on every `pub` exec function across all 10 verified crates, with private struct fields guarded by `#[verifier::type_invariant]`.
2. **Defense-in-Depth Dual Isolation (Ring-3 KPTI + Machine-Code Validator):** Admitted user blocks run both inside hardware Ring-3 KPTI (`SMEP`/`SMAP`/`UMIP`, W^X, zero syscalls, `VERW`) *and* behind a Verus-proved deterministic x86-64 + 2-byte VEX (`0xC5`) AVX2 decoder (`verified/validator.rs`) with a `ud2`-only closed-CFG exit and a proved *"refusal changes nothing else"* `LiveSwapSlot` state machine. The repo preserves the real adversarial review catch (`C1`, writable-stack `ret` gadget smuggling) that killed the earlier `#PF` Exit-by-Fault design and drove the switch to `ud2`-only exit.
3. **Deterministic Multi-Domain Beat Scheduler (`verified/sched.rs`):** A Verus-proved fixed-cap (`MAX_SCHED_DOMAINS = 16`) DAG beat scheduler enforces strict acyclicity, global beat budget soundness, single-dispatch-per-beat, Option-A SMI immunity (never blaming a domain for SMI interruptions), `n = 3` non-SMI quarantine with monotonic `LiveSwapSlot` re-admission, and zero torn-column cross-domain reads — backed in hardware by `cap_pt`-audited `U_RO` shared-column mappings and `#PF` unmapping on torn producers.
4. **Negative Controls:** An `assert(false)` anti-vacuity check in every self-test, 6 planted Ring-0 fault boots (`WP`, column isolation, unmapped kernel secret, `U_RX` write, post-seal DMAR read, read-only XSAVE scrub-latch write), 25 hostile Ring-3 blocks + live torn-producer `DOM2` hardware `#PF` probe executed inside a single unmodified `BOOTX64.EFI`, and tampered-cache / undeclared-read runner tests.
5. **Artifact-Level Binary Gates (`build/src/gates.rs`):** Disassembly inspection of the linked `BOOTX64.EFI` via `llvm-objdump` (0 disallowed SIMD/FP/x87 ops — allowlisting exactly 1 `xrstor64` in `.kpti` and 1 `xsetbv` in `.text`; 0 banned privileged/VMX ops; `.kpti <= 4,096 B`; `<unknown>`/`(bad)` rejected in `.kpti`), PE32+ `.pdata`/`.xdata` single-frame stack bounds (`max 2,392 B <= 4,096 B`), and `__CxxFrameHandler3` link-map strip check.
6. **Probe-First Bare-Metal Bring-Up:** Read-only UEFI probes on real Intel Raptor Lake silicon (MSI Stealth 16 Studio A13VG, i7-13620H) surfaced real firmware quirks before writing kernel code: a 256 GiB (`PDPT[256]`) GOP framebuffer, BIOS-enabled non-coherent VT-d (`GSTS.TES=1`, `ECAP.C=0`, `SAGAW=0x4`), and active Intel Wi-Fi MSI-X at UEFI handoff, verified via checksummed optical framebuffer telemetry when no serial port exists.

## Current Status: Works Today vs. Not Built Yet

| Area | Works Today (Milestone 1) | Not Built / Caveats |
|---|---|---|
| **Verus Policy, Scheduler & Validator Crates** | 10 crates (`7` `#![no_std]` OS crates + `3` build-engine crates), **561 verified, 0 errors**, 0 proof escapes, 0 floats, 100% Gate 8 total, including bit-vector KPTI non-interference (`cap_pt.rs`), iGPU DMA confinement (`vtd.rs`), and deterministic DAG beat scheduling (`sched.rs`). | Decision logic, encoders, scheduler state machine, and PTE/VT-d auditors are proved; Layer 1 `kernel/hal/src/` hardware glue is **not** refinement-proved. |
| **3-Layer AI-Proof Kernel, Guarded Stack & KPTI** | Rule E8 splits `kernel/hal` (sole `unsafe`/`asm!` crate, `275/275` asm) from `#![forbid(unsafe_code)]` `kernel/core` over linear boot typestates (`PagingSealed -> KStackSealed -> PciSealed -> ... -> KernelRuntime`) + revocable `Dom2SelfTestCap`. Live Ring-0 execution switches permanently off the UEFI firmware stack onto 16 KiB `KSTACK_GUARDED` directly above unmapped `P=0` `KSTACK_GUARDED.guard`. All **39** upper Kernel CR3 PT pages (`PML4`, `PDPT`, `PD_LOW[0..36]`, `PD_FB`) are sealed `S_RO` under `CR0.WP=1`, verified alongside NULL page 0, all 4 stack guard pages (`P=0`), all 128 × 2 MiB ECAM slots (`P=0`), `vtd_ro=13`, and `xsave_ro=1` in the post-Step-12 exhaustive 4-level Kernel CR3 sweep (`VA==PA`, `user=0`, `wx_violations=0`). Includes `SMEP`/`SMAP`/`UMIP`, `VERW`, `IA32_SPEC_CTRL` (`IBRS`+`RRSBA_DIS_S`+`BHI_DIS_S`) + `IBPB`, hybrid BSP P-core assertion (`CPUID.0x1A == 0x40`), 25 hostile Ring-3 blocks, and 7/7 QEMU TCG boots (`42` normal-boot markers + 6 planted Ring-0 faults). | QEMU TCG has `MD_CLEAR=0`, `IBRS_IBPB=0`, non-hybrid CPU, no TSC-deadline, and 1 DRHD. Lower dynamic leaf page-table pools (`PT_POOL`, `DOM1_PT`, `DOM2_PT`) remain `S_RW` in Kernel CR3 to support live `DOM1`/`DOM2` column & code swaps. |
| **Multi-Domain DAG Pipeline (`DOM1 -> DOM2`)** | `verified/sched.rs` (`30 verified, 0 errors`) drives a live 2-domain KPTI pipeline: one-shot `transition_dom2_to_verified_consumer` consumes `Dom2SelfTestCap` permanently, stages a verified `ud2`-only Consumer block (`S_RO` + post-seal `validate_block`), maps `DOM1`'s `COL_A_PAGE` strictly `U_RO` into `DOM2_PT` with exhaustive 4-level `audit_domain_pml4_exhaustive`, runs clean `DOM1 -> DOM2` beats (`prod_sum=16800`, `cons_sum=33600`, `cpl=3`), and proves hardware torn-producer isolation (`hw_torn_ro_pf=1`, `#PF err=0x4` at `USER_RO_COL_VA`, `torn_blocked_consumer=1`). | Fixed static 2-domain wiring (`DOM1`, `DOM2`) on single BSP core; dynamic domain spawning, IPC mailboxes beyond shared `U_RO` columns, and multi-core scheduling remain post-M1. |
| **x86-64/AVX2 Validator (`ud2`-Only)** | Legacy `ret/#PF` path **deleted**: 100% of 60 Hz (15 beats), 144 Hz (5 beats), Slice 6 live-swap, and 2-domain Producer->Consumer execution runs `ud2`-only validated blocks through `LiveSwapSlot` + post-seal `U_RX` re-validation, hardware torn-column PTE unmap/zero/remap on DOM1 & DOM2, `XCR0=0x7`, 832-byte clean XSAVE audit (`MXCSR=0x9FC0` FTZ+DAZ), and single-`xrstor64` `S_RO` scrub latch. | Decoder faithfulness to Intel SDM rests on manual review, not a formal x86 ISA model; dynamic termination relies on LAPIC timer preemption. |
| **Intel VT-d & DMA Isolation** | Proved deny-all root/IRTE/QI/GCMD/GSTS encoders AND **kernel-owned iGPU `{00:02.0}` VT-d SLPT** (`SAGAW=0x4` 4-level 48-bit, `SLLPS[0]` & `TTM` guarded): GOP framebuffer strictly Read-Only (`R=1, W=0`), ACPI DMAR RMRR stolen memory Read-Write (`R=1, W=1`) disjoint from kernel PE & live stack, post-install `DRHD#0 FSTS` verification before `DMAR0` unmap, all 13 VT-d pages sealed `S_RO`, empty IR (`IRE=1, CFI=0`), 256-bus PCIe BME/MSI/MSI-X sweep, NVMe `CC.EN=0`, and post-seal ECAM/DMAR/IOAPIC unmap. **Confirmed live on Raptor Lake silicon** (`b4=0x2B`, `b5=0xFF` bit 6 = `1`: live `DRHD#0` SLPT installed + `FSTS == 0` with live 144 Hz eDP scanout). | MMIO sequencing in `kernel/hal/src/iommu.rs` and ACPI DMAR parsing remain unverified HAL TCB. |
| **Bare-Metal Evidence** | Archived raw dumps & checksummed optical telemetry for M1/M1b probes, Slice 2 Ring-3 KPTI spike (`VERW` `+53` cycles), Slice 3 sealed kernel (`XOR=0x87`), and **Cuts 1–8 full kernel** (`docs/raw/cut8-laptop-optical-s175.jpg`, `cut8-laptop-optical-s191.jpg`, `cut8-laptop-telemetry-decode.txt`: 12/12 frames identical `[0xFF, 0x19, 0x0F, 0x05, 0x2B, 0xFF, 0x38]`, exact `XOR=0x38`, clean `0xCF9` return to Windows). | Bare-metal hardware verification covers single-core BSP on MSI Stealth 16 Studio A13VG (i7-13620H); multi-core SMP and non-Intel platforms are post-M1. |
| **OS Services** | Deterministic fixed-cap DAG beat scheduler (`verified/sched.rs`) over 2 live KPTI domains. | No dynamic allocator, filesystem, SMP, network/audio drivers, or general userland. |

## TCB & Architecture Summary

- **Proved (Verus):** Pure decision, encoding, scheduling, and state-machine invariants in [`verified/`](verified/) (`boot_guards.rs`, `ptable.rs`, `slots.rs`, `cap_pt.rs`, `vtd.rs`, `validator.rs`, `sched.rs`) and [`build/verified/`](build/verified/) (`ecs_graph.rs`, `release_gate.rs`, `cost_gate.rs`).
- **Trusted / Unverified TCB:** Layer 1 [`kernel/hal/src/`](kernel/hal/src/lib.rs) (`275` asm lines: page-table writes, guarded-stack switch, CR3 switches, `.kpti` assembly, VT-d MMIO sequencing, ACPI/DMAR/PCIe parsing, reboot), Layer 3 [`kernel/src/main.rs`](kernel/src/main.rs) (32-line UEFI entry), the `build/src/gates.rs` lexical/token/`llvm-objdump` gates, `rustc`/LLVM, Verus/Z3, `vstd`, UEFI/OVMF, SMM, and CPU microcode.
- See [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the complete TCB breakdown, threat model, and positioning vs. seL4, Atmosphere, Singularity, RockSalt, and Linux.

## Repository Layout

- [`verified/`](verified/) — 7 `#![no_std]` Verus crates (`boot_guards.rs`, `ptable.rs`, `slots.rs`, `cap_pt.rs`, `vtd.rs`, `validator.rs`, `sched.rs`).
- [`kernel/hal/src/`](kernel/hal/src/lib.rs) — Layer 1 Hardware Abstraction Layer (11 files, sole crate allowed `unsafe`/`asm!`, linear boot typestates, guarded `KSTACK_GUARDED` switch, & revocable `Dom2SelfTestCap`).
- [`kernel/core/src/`](kernel/core/src/lib.rs) — Layer 2 Safe Kernel Core (4 files, `#![forbid(unsafe_code)]`, boot orchestration, `ud2`-only 60/144 Hz + 2-domain `BeatScheduler` pipeline & self-tests).
- [`kernel/src/main.rs`](kernel/src/main.rs) — Layer 3 thin UEFI entry stub (32 LOC, `0` asm).
- [`build/`](build/) — Pure-Rust build & release engine (`no` crates.io dependencies, `no` Python/shell scripts; links `vstd` for its 3 Verus crates and invokes locked external tool binaries).
- [`probes/`](probes/) — Read-only hardware probes (`m1_probe.rs`, `m1b_probe.rs`) and Ring-3 KPTI silicon spike (`ring3_spike.rs`).
- [`docs/`](docs/) — Hardware reports (`LAPTOP-HARDWARE-REPORT.md`, `M1B-SECURITY-HARDWARE-REPORT.md`) and raw captures + LLM-assisted adversarial review archives (`docs/raw/`).
- [`SECURITY-MODEL.md`](SECURITY-MODEL.md), [`RELEASE-BAR.md`](RELEASE-BAR.md), [`SLICE.md`](SLICE.md), [`DECISIONS.md`](DECISIONS.md) — Threat model, release checklist with met/not-met status, milestone log, and architectural decision record.

## Reproducing Proofs & Builds

### Option A: Verify All 10 Proof Crates Directly with Stock Verus

You do not need QEMU or the locked Windows build engine just to run the Verus proofs. All 10 verified crates are standalone and verify directly with stock [Verus](https://github.com/verus-lang/verus) (tested against release `0.2026.11.02.8bf68ee`, Rust `1.99.1`):

```bash
# Build-engine proofs:
verus --crate-type=lib build/verified/release_gate.rs
verus --crate-type=lib build/verified/cost_gate.rs
verus --crate-type=lib build/verified/ecs_graph.rs

# Kernel #![no_std] proofs:
verus --crate-type=lib verified/boot_guards.rs
verus --crate-type=lib verified/ptable.rs
verus --crate-type=lib verified/slots.rs
verus --crate-type=lib verified/cap_pt.rs
verus --crate-type=lib verified/vtd.rs
verus --crate-type=lib verified/validator.rs
verus --crate-type=lib verified/sched.rs
```

*(Note on `verus-core`: standalone proof checking works with stock Verus above. Linking the 7 OS crates as `#![no_std]` `.rlib`s into `BOOTX64.EFI` uses a `no_std` `vstd` build (`vargo build --vstd-no-std`).)*

### Option B: Full Locked Build, Binary Gates & 7/7 QEMU Suite (Windows x86-64 Host)

The full UEFI build + `llvm-objdump` binary gate + QEMU `q35` / OVMF / `intel-iommu` harness currently targets **Windows x86-64** hosts with locked tool binaries:

1. **Toolchain:** [`rust-toolchain.toml`](rust-toolchain.toml) pins Rust `1.99.1` to match the Verus release's `version.json` (`1.99.1-x86_64-pc-windows-msvc`). Required rustup components/targets: `llvm-tools` (for `llvm-objdump`) and `x86_64-unknown-uefi`.
2. **External tool binaries:** Provide a Windows Verus host build, a `no_std` Verus `vstd` build (`verus-core`), and QEMU (`qemu-system-x86_64.exe` + `edk2-x86_64-code.fd` OVMF firmware).
3. **Configure tool paths** (no paths are hardcoded in the repo):
   - Either set environment variables `RUST_SYSROOT`, `VERUS_CORE_DIR`, `VERUS_HOST_DIR`, and `QEMU_DIR` matching [`tools/tools.lock.json`](tools/tools.lock.json), **or**
   - Copy [`tools/tools.lock.json`](tools/tools.lock.json) to gitignored `tools/tools.lock.local.json` with your local paths and binary SHA-256s (or set `CREATEOS_TOOLS_LOCK`).
4. **Run:**
   ```bash
   cargo xtask self-test   # 8/8 build-engine, Rule E8 & M0 gate self-tests (19 Gate 2 plants + assert(false) anti-vacuity)
   cargo xtask map         # Live architecture & layer-boundary index
   cargo xtask build       # Full Verus proof cache, Gates 1-8, BOOTX64.EFI build & 7/7 QEMU suite
   cargo xtask check-efi out/esp/EFI/BOOT/BOOTX64.EFI --allow-kpti-xrstor
   ```
   *(Standalone bootstrap without Cargo: create `out/` first, then `rustc build/bootstrap.rs -o out/xtask.exe` and run `out/xtask.exe build`.)*

## Glossary

- **Gate 1–8:** Build-time enforcement stages (`1` locked binary hashes, `2` proof-escape/float/`std` source scan, `3` cached Verus verification, `4` anti-vacuity `assert(false)` plant, `5`/`5b` `llvm-objdump` SIMD/x87 & privileged-op disassembly audit, `6` PE32+ `.pdata` stack-frame ceiling, `7` link-map `__CxxFrameHandler3` strip, `8` zero-`requires` total `pub` API).
- **KPTI:** Kernel Page-Table Isolation — Ring-3 domains execute on a minimal CR3 mapping only the 1-page `.kpti` trampoline, descriptors, stacks, and the domain's own pages.
- **`S_RO` / `U_RO` / `U_RX`:** Supervisor read-only PTE (`CR0.WP=1`, `NX=1`) / User read-only data PTE (`NX=1`) / User read+execute code PTE (W^X).
- **`KEdit` / `LiveSwapSlot`:** Atomic code-block admission and swap state machine (`verified/validator.rs`) whose refusal path leaves active state unchanged.
- **`BeatScheduler`:** Deterministic fixed-cap DAG beat scheduler (`verified/sched.rs`) proving acyclicity, budget soundness, Option-A SMI immunity, quarantine, and zero torn-column cross-domain reads.
- **`PUBLISH=PERMITTED`:** Final verdict from `build/verified/release_gate.rs` only after all required build/QEMU tickets match the source tree and re-hashed `BOOTX64.EFI`.

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in this work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
