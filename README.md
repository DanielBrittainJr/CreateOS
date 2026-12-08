# CreateOS v2

**CreateOS v2** is a bare-metal x86-64 UEFI isolation kernel prototype and pure-Rust build/release engine whose core policy, paging, capability, Intel VT-d encoding, and x86-64/AVX2 machine-code validation crates are formally verified in [Verus](https://github.com/verus-lang/verus).

> **Scope (Milestone 1):** CreateOS v2 is **not** a complete operating system yet. It is a boot-time isolation microkernel foundation with verified decision logic called from an unverified `unsafe` `#![no_std]` UEFI kernel (`kernel/src/main.rs`, ~4.6k LOC, 267 lines of inline/global assembly). There is no process scheduler, dynamic memory allocator, filesystem, SMP bring-up, audio driver, or general userland yet. See [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the exact proved-vs-trusted boundary.

## Key Architectural Properties

1. **Gate 8 — Total Public Boundary (`no requires` on `pub` exec functions):** Unverified kernel callers cannot be trusted to satisfy verification preconditions. Gate 8 mechanically enforces zero `requires` clauses on every `pub` exec function across all 9 verified crates, with private struct fields guarded by `#[verifier::type_invariant]`.
2. **Defense-in-Depth Dual Isolation (Ring-3 KPTI + Machine-Code Validator):** Admitted user blocks run both inside hardware Ring-3 KPTI (`SMEP`/`SMAP`/`UMIP`, W^X, zero syscalls, `VERW`) *and* behind a Verus-proved deterministic x86-64 + 2-byte VEX (`0xC5`) AVX2 decoder (`verified/validator.rs`) with a `ud2`-only closed-CFG exit and a proved *"refusal changes nothing else"* `LiveSwapSlot` state machine. The repo preserves the real adversarial review catch (`C1`, writable-stack `ret` gadget smuggling) that killed the earlier `#PF` Exit-by-Fault design and drove the switch to `ud2`-only exit.
3. **Negative Controls:** An `assert(false)` anti-vacuity check in every self-test, 6 planted Ring-0 fault boots (`WP`, column isolation, unmapped kernel secret, `U_RX` write, post-seal DMAR read, read-only XSAVE scrub-latch write), 25 hostile Ring-3 blocks executed inside a single unmodified `BOOTX64.EFI`, and tampered-cache / undeclared-read runner tests.
4. **Artifact-Level Binary Gates (`build/src/gates.rs`):** Disassembly inspection of the linked `BOOTX64.EFI` via `llvm-objdump` (0 disallowed SIMD/FP/x87 ops — allowlisting exactly 1 `xrstor64` in `.kpti` and 1 `xsetbv` in `.text`; 0 banned privileged/VMX ops; `.kpti <= 4,096 B`; `<unknown>`/`(bad)` rejected in `.kpti`), PE32+ `.pdata`/`.xdata` single-frame stack bounds (`<= 4,096 B`), and `__CxxFrameHandler3` link-map strip check.
5. **Probe-First Bare-Metal Bring-Up:** Read-only UEFI probes on real Intel Raptor Lake silicon (MSI Stealth 16 Studio A13VG, i7-13620H) surfaced real firmware quirks before writing kernel code: a 256 GiB (`PDPT[256]`) GOP framebuffer, BIOS-enabled non-coherent VT-d (`GSTS.TES=1`, `ECAP.C=0`, `SAGAW=0x4`), and active Intel Wi-Fi MSI-X at UEFI handoff, verified via checksummed optical framebuffer telemetry when no serial port exists.

## Current Status: Works Today vs. Not Built Yet

| Area | Works Today (Milestone 1) | Not Built / Caveats |
|---|---|---|
| **Verus Policy & Validator Crates** | 9 crates (`6` `#![no_std]` OS crates + `3` build-engine crates), 0 errors, 0 proof escapes, 0 floats, 100% Gate 8 total. | Decision logic & encoders are proved; `kernel/src/main.rs` hardware glue is **not** refinement-proved. |
| **Ring-3 KPTI & Hostile Suite** | Uniform Ring-3 KPTI, 2-step GDT seal, W^X, `SMEP`/`SMAP`/`UMIP`, `VERW`, 25 hostile Ring-3 blocks in 1 QEMU boot, 7/7 QEMU TCG boots (normal + 6 planted Ring-0 faults). | QEMU TCG has `MD_CLEAR=0`, no TSC-deadline, and 1 DRHD. No `IA32_SPEC_CTRL`/IBPB/RFDS E-core mitigation yet. |
| **x86-64/AVX2 Validator (`ud2`)** | Proved `validate_block`, `LiveSwapSlot` live swap, post-seal in-memory re-validation, `XCR0=0x7`, exhaustive 832-byte clean XSAVE audit (`MXCSR=0x9FC0` FTZ+DAZ), single-`xrstor64` scrub latch in read-only PTE (`CR0.WP`). | Currently gates the Slice 6 live-swap path; the earlier 60/144 Hz beat loop still runs a pinned 34-byte `ret` block. Decoder faithfulness to Intel SDM rests on manual review, not a formal x86 ISA model. |
| **Intel VT-d & DMA Isolation** | Proved legacy deny-all root/IRTE/GCMD/QI encoders; 256-bus PCIe BME/MSI/MSI-X sweep; NVMe `CC.EN=0`; empty Interrupt Remapping (`IRE=1, CFI=0`); post-seal DMAR & IOAPIC unmap. | **Important bare-metal caveat:** On the target Raptor Lake laptop, `DRHD#0` (`00:02.0` iGPU only) stays on **firmware-owned, unaudited VT-d tables** so the BIOS GOP scanout stays alive; kernel deny-all applies to `DRHD#1` (`INCLUDE_PCI_ALL`). |
| **Bare-Metal Evidence** | Archived raw dumps & checksummed optical telemetry for M1/M1b probes, Slice 2 Ring-3 KPTI spike (`VERW` `+53` cycles), and Slice 3 sealed kernel (`docs/raw/`). | **Bare-metal optical decode is unconfirmed for Slices 4–6** (Slices 4–6 booted on the laptop and returned cleanly to Windows, but no decoded optical barcode archive exists for them yet). |
| **OS Services** | — | No preemptive multi-task scheduler, IPC, dynamic allocator, filesystem, SMP, network/audio drivers, or general userland. |

## TCB & Architecture Summary

- **Proved (Verus):** Pure decision, encoding, and state-machine invariants in [`verified/`](verified/) (`boot_guards.rs`, `ptable.rs`, `slots.rs`, `cap_pt.rs`, `vtd.rs`, `validator.rs`) and [`build/verified/`](build/verified/) (`ecs_graph.rs`, `release_gate.rs`, `cost_gate.rs`).
- **Trusted / Unverified TCB:** All of [`kernel/src/main.rs`](kernel/src/main.rs) (page-table writes, CR3 switches, VT-d register ordering, ACPI/DMAR parsing, `.kpti` assembly, reboot), the `llvm-objdump` text-based binary gates, `rustc`/LLVM, Verus/Z3, `vstd`, UEFI/OVMF, SMM, CPU microcode, and firmware-owned `DRHD#0` tables on bare metal.
- See [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the complete TCB breakdown, threat model, and positioning vs. seL4, Atmosphere, Singularity, RockSalt, and Linux.

## Repository Layout

- [`verified/`](verified/) — 6 `#![no_std]` Verus crates (`boot_guards.rs`, `ptable.rs`, `slots.rs`, `cap_pt.rs`, `vtd.rs`, `validator.rs`).
- [`kernel/src/main.rs`](kernel/src/main.rs) — Bare-metal x86-64 UEFI kernel calling the verified crates.
- [`build/`](build/) — Pure-Rust build & release engine (`no` crates.io dependencies, `no` Python/shell scripts; links `vstd` for its 3 Verus crates and invokes locked external tool binaries).
- [`probes/`](probes/) — Read-only hardware probes (`m1_probe.rs`, `m1b_probe.rs`) and Ring-3 KPTI silicon spike (`ring3_spike.rs`).
- [`docs/`](docs/) — Hardware reports (`LAPTOP-HARDWARE-REPORT.md`, `M1B-SECURITY-HARDWARE-REPORT.md`) and raw captures + LLM-assisted adversarial review archives (`docs/raw/`).
- [`SECURITY-MODEL.md`](SECURITY-MODEL.md), [`RELEASE-BAR.md`](RELEASE-BAR.md), [`SLICE.md`](SLICE.md), [`DECISIONS.md`](DECISIONS.md) — Threat model, release checklist with met/not-met status, milestone log, and architectural decision record.

## Reproducing Proofs & Builds

### Option A: Verify All 9 Proof Crates Directly with Stock Verus

You do not need QEMU or the locked Windows build engine just to run the Verus proofs. All 9 verified crates are standalone and verify directly with stock [Verus](https://github.com/verus-lang/verus) (tested against release `0.2026.11.02.8bf68ee`, Rust `1.99.1`):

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
```

*(Note on `verus-core`: standalone proof checking works with stock Verus above. Linking the 6 OS crates as `#![no_std]` `.rlib`s into `BOOTX64.EFI` uses a `no_std` `vstd` build (`vargo build --vstd-no-std`).)*

### Option B: Full Locked Build, Binary Gates & 7/7 QEMU Suite (Windows x86-64 Host)

The full UEFI build + `llvm-objdump` binary gate + QEMU `q35` / OVMF / `intel-iommu` harness currently targets **Windows x86-64** hosts with locked tool binaries:

1. **Toolchain:** [`rust-toolchain.toml`](rust-toolchain.toml) pins Rust `1.99.1` to match the Verus release's `version.json` (`1.99.1-x86_64-pc-windows-msvc`). Required rustup components/targets: `llvm-tools` (for `llvm-objdump`) and `x86_64-unknown-uefi`.
2. **External tool binaries:** Provide a Windows Verus host build, a `no_std` Verus `vstd` build (`verus-core`), and QEMU (`qemu-system-x86_64.exe` + `edk2-x86_64-code.fd` OVMF firmware).
3. **Configure tool paths** (no paths are hardcoded in the repo):
   - Either set environment variables `RUST_SYSROOT`, `VERUS_CORE_DIR`, `VERUS_HOST_DIR`, and `QEMU_DIR` matching [`tools/tools.lock.json`](tools/tools.lock.json), **or**
   - Copy [`tools/tools.lock.json`](tools/tools.lock.json) to gitignored `tools/tools.lock.local.json` with your local paths and binary SHA-256s (or set `CREATEOS_TOOLS_LOCK`).
4. **Run:**
   ```bash
   cargo xtask self-test   # 7/7 build-engine & M0 gate self-tests (includes assert(false) anti-vacuity)
   cargo xtask build       # Full Verus proof cache, Gates 1-8, BOOTX64.EFI build & 7/7 QEMU suite
   cargo xtask check-efi out/esp/EFI/BOOT/BOOTX64.EFI --allow-kpti-xrstor
   ```
   *(Standalone bootstrap without Cargo: create `out/` first, then `rustc build/bootstrap.rs -o out/xtask.exe` and run `out/xtask.exe build`.)*

## Glossary

- **Gate 1–8:** Build-time enforcement stages (`1` locked binary hashes, `2` proof-escape/float/`std` source scan, `3` cached Verus verification, `4` anti-vacuity `assert(false)` plant, `5`/`5b` `llvm-objdump` SIMD/x87 & privileged-op disassembly audit, `6` PE32+ `.pdata` stack-frame ceiling, `7` link-map `__CxxFrameHandler3` strip, `8` zero-`requires` total `pub` API).
- **KPTI:** Kernel Page-Table Isolation — Ring-3 domains execute on a minimal CR3 mapping only the 1-page `.kpti` trampoline, descriptors, stacks, and the domain's own pages.
- **`S_RO` / `U_RX`:** Supervisor read-only PTE (enforced via `CR0.WP=1`, `NX=1`) / User read+execute PTE (enforced via W^X).
- **`KEdit` / `LiveSwapSlot`:** Atomic code-block admission and swap state machine (`verified/validator.rs`) whose refusal path leaves active state unchanged.
- **`PUBLISH=PERMITTED`:** Final verdict from `build/verified/release_gate.rs` only after all required build/QEMU tickets match the source tree and re-hashed `BOOTX64.EFI`.

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in this work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
