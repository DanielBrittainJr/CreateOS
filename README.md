# CreateOS v2

A formally verified, bare-metal x86-64 real-time operating system built in `#![no_std]` Rust and proved with [Verus](https://github.com/verus-lang/verus), engineered for deterministic 60 Hz execution on real Intel hardware.

## Current Milestone Status (2026-12-08)

| Milestone | Scope | Status |
|---|---|---|
| **M0** | Mechanical guardrails: SHA-256 tool lock (`rustc 1.99.1`, `verus-core`, `z3`, `vstd.vir`, QEMU/OVMF, Intel SDM Rev `093`), trust/escape scanner, full-`.vir` SHA-256 proof cache, anti-vacuity plant, post-link `.efi` SSE/AVX scanner, PE/COFF `.pdata` stack-frame gate | **DONE** (all 6 planted-fault self-tests passing) |
| **M1** | Read-only bare-metal UEFI hardware probe on MSI Stealth 16 Studio A13VG (Intel i7-13620H): ACPI `DMAR`/`MADT`/`MCFG`, CPUID crystal TSC (`2,918,400,000 Hz` = exact `48,640,000` ticks/beat at 60 Hz), P/E core map, UEFI handoff `CR0`/`CR4`/`EFER`/`PAT`/`APIC_BASE`, GOP (`0x40_0000_0000`), UEFI memory map (69 entries), and bare-metal `MSR_SMI_COUNT` (`0` SMIs over 5 s) | **DONE** ([report](docs/LAPTOP-HARDWARE-REPORT.md)) |
| **M2a** | Thin bootable 60 Hz heartbeat kernel: Verus-proved CPU safety guards, GDT + temporary UEFI CS alias + 64-bit TSS (`IST1`–`IST3`) + 256-vector IDT (Win64 32-byte shadow space), legacy 8259 PIC + IOAPIC + ALL LAPIC LVT masking, dynamic `IA32_APIC_BASE` (xAPIC/x2APIC), drift-free race-free 60 Hz beat loop, Option-A SMI blame filter + `n=3` Quarantine state machine | **DONE** (`67 verified, 0 errors`, 0 disallowed SSE/AVX ops, max `.pdata` frame `344 B`, 15/15 QEMU beats + clean ACPI poweroff) |
| **M2b** | Verus-proved x86-64 PTE/PDE encoders, PAT slot mapping, 3-way UC/WC/WB classifier, bidirectional `audit_leaf_entry`, and bidirectional `slots.rs` admitter; audited L0 4-level page tables (`U/S=0`, `A=1`, `D=1`, `W^X`, `PAT1=WC`, `UC` MMIO, IST1-3 guard pages), full SDM PAT/`CR3`/`CR0.WP=1` switch, real `MSR_SMI_COUNT` bare-metal hook, and planted-fault `#PF` traps | **DONE + Fable-Audited** (`138 verified, 0 errors`, `35,840 B` EFI, 0 disallowed SSE/AVX ops, max `.pdata` frame `1,320 B`, `152/160` asm lines, 15/15 QEMU beats + 2/2 planted-fault `#PF` traps) |
| **M3a / M3b** | Bare-metal MSI Stealth 16 60 Hz boot + clean NVMe halt + Verus-proved static 39-bit 3-level Intel VT-d DMA confinement (honoring `00:02.0` RMRR) | Next |
| **M4a / M4b** | Verus-proved frame + per-instruction AVX2 block validator (`T1`–`T10`: safety, bounds, work bound, termination) | Planned |
| **M5 / M6** | Live hardware-wall block swap + first real 60 Hz engine application on CreateOS | Planned |

## Repository Layout

- `verified/` — 100% Verus-proved `#![no_std]` Rust crates (`0` `unsafe`, `0` `assume`/`external_body`, `0` floats), compiled directly by Verus and linked into the kernel.
- `kernel/` — Minimal L0 UEFI x86-64 hardware edge (audited under strict asm-line ratchet, post-link `.efi` SSE/AVX scanner, and PE/COFF `.pdata` stack-frame gate).
- `probes/` — Read-only bare-metal UEFI hardware probe (`m1_probe.rs`).
- `tools/` — SHA-256 tool lock (`tools.lock.json`), M0 mechanical guardrails (`m0_gate.py`), and single-command reproducible runner (`build.py`).
- `docs/` — Locked engineering decisions (`DECISIONS.md`) and bare-metal laptop measurements (`docs/LAPTOP-HARDWARE-REPORT.md`, `docs/raw/`).

## Build, Prove & Verify

```powershell
# Run all 6 planted-fault M0 guardrail self-tests
python tools/m0_gate.py self-test

# Prove with Verus, verify all M0 gates, link BOOTX64.EFI, and boot in QEMU
python tools/build.py
```
