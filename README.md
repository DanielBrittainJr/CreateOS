# CreateOS v2

A formally verified, security-first, bare-metal x86-64 real-time operating system built in `#![no_std]` Rust and proved with [Verus](https://github.com/verus-lang/verus), engineered with two co-equal pillars:

1. **Making (`build/`):** A pure-Rust + Verus Flat ECS Build & Release Engine (zero Python, zero external crates) with Verus-proved read-bounded reverse indexing, DAG acyclicity, `O(1)` release `Gate`, overflow-safe cost gate, compiler `.d` depfile enforcement, and hardened M0 Gates 1–8.
2. **Running (`verified/` + `kernel/`):** A formally verified bare-metal x86-64 OS targeting Uniform Ring-3 KPTI isolation, Exit-by-Fault (`0x80_0000_0000`), proved 39-bit Intel VT-d & Interrupt Remapping, AVX2 + `FTZ+DAZ` + single-`XRSTOR` isolation, Verus `validator.rs`, and deterministic rate-agnostic rational beats on MSI Stealth 16 (Intel i7-13620H) silicon.

See [`RELEASE-BAR.md`](RELEASE-BAR.md) for the fixed `v0.1.0` quality & proof bar (zero calendar dates), [`DECISIONS.md`](DECISIONS.md) for locked architectural decisions, and [`SLICE.md`](SLICE.md) for the active slice.

## Repository Layout

- `build/verified/` — Verus-proved build engine core (`ecs_graph.rs`, `release_gate.rs`, `cost_gate.rs`; `63 verified, 0 errors`, 100% Gate 8 total `pub` exec API).
- `build/src/` — Pure-Rust stdlib build & release engine linked directly against `build/verified/*.rlib` (`build/MIGRATION-FROM-PYTHON.md` documents 100% coverage handoff from retired Python scripts).
- `verified/` — Verus-proved `#![no_std]` OS crates (`0` `unsafe`, `0` escapes, `0` floats, `0` `std`), compiled directly by `verus-core` and linked into the kernel.
- `kernel/` — Minimal L0 UEFI x86-64 hardware edge (audited under strict asm-line ratchet, hardened Gate 5 SIMD/x87 scanner, Gate 5b privileged-instruction census, and Gate 6 PE/COFF `.pdata` stack-frame gate).
- `probes/` — Read-only bare-metal UEFI hardware probe (`m1_probe.rs`).
- `tools/` — SHA-256 tool lock (`tools.lock.json`).
- `docs/` — Bare-metal laptop hardware report (`docs/LAPTOP-HARDWARE-REPORT.md`) and raw telemetry (`docs/raw/`).

## Build, Prove & Verify (100% Pure Rust — Zero Python, Zero Shell Scripts)

```bash
# Run all 7 scaling (N vs 10N), runner trust (R3 .d), O(1) Gate & M0 Gate planted-fault self-tests
cargo xtask self-test

# Prove build/verified + verified, enforce Gates 1-8 & R3 .d depfiles, link BOOTX64.EFI, and boot QEMU
cargo xtask build

# Fast incremental prove + build + Gates 1-8 (skip QEMU)
cargo xtask build --no-qemu
```

*(Standalone ustc one-liner also works without Cargo: `rustc build/bootstrap.rs -o out/xtask && ./out/xtask self-test`.)*

*(The pre-redesign Ring-0 M3a laptop-bootable prototype is permanently preserved at git tag `archive/v2-ring0-prototype`.)*
