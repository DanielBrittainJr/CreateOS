# Migration from Python (`tools/build.py` + `tools/m0_gate.py`) to Pure Rust + Verus (`build/`)

**Making Rule `R12`:** Before retiring any script, every single check it performed must be accounted for in the replacement with zero dropped coverage.

## Complete Check-by-Check Coverage Handoff Table

| # | Legacy Python Check (`tools/m0_gate.py` / `tools/build.py`) | New Rust + Verus Engine (`build/`) | Status & Enhancements |
|---|---|---|---|
| 1 | `check_lock` (`tools.lock.json` size + SHA-256 of `toolchain`, `verus_core`, `verus_host`, `qemu`) | `build/src/json_lock.rs::ToolLock::check_all` + pure-Rust FIPS 180-4 `sha256.rs` (NIST-tested) | **100% parity + zero external runtime** |
| 2 | Recursive `verified/**/*.rs` scan + `scan_trust_file` (nested comments, raw/escaped strings, char literals, 15 forbidden escape patterns + `f32`/`f64`) | `build/src/gates.rs::scan_trust_file` + `collect_rs_recursive` | **100% parity + `ban_std` check for `#![no_std]` crates + scans `build/verified/**/*.rs`** |
| 3 | `count_honest_asm_lines` + kernel asm-line ratchet (`<= 160`) | `build/src/gates.rs::count_honest_asm_lines` + `main.rs` ratchet | **100% parity** |
| 4 | `prove_with_cache` (SHA-256 content-hashed `.vir`/`.rlib` cache, manifest verification, `verification results:: N verified, 0 errors`, `N >= 5`) | `build/src/runner.rs::prove_verus_crate` | **Upgraded:** atomic temp-dir + rename cache commits, canonical all-output hashing, foreign-key/swapped-output rejection, hard per-job timeout + clean kill, verifies BOTH `build/verified/*` (`verus-host`) and `verified/*` (`verus-core`) |
| 5 | Anti-vacuity plant (`assert(false)` must fail) | `build/src/selftest.rs` Check 6 | **100% parity** |
| 6 | `scan_efi_sse` (`llvm-objdump -d --x86-asm-syntax=intel`, `xmm*`/`ymm*`/`zmm*`/`mm*`/`st(0..7)`, SIMD/x87 mnemonics, audited `ldmxcsr` count) | `build/src/gates.rs::audit_efi_disasm` | **Hardened (Fable Pass #2):** adds `*64` (`xsave64`/`xrstor64`/`fxsave64`/`fxrstor64`/`xsaveopt64`/`xsavec64`/`xsaves64`), `emms`/`femms`, memory-only x87 ops (`fldcw`/`fnstsw`/`fstcw`/`fnstenv`/`fild`/`fist*`/`fwait` etc.), and `.kpti`-scoped `xrstor64` allowlist |
| 7 | `inspect_efi_stack` (PE32+ `.pdata`/`.xdata` `UNWIND_CODE` opcodes 0..10, chained unwind rejection, `entry_count > 0`, `<= 4,096 B`) | `build/src/gates.rs::inspect_efi_stack` | **100% parity** |
| 8 | `__CxxFrameHandler3` strip check on link `.map` | `build/src/gates.rs::check_map_no_cxx_frame_handler` | **100% parity** |
| 9 | Kernel build (`rustc` + `rust-lld` + `-sse,-sse2` + `/Brepro` + `/DEBUG:NONE`) | `build/src/runner.rs::compile_rustc_with_depfile` | **Upgraded (R3):** mandatory `--emit=dep-info,link` `.d` depfile verification; any undeclared repo-internal read FAILS the job and BLOCKS caching |
| 10 | QEMU Q35 + OVMF + `intel-iommu` normal boot (11 markers) + 2 planted-fault boots (`plant_wp_fault` `#PF 0x3`, `plant_col_isolation_fault` `#PF 0x0`) | `build/src/main.rs::run_qemu_once` + `run_pipeline` | **100% parity + threaded stdout/stderr drain & hard timeout clean kill** |
| 11 | `m0_gate.py self-test` (6 M0 gate self-tests) | `createos-build.exe self-test` (`build/src/selftest.rs`, 7 suites) | **Superset:** retains all 6 M0 gate self-tests + adds `N` vs `10N` ECS count gate, `O(1)` Release Gate plants, Cost Gate plants, R3 `.d` undeclared-read plant, cache tamper/swap/foreign plants, timeout kill plant, Gate 5b plants, Gate 8 plants |

## New Capabilities Beyond Retired Python Scripts

1. **Verus-Proved Flat ECS Build Graph (`build/verified/ecs_graph.rs`, 30 verified, 0 errors):** Integer-indexed `FileId`/`JobId` tables, deduplicated reverse `file -> [jobs]` buckets, opaque `Reader<'a>` proving `final(reader).seen() == old(reader).seen() + buckets[file]@`, single-producer + strict DAG acyclicity, `decide_one` early cutoff, and general `reuse_is_sound` DAG theorem.
2. **Verus-Proved `O(1)` Release `Gate` (`build/verified/release_gate.rs`, 22 verified, 0 errors):** Unforgeable `(Key, generation, slot, attempt)` `Ticket`s and `O(1)` `can_publish` binding source tree + exact `BOOTX64.EFI` SHA-256 bytes (re-hashed right before publish to eliminate TOCTOU drift).
3. **Verus-Proved Cost Gate (`build/verified/cost_gate.rs`, 11 verified, 0 errors):** Overflow-safe `card x costs * margin` budget verdict (`WITHIN` / `OVER` / `UNKNOWN`).
4. **Gate 5b (`build/src/gates.rs`):** Privileged-instruction census (`0` `syscall`/`sysret`/`swapgs`/`popfq`/`std`/`stac`/`sysenter`/`sysexit`/`clts`/`invd`) + `.kpti <= 4,096 B` section ceiling.
5. **Gate 8 (`build/src/gates.rs`):** Total public edge API check (zero `requires` on `pub` exec fns, private fields on `#[verifier::type_invariant]` structs) — 100% enforced on `build/verified/*.rs` today and ready for new Security-First `verified/*.rs` modules.
6. **Zero Python & Zero Shell Scripts (`D56.1`):** 100% cross-platform pure-Rust bootstrap (`build/bootstrap.rs`) invoked via zero-dependency `cargo xtask` (or standalone `rustc build/bootstrap.rs -o out/xtask`).
