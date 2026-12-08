# Migration from Early Build Scripts to Pure Rust + Verus (`build/`)

The verification, disassembly, stack-bound, and QEMU checks from the earliest Python and PowerShell build scripts were ported into the pure-Rust + Verus engine in `build/`.

## Check-by-Check Coverage Table

| # | Original Prototype Check | Current Pure-Rust + Verus Engine (`build/`) | Notes |
|---|---|---|---|
| 1 | Tool lockfile size + SHA-256 verification | `build/src/json_lock.rs::ToolLock::check_all` + pure-Rust FIPS 180-4 `sha256.rs` (NIST-tested) | Supports `${VAR}` env expansion & gitignored `tools/tools.lock.local.json`. |
| 2 | Recursive `verified/**/*.rs` proof-escape & float scan | `build/src/gates.rs::scan_trust_file` + `collect_rs_recursive` | Adds `ban_std` for `#![no_std]` crates and scans `build/verified/**/*.rs`. |
| 3 | Kernel inline/global asm-line ratchet | `build/src/gates.rs::count_honest_asm_lines` + `main.rs` ratchet | Ratchet grew from `<= 160` (early Ring-0 heartbeat) to `<= 275` (`267` current) when KPTI trampoline, 256-vector IDT stubs, GDT seal, and `xrstor64`/`verw` were added. |
| 4 | Cached Verus verification (`N verified, 0 errors`) | `build/src/runner.rs::prove_verus_crate` | Atomic temp-dir + rename cache commits, canonical all-output hashing, foreign-key/swapped-output rejection, hard per-job timeout + kill. |
| 5 | Anti-vacuity plant (`assert(false)` must fail) | `build/src/selftest.rs` Check 6 | Retained in every `self-test` run. |
| 6 | Disassembly SIMD/x87 scanner (`llvm-objdump -d --x86-asm-syntax=intel`) | `build/src/gates.rs::audit_efi_disasm` | Hardened with `*64` XSAVE/FXSAVE forms, `emms`/`femms`, memory-only x87 ops (`fxtract`/`ffreep`/etc.), prefix stripping (`addr32`/`notrack`/`bnd`/`xacquire`/`xrelease`/`rex.w`/segments), `<unknown>`/`(bad)` rejection in `.kpti`, and exact count (`1` `.kpti` `xrstor64`, `1` `.text` `xsetbv`). |
| 7 | PE32+ `.pdata`/`.xdata` single-frame stack ceiling (`<= 4,096 B`) | `build/src/gates.rs::inspect_efi_stack` | Rejects chained unwind info and checks `entry_count > 0`. |
| 8 | `__CxxFrameHandler3` strip check on link `.map` | `build/src/gates.rs::check_map_no_cxx_frame_handler` | Retained. |
| 9 | Kernel build (`rustc` + `rust-lld` + `-sse,-sse2` + `/Brepro` + `/DEBUG:NONE`) | `build/src/runner.rs::compile_rustc_with_depfile` | Mandatory `--emit=dep-info,link` `.d` depfile enforcement; undeclared repo-internal reads fail the job and block caching. |
| 10 | QEMU `q35` + OVMF + `intel-iommu` boot suite | `build/src/main.rs::run_qemu_once` + `run_pipeline` | Expanded from 11 markers + 2 planted faults to 28+ markers + 6 planted Ring-0 fault boots (`7/7` QEMU boots). |
| 11 | Gate self-test suite | `cargo xtask self-test` (`build/src/selftest.rs`, 7 suites) | Adds `N` vs `10N` ECS visit-count check, `O(1)` Release Gate plants, Cost Gate plants, `.d` undeclared-read plant, cache tamper/swap/foreign plants, timeout kill plant, Gate 5b/8 plants. |

## Additions Beyond the Original Scripts

1. **Verus-Proved Flat ECS Build Graph (`build/verified/ecs_graph.rs`, 30 verified, 0 errors):** Integer-indexed `FileId`/`JobId` tables, deduplicated reverse `file -> [jobs]` buckets, opaque `Reader<'a>`, single-producer + DAG acyclicity, and `reuse_is_sound`.
2. **Verus-Proved `O(1)` Release `Gate` (`build/verified/release_gate.rs`, 22 verified, 0 errors):** Module-private `(Key, generation, slot, attempt)` `Ticket`s and `O(1)` `can_publish`. *(Note: `Ticket` privacy prevents external forging, while `report(ticket, passed)` trusts the unverified caller in `build/src/main.rs` to supply the true gate result and final re-hashed EFI digest.)*
3. **Verus-Proved Cost Gate (`build/verified/cost_gate.rs`, 11 verified, 0 errors):** Overflow-safe `card * cost * margin` budget check (`WITHIN` / `OVER` / `UNKNOWN`).
4. **Gate 5b (`build/src/gates.rs`):** Privileged + VMX instruction denylist and `.kpti <= 4,096 B` ceiling.
5. **Gate 8 (`build/src/gates.rs`):** Enforces zero `requires` on `pub` exec functions and private fields on `#[verifier::type_invariant]` structs across all 9 verified crates.
6. **Pure-Rust Bootstrap (`build/bootstrap.rs`):** Zero Python, zero shell scripts, zero crates.io dependencies (invoked via `cargo xtask` or standalone `rustc`; full UEFI+QEMU build currently targets Windows x86-64 hosts, while proof crates verify directly with stock Verus on any OS).
