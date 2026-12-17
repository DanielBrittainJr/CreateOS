<img src="docs/assets/createos-blackhole.webp" alt="" />

<p align="center"><sub><em>Rendered during boot in CreateOS v1.</em></sub></p>

<img src="docs/assets/createos-banner.png" alt="" />

**CreateOS** is an experimental bare-metal x86-64 UEFI microkernel written in Rust whose core security policies, page-table rules, VT-d table encoders, scheduling, compiler/validator logic, and editor state machine are formally proved in [Verus](https://github.com/verus-lang/verus).

> **Honest current scope (`feat/block-lang-v0`):** CreateOS currently builds **two** UEFI binaries over one shared unverified Layer-1 hardware layer (`kernel/hal`, `420` assembly lines):
> 1. **Verify binary (`BOOTX64.EFI`):** boots the foundation suite, runs the Verus-proved compiler/validator pipeline (`block_ir` → `block_emit` → `validator`, v0–v3), 25 hostile Ring-3 probes, and 60/144 Hz beat tests.
> 2. **Production workstation binary (`createos-prod.efi`):** boots an interactive microkernel v2 workstation with Ring-3 domains, login/lock screen, Verus-proved editor (`app_edit_v1`), encrypted NVMe CoW vault, and a live-editable Ring-3 demo JIT (`r3_jit_v2`).
>
> **Important caveats upfront:** The last bare-metal laptop boot (MSI Stealth 16) was **Cut 8 on Dec 8** (verify foundation only); all workstation, vault, and session phases since then are verified in **QEMU Q35 + OVMF + Intel VT-d** only. The prod workstation's live demo compiler (`r3_jit_v2.rs`) is **unverified** and isolated only by Ring-3 hardware sandboxing (not `block_emit`/`validator`). TPM 2.0 anti-evil-maid unseal is a probe stub (`aem_verified = false`), and login uses one compiled passphrase hash while deriving the vault key from the typed passphrase via in-kernel Argon2id (`m = 32 KiB, t = 3, p = 4`) plus a per-vault salt.

> "What can be guaranteed should be guaranteed. What must be measured should be measured. What remains unknown should be explicit." — [*Correct at Construction*](https://github.com/DanielBrittainJr/correct-at-construction)

## At a Glance (`feat/block-lang-v0`)

| Property | Measured Status |
|---|---|
| **Verus Proofs** | **5,035** verified items across **74** crates (`70` `#![no_std]` OS crates = `4,948` + `4` build-engine crates = `87`), `0` errors, `0` `assume`/`admit`/`external_body`/`axiom` proof escapes, **exact floor sum = `5,035`** (zero slack) |
| **Anti-Vacuity & Mutation Gates** | **116** scoped Verus mutation canaries + **4** real OS-crate spec mutants + cross-crate `assert(false)` canary + **28** Gate 2 trust plants + SHA-256 spec pins (`term_grid`, `term_dirty`, `app_foundation_v1`, `app_edit_v1`) |
| **Kernel 3-Layer Split (Rule E8)** | Layer 1 HAL (`kernel/hal`, `420` asm lines, isolated `unsafe`); Layer 2 safe cores (`kernel/core` & `kernel/prod_core`, `#![forbid(unsafe_code)]` + `-F unsafe-code`); Layer 3 thin UEFI entry (`<= 60` LOC, `0` asm) |
| **Host QMP + TCG Oracles** | **26** automated QEMU Q35 + OVMF + Intel VT-d runs checking host-side CPU registers (`CR0`/`CR4`/`EFER`/`GDT`), VT-d `GSTS`/`FSTS`/`SLPT`, `gva2gpa` unmaps, NVMe anti-brick disk forensics, Ring-3 preemption, and TCG `-d int` traces |
| **Bare-Metal Hardware** | **Cut 8 (Dec 8, verify foundation only)** booted and optically decoded on an MSI Stealth 16 (`i7-13620H`); Phases 2–15B prod workstation has **not** yet been booted on real silicon (bare-metal NVMe writes remain double-locked off whenever `!is_hypervisor`) |
| **Build Supply Chain** | Pure-Rust `xtask` build engine (`0` crates.io packages, `0` Python/shell scripts in repo) pinning **329** Rust sysroot files + **114** QEMU DLLs by SHA-256 (`Windows x86-64` host; `.gitattributes` pins lockfile CRLF) |

## What Is Proved vs. Tested vs. Unverified vs. Stubbed

| Area | Status | Exact Scope & Caveats |
|---|---|---|
| **Boot order & hardware lockdown** | **Compile-checked + unverified HAL** | Linear consuming typestates in [`kernel/hal/src/types.rs`](kernel/hal/src/types.rs) make skipping or reordering boot steps a compile error. Hardware MMIO/MSR/page-table writes in `kernel/hal/src/` remain unverified TCB. |
| **Page-table, VT-d, LBA-wall & nucleus rules** | **Verus-proved decision logic** | `cap_pt`, `ptable`, `vtd`, `lba_wall`, `nvme_rw_walled`, `nuc_*_v2`, `prod_display_v2`, `session_v2`, `app_foundation_v1`, `app_edit_v1` are 100% Gate-8 total (`0` caller `requires`). Hardware/MMU semantics underneath remain trusted. |
| **v0 & v1 block compiler (`block_emit`, `block_emit_v1`)** | **Verus byte-level refinement (modeled x86)** | Proved refinement against a hand-written Verus x86-64 step model + three-way CPU differential tests; linked into the **verify** binary (`BOOTX64.EFI`). |
| **v2 & v3 block compiler (`block_emit_v2_*`, `block_emit_v3_*`)** | **Verus encoding + validator proofs (NOT a CPU model)** | Proves emitted bytes match the intended instruction listing and pass `validator_v2`; explicitly does **not** prove arbitrary x86 execution matches the math fold. Loops/sort/gather/scatter are tested against reference evaluators on test workloads. |
| **Prod live editor JIT (`kernel/prod_core/src/r3_jit_v2.rs`)** | **Unverified sandboxed demo** | Hand-written `#![forbid(unsafe_code)]` parser and x86 emitter in `createos-prod.efi`. Does **not** link `block_*` or `validator`. Isolated only by Wall 2 hardware containment (Ring-3 CPL=3, per-domain KPTI CR3, W^X audited PML4, clean XSAVE, and hardware LAPIC preemption timer `VEC_BEAT_TIMER = 64`). |
| **Cryptography (`sha256`, `aead_chacha20`, `argon2id_mem`)** | **SHA-256 functional proof; AEAD/Argon2id memory-safety + KATs** | `sha256.rs` is functionally proved against a FIPS-style spec. `aead_chacha20.rs` and `argon2id_mem.rs` are proved memory/bounds-safe in Verus; cryptographic correctness rests on boot-time RFC 8439 / RFC 7693 / RFC 9106 known-answer tests. |
| **Prod Login & Encrypted NVMe Vault (`vault_fs_v2.rs`)** | **Unverified orchestration over verified primitives (hypervisor R/W only)** | Vault key is derived from the **typed passphrase** sealed in `SecretLease` via verified `argon2id_mem` (`m = 32 KiB, t = 3, p = 4` in `.bss`; `64 MiB` profile awaits slab allocator) + a per-vault 16-byte `SLT2` salt stored in `SB_A`/`SB_B`. Uses a 2-level AEAD tag-chained CoW layout (`Write(FILE) -> Flush -> Write(DIR) -> Flush -> Write(SB) -> Flush`), fails closed on superblock I/O/corruption errors, and tracks in-session monotonic epoch/nonce floors. Login still authenticates against one compiled salted SHA-256 credential digest; NVMe writes are blocked on bare metal (`!is_hypervisor`). |
| **Post-link binary checks (`build/src/gates.rs`, 34 checks)** | **15 CFG symbolic-execution Z3 checks + 19 binary fingerprints** | **Not** seL4 whole-kernel graph refinement. 15 checks build a CFG and symbolically execute decoded instructions into Z3 (`ct_eq_32/16`, `hal_scrub_stack_below`, `scrub_now`, `verify_tpm2_mmio_uc`, `flip_prod_surface_ro`, `verify_prod_dom_zero_pixel_mappings`, `present_prod_rect_clipped`, `audit_prod_domain_pml4`, `execute_prod_revoke_barrier`, ring surface transitions, `hal_explicit_zero`). The other 19 are linear disassembly pattern checks + Z3 side queries (4 constant-only) tied to the pinned LLVM compiler. |
| **System theorem (`sys_theorem_v2`)** | **Abstract model proof + boot snapshot check** | Proves inductive preservation over `WorkstationPosture`. At boot, `verify_prod_sys_theorem_v2` evaluates measured hardware/nucleus/display/NVMe observations plus a scripted abstract trace; live interactive session transitions are governed separately by `session_v2` and `app_edit_v1`. |
| **TPM 2.0 Anti-Evil-Maid (`tpm2.rs`, `tpm2_aem`)** | **Live CRB probe + unseal stub** | Performs real UC-mapped TPM 2.0 CRB `GetCapability` and `PCR_Read` when ACPI TPM2 is present, but NV unseal is not yet provisioned and honestly reports `aem_verified = false` (`HardwareTpm2PolicyMismatch` or `DegradedNoTpm`). |

## Running on Real Hardware

![CreateOS running on an MSI Stealth 16 laptop displaying its checksummed optical telemetry barcode](docs/raw/cut8-laptop-optical-s191.jpg)

Cut 8 (Dec 8, verify foundation) booted from USB on a real MSI Stealth 16 (`i7-13620H`), locked down the hardware, ran 25 hostile breakout probes and timed 60/144 Hz loops, and painted a checksummed optical barcode (`12/12` frames identical) before rebooting cleanly back to Windows. Links: [bare-metal telemetry decode](docs/raw/cut8-laptop-telemetry-decode.txt) · [first laptop boot milestone](https://github.com/DanielBrittainJr/createos-boot). A fresh laptop boot of the current `createos-prod.efi` workstation image is still pending.

## Architecture Overview

```mermaid
flowchart TD
    L3["Layer 3: Thin UEFI Entry (0 asm)"] --> L2V["Layer 2a: kernel/core (Verify, 0 unsafe)"]
    L3 --> L2P["Layer 2b: kernel/prod_core (Prod Workstation, 0 unsafe)"]
    L2V --> L1["Layer 1: kernel/hal (420 asm lines, isolated unsafe)"]
    L2P --> L1
    L1 --> L0["Layer 0: 70 #![no_std] Verus Proof Crates (4,948 verified)"]
    L2V --> L0
    L2P --> L0
```

See [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the full TCB breakdown, exact proof boundaries for both `BOOTX64.EFI` and `createos-prod.efi`, and remaining known limitations.

## Run the Proofs & Build

Individual standalone Verus crates can be checked on any OS with stock [Verus](https://github.com/verus-lang/verus) (`0.2026.11.02.8bf68ee`, Rust `1.99.1`), for example:

```bash
verus --crate-type=lib verified/sha256.rs
verus --crate-type=lib verified/lba_wall.rs
verus --crate-type=lib verified/app_foundation_v1.rs
```

The full Windows x86-64 UEFI build, cross-crate `.vir` DAG, post-link binary gates, and 26-run QEMU QMP + TCG oracle suite run via the pure-Rust `xtask` build engine (requires locally provisioned locked tools matching [`tools/tools.lock.json`](tools/tools.lock.json) — no automated downloader or CI exists yet):

```powershell
cargo xtask prove      # Gate 1 + Gate 2 + Gate 8 + all 74 Verus crates + Gate 2b canary
cargo xtask self-test  # 116 mutation canaries + Gate 2/5/5b/5c/6/8 negative controls + runtime witnesses
cargo xtask build      # Full verify + prod UEFI builds + post-link gates + 26 QMP/TCG QEMU runs
```
