<img src="docs/assets/createos-blackhole.webp" alt="" />

<p align="center"><sub><em>Rendered during boot in CreateOS v1.</em></sub></p>

<img src="docs/assets/createos-banner.png" alt="" />

**CreateOS** is an experimental bare-metal x86-64 UEFI microkernel written in Rust whose core security policies, page-table rules, VT-d table encoders, scheduling, compiler/validator logic, and editor state machine are formally proved in [Verus](https://github.com/verus-lang/verus).

> **Honest current scope (`feat/block-lang-v0`):** CreateOS currently builds **two** UEFI binaries over one shared unverified Layer-1 hardware layer (`kernel/hal`, `420` assembly lines):
> 1. **Verify binary (`BOOTX64.EFI`):** boots the foundation suite, runs the Verus-proved compiler/validator pipeline (`block_ir` → `block_emit` → `validator`, v0–v3), 25 hostile Ring-3 probes, and 60/144 Hz beat tests.
> 2. **Production workstation binary (`createos-prod.efi`):** boots an interactive microkernel v2 workstation with Ring-3 domains, login/lock screen, Verus-proved editor (`app_edit_v1`), encrypted NVMe CoW vault, and a live-editable Ring-3 block compiler fronted by Verus-proved Wall 1 (`block_ir_v1` → `block_emit_v1` → `validator`) and confined by Wall 2 hardware Ring-3 KPTI/W^X/LAPIC/VT-d (`r3_jit_v2`).
>
> **Important caveats upfront:** Phase 16B `createos-prod.efi` (`850f902`) was booted and optically verified (`11/11` settled frames, `XOR8 = 0x00`) on a real **MSI Stealth 16 (`i7-13620H`)** in strictly read-only Boot A mode (`DRHD#0` iGPU + `DRHD#1` deny-all, `0` SSD touches, live Intel PTT TPM 2.0 CRB `b2 = 0xE7`), while interactive NVMe vault R/W and `64 MiB` Argon2id keyslot unwrap remain **QEMU Q35 + OVMF + Intel VT-d** only (bare-metal NVMe writes stay double-locked off whenever `!is_hypervisor`). In `r3_jit_v2.rs`, text-to-`OpV1` parsing/lowering is safe unverified Rust while `OpV1 -> x86-64` emission, RO-input confinement, and machine-code admission are Verus-proved (`block_emit_v1` + `validator`). Enrolled disks authenticate login directly via in-kernel RFC 9106 Argon2id (`m = 65,536 KiB = 64 MiB, t = 3, p = 4`) in a VT-d-isolated (`P = 0`) physical slab + AEAD keyslot unwrap and HMAC-SHA256 superblocks; the compiled bootstrap passphrase digest is used only on first boot before enrollment. TPM 2.0 CRB `GetCapability` + `PCR_Read(0, 2, 4, 7)` (`164 B` Verus parser) + read-only `NV_Read`/`StartAuthSession`/`PolicyPCR`/`Unseal`/`FlushContext` are verified on real Intel PTT silicon (`b2 = 0xE7`), while flipping `aem_verified = true` still requires provisioning handles `0x0140_0020` and `0x8100_0020` on the target TPM (QEMU lacks `swtpm` and reports `degraded_no_tpm=1 aem_verified=0`).

> "What can be guaranteed should be guaranteed. What must be measured should be measured. What remains unknown should be explicit." — [*Correct at Construction*](https://github.com/DanielBrittainJr/correct-at-construction)

## At a Glance (`feat/block-lang-v0`)

| Property | Measured Status |
|---|---|
| **Verus Proofs** | **5,122** verified items across **74** crates (`70` `#![no_std]` OS crates = `5,035` + `4` build-engine crates = `87`), `0` errors, `0` `assume`/`admit`/`external_body`/`axiom` proof escapes, **exact floor sum = `5,122`** (zero slack) |
| **Anti-Vacuity & Mutation Gates** | **121** scoped Verus mutation canaries + **4** real OS-crate spec mutants + cross-crate `assert(false)` canary + **28** Gate 2 trust plants + SHA-256 spec pins (`term_grid`, `term_dirty`, `app_foundation_v1`, `app_edit_v1`) |
| **Kernel 3-Layer Split (Rule E8)** | Layer 1 HAL (`kernel/hal`, `420` asm lines, isolated `unsafe`); Layer 2 safe cores (`kernel/core` & `kernel/prod_core`, `#![forbid(unsafe_code)]` + `-F unsafe-code`); Layer 3 thin UEFI entry (`<= 60` LOC, `0` asm) |
| **Host QMP + TCG Oracles** | **26** automated QEMU Q35 + OVMF + Intel VT-d runs checking host-side CPU registers (`CR0`/`CR4`/`EFER`/`GDT`), VT-d `GSTS`/`FSTS`/`SLPT` (`74 MiB` prod pool with `64 MiB` `ProtectedPool P=0` KDF slab), `gva2gpa` unmaps, strictly read-only pre-login NVMe probe (`0` writes before login), Vault v3 `epoch = 1` save/64 MiB Argon2id keyslot-unlock/load, dual-wall `block_emit_v1` + `validator` Ring-3 live execution & negative tests, Ring-3 preemption, and TCG `-d int` traces |
| **Bare-Metal Hardware** | **MSI Stealth 16 (`i7-13620H`, Raptor Lake-H):** Cut 8 (Dec 8, verify foundation) **and** Phase 16B `createos-prod.efi` (`850f902`, Dec 17, read-only Boot A: `11/11` settled optical frames `[0xFF, 0x2D, 0xE7, 0x00, 0x3F, 0x81, 0x8B]`, `XOR8 = 0x00`, `2` VT-d DRHDs, live Intel PTT TPM 2.0 CRB `b2 = 0xE7`, `PROD_KSTACK_HWM` bucket `[8,256..8,319] B`, `0` SSD touches, clean `0xCF9` return to Windows 11); bare-metal NVMe writes remain double-locked off whenever `!is_hypervisor` |
| **Build Supply Chain** | Pure-Rust `xtask` build engine (`0` crates.io packages, `0` Python/shell scripts in repo) pinning **329** Rust sysroot files + **114** QEMU DLLs by SHA-256 (`Windows x86-64` host; `.gitattributes` pins lockfile CRLF) |

## What Is Proved vs. Tested vs. Unverified vs. Stubbed

| Area | Status | Exact Scope & Caveats |
|---|---|---|
| **Boot order & hardware lockdown** | **Compile-checked + unverified HAL** | Linear consuming typestates in [`kernel/hal/src/types.rs`](kernel/hal/src/types.rs) make skipping or reordering boot steps a compile error. Hardware MMIO/MSR/page-table writes in `kernel/hal/src/` remain unverified TCB. |
| **Page-table, VT-d, LBA-wall & nucleus rules** | **Verus-proved decision logic** | `cap_pt`, `ptable`, `vtd`, `lba_wall`, `nvme_rw_walled`, `nuc_*_v2`, `prod_display_v2`, `session_v2`, `app_foundation_v1`, `app_edit_v1` are 100% Gate-8 total (`0` caller `requires`). Hardware/MMU semantics underneath remain trusted. |
| **v0 & v1 block compiler (`block_emit`, `block_emit_v1`)** | **Verus byte-level refinement (modeled x86)** | Proved refinement against a hand-written Verus x86-64 step model + three-way CPU differential tests; `block_emit` + `block_emit_v1` link into `BOOTX64.EFI` and zero-stack `block_emit_v1::emit_v1_ring3_into` + `validator` link into `createos-prod.efi`. |
| **v2 & v3 block compiler (`block_emit_v2_*`, `block_emit_v3_*`)** | **Verus encoding + validator proofs (NOT a CPU model)** | Proves emitted bytes match the intended instruction listing and pass `validator_v2`; explicitly does **not** prove arbitrary x86 execution matches the math fold. Loops/sort/gather/scatter are tested against reference evaluators on test workloads. |
| **Prod live editor compiler (`kernel/prod_core/src/r3_jit_v2.rs`)** | **Dual-wall verified codegen + safe unverified parser** | `#![forbid(unsafe_code)]` text-to-`OpV1` parser (unverified safe Rust) feeding Verus-proved **Wall 1** (`block_emit_v1::emit_v1_ring3_into` + `validator::validate_block`, enforcing RO-input confinement and `<= 4 KiB / 512 insns`, plus boot negative self-test) and **Wall 2** hardware containment (Ring-3 CPL=3, per-domain KPTI CR3, W^X audited PML4, clean XSAVE, exact `ud2` exit check, and hardware LAPIC preemption timer `VEC_BEAT_TIMER = 64`). |
| **Cryptography (`sha256`, `aead_chacha20`, `argon2id_mem`)** | **SHA-256 & HMAC-SHA256 functional proof; AEAD/Argon2id memory-safety + KATs** | `sha256.rs` (`53`) proves FIPS-style SHA-256 and RFC 2104 HMAC-SHA256 with pad zeroing. `aead_chacha20.rs` (`79`) zeroes ChaCha20/Poly1305 temporaries and is proved memory/bounds-safe alongside `argon2id_mem.rs` (`87`); cryptographic correctness rests on boot-time NIST / RFC 4231 / RFC 8439 / RFC 7693 / RFC 9106 known-answer tests. |
| **Prod Login & Encrypted NVMe Vault v3 (`vault_fs_v2.rs`)** | **Unverified orchestration over verified primitives (hypervisor R/W only)** | Pre-login NVMe probe is strictly read-only (`0` writes; Oracle #23 checks the full 32 MiB disk is bit-exact before login). Forward-secure SHA-256 entropy pool seeds from UEFI `EFI_RNG_PROTOCOL` + TPM2 PCR0 + `RDTSC`. Enrolled disks authenticate login directly via RFC 9106 Argon2id KEK (`Argon2Params::production_64mib()`: `m = 65,536 KiB = 64 MiB, t = 3, p = 4` in a physically carved `VT-d P = 0` `ProtectedPool` slab, volatile-zeroed after every run and on fatal/reboot paths) + AEAD-wrapped `KSL3` keyslot (`vault_id`, `kdf_salt`, random `master_key`); compiled bootstrap digest is used only before enrollment. Uses Synthetic-IV (SIV) per-page keys (`nonce = [0; 12]`, zero counter-based nonce reuse), HMAC-SHA256 authenticated dual superblocks (`SB_A`/`SB_B`, strict equal-epoch tie rejection, immediate `epoch >= 1` readability, post-commit TPM NV increment when active), NVMe Command-ID completion checks, and a lock-free fatal/panic/reboot secret scrub hook. NVMe writes stay blocked on bare metal (`!is_hypervisor`). |
| **Post-link binary checks (`build/src/gates.rs`, 34 checks)** | **16 CFG symbolic-execution Z3 checks + 18 binary fingerprints** | **Not** seL4 whole-kernel graph refinement. 16 checks build a CFG and symbolically execute decoded instructions into Z3 (`ct_eq_32/16`, `hal_explicit_zero` full CFG + inductive loop proof, `hal_scrub_stack_below`, `scrub_now` with post-`ret` cold-path audit, `verify_tpm2_mmio_uc`, `flip_prod_surface_ro`, `verify_prod_dom_zero_pixel_mappings`, `present_prod_rect_clipped`, `audit_prod_domain_pml4`, `execute_prod_revoke_barrier`, and ring surface transitions including symbolic Region-A clamp). The other 18 are linear disassembly pattern checks + Z3 side queries tied to the pinned LLVM compiler. |
| **System theorem (`sys_theorem_v2`)** | **Abstract model proof + boot snapshot check** | Proves inductive preservation over `WorkstationPosture`. At boot, `verify_prod_sys_theorem_v2` evaluates measured hardware/nucleus/display/NVMe observations plus a scripted abstract trace; live interactive session transitions are governed separately by `session_v2` and `app_edit_v1`. |
| **TPM 2.0 Anti-Evil-Maid (`tpm2.rs`, `tpm2_aem`)** | **Full CRB NV/unseal driver (real-silicon CRB verified; handles unprovisioned)** | Executes UC-mapped TPM 2.0 CRB `GetCapability`, `PCR_Read(0,2,4,7)` (`164 B` Verus parser), `NV_Read(0x0140_0020)`, `StartAuthSession(Policy)`, `PolicyPCR(0,2,4,7)`, `Unseal(0x8100_0020)`, and `FlushContext` via Verus-proved `tpm2_aem` (`63` verified) plus post-commit `NV_Increment` in `vault_fs_v2.rs`. Verified live on real MSI Stealth 16 Intel PTT silicon (`b2 = 0xE7`, leaving Windows TPM `TpmReady = True`); QEMU Q35 has no `swtpm` (wire-loopback tested; reports `degraded_no_tpm=1 aem_verified=0`). Flipping `aem_verified = true` still requires provisioning handles `0x0140_0020` and `0x8100_0020` on the target TPM. |

## Running on Real Hardware

![CreateOS running on an MSI Stealth 16 laptop displaying its checksummed optical telemetry barcode](docs/raw/cut8-laptop-optical-s191.jpg)

Cut 8 (Dec 8, verify foundation) and Phase 16B (`850f902`, Dec 17, production workstation read-only Boot A) both booted from USB on a real MSI Stealth 16 (`i7-13620H`), locked down both Intel VT-d DMA units, ran all boot self-tests (including live Intel PTT TPM 2.0 CRB `b2 = 0xE7`, `128 MiB` huge pool / `64 MiB` `P=0` KDF slab, LAPIC preemption, and Wall-1 negative tests), and painted a checksummed optical barcode (`12/12` Cut 8; `11/11` Phase 16B `[0xFF, 0x2D, 0xE7, 0x00, 0x3F, 0x81, 0x8B]`, `XOR8 = 0x00`) before cold-rebooting cleanly back to Windows 11 with zero SSD touches. Links: [Cut 8 bare-metal telemetry decode](docs/raw/cut8-laptop-telemetry-decode.txt) · [first laptop boot milestone](https://github.com/DanielBrittainJr/createos-boot).

## Architecture Overview

```mermaid
flowchart TD
    L3["Layer 3: Thin UEFI Entry (0 asm)"] --> L2V["Layer 2a: kernel/core (Verify, 0 unsafe)"]
    L3 --> L2P["Layer 2b: kernel/prod_core (Prod Workstation, 0 unsafe)"]
    L2V --> L1["Layer 1: kernel/hal (420 asm lines, isolated unsafe)"]
    L2P --> L1
    L1 --> L0["Layer 0: 70 #![no_std] Verus Proof Crates (5,035 verified)"]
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
cargo xtask self-test  # 121 mutation canaries + Gate 2/5/5b/5c/6/8 negative controls + runtime witnesses
cargo xtask build      # Full verify + prod UEFI builds + post-link gates + 26 QMP/TCG QEMU runs
```
