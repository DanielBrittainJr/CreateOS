# CreateOS Security Model & Trusted Computing Base (`feat/block-lang-v0`)

This document separates what is formally proved in Verus, what is checked by post-link binary gates or QEMU host oracles, what is safe-but-unverified Rust, what is unverified `unsafe`/assembly TCB, and what is currently a stub.

## 1. Two Binaries, Different Isolation Guarantees

CreateOS currently builds **two** UEFI binaries over one shared Layer-1 HAL (`kernel/hal`, `420` assembly lines, Rule E8 enforced):

1. **Verify Binary (`out/esp/EFI/BOOT/BOOTX64.EFI` — `kernel/core`):**
   - Links the Verus-proved `block_ir` / `block_emit` / `validator` compiler pipeline (v0–v3), `beat_pub` / `beat_pub_v2`, `sched`, and `sys_gov`.
   - Enforces **dual isolation** (Wall 1 verified static machine-code validation + Wall 2 Ring-3 KPTI / W^X / LAPIC preemption / Intel VT-d) for verified compute blocks admitted through `validator` / `validator_v2`.
   - **Caveat on `system_isolation`:** `verified/system_isolation.rs` composes `cap_pt`, `sha256`, `validator`, `sched`, `sys_gov`, `block_ir`, and `block_emit`. It does **not** import `vtd`; VT-d confinement is proved separately in `verified/vtd.rs`, `verified/vtd_nvme.rs`, and `verified/vtd_nvme_rw.rs` and checked at runtime/QMP.
   - **Caveat on v0/v1 vs. v2/v3 emitters:** `block_emit` (v0) and `block_emit_v1` (v1) prove byte-level refinement against a hand-written Verus x86-64 step model (plus three-way CPU differential tests). `block_emit_v2_*` and `block_emit_v3_*` prove instruction-encoding correctness and `validator_v2` acceptance only — as their source comments state, they are **not** a CPU execution model.

2. **Production Workstation Binary (`out/esp-prod/EFI/BOOT/BOOTX64.EFI` — `kernel/prod_core`):**
   - Links Verus-proved `nuc_*_v2`, `prod_display_v2`, `session_v2`, `auth_fsm`, `kbd_ps2`, `aux_ps2`, `lba_wall`, `vtd_nvme_rw`, `nvme_rw_walled`, `aead_chacha20`, `argon2id_mem`, `tpm2_aem`, `sha256`, `boot_guards`, `boot_parse_v2`, `pci_seal_v2`, `sys_theorem_v2`, `app_foundation_v1`, and `app_edit_v1`.
   - **Single-wall isolation for live-edited blocks (`r3_jit_v2.rs`):** `kernel_prod_core` does **not** link `block_*` or `validator`. The live-editable Ring-3 demo compiler (`kernel/prod_core/src/r3_jit_v2.rs`) is unverified safe Rust; its emitted Ring-3 code is isolated by **Wall 2 only** (Ring-3 CPL=3, per-domain KPTI CR3, W^X audited PML4, clean XSAVE scrub, and hardware LAPIC preemption timer `VEC_BEAT_TIMER = 64`).
   - **Ring-0 UI & Vault orchestration:** `surface_v2.rs`, `glyphs_v2.rs`, `spring_v2.rs`, and `vault_fs_v2.rs` are `#![forbid(unsafe_code)]` safe Rust running in Ring 0, **not** Verus-verified.

## 2. Proved vs. Unverified TCB Table

| Component | Status | Exact Scope & Caveats |
|---|---|---|
| **70 `#![no_std]` OS Verus crates (`4,948` verified) + 4 build crates (`87` verified)** | **Verus-proved (Gate-8 total, `0` escapes)** | Total `5,035` verified items across `74` crates (`0` `assume`/`admit`/`external_body`/`axiom`; exact floor sum `5,035` with zero slack). Proves decision logic, bounds, invariants, and abstract state machines — **not** end-to-end refinement to `kernel/hal` machine state. |
| `verified/sha256.rs` (`34`) | **Functional proof + NIST KATs** | Proved functionally against a FIPS-style specification in Verus and cross-checked against NIST vectors at runtime. |
| `verified/aead_chacha20.rs` (`74`) & `verified/argon2id_mem.rs` (`87`) | **Memory/bounds proof + RFC KATs** | Proved memory-safe, panic-free, and bounds-safe in Verus (`64 MiB` parameter guard verified). Cryptographic correctness rests on boot-time RFC 8439, RFC 7693, and RFC 9106 known-answer tests. |
| `verified/block_ir*`, `block_emit`, `block_emit_v1`, `validator` | **Modeled x86 refinement + validator** | v0/v1 prove refinement against a hand-written Verus x86 step model (`spec_decode_one_insn` faithfulness to Intel hardware decode is trusted/tested). v2/v3 prove encoding + `validator_v2` acceptance only (not a CPU model). |
| `verified/app_foundation_v1.rs` (`51`) & `verified/app_edit_v1.rs` (`72`) | **Verus-proved editor state machine** | Separated `(content, saved, run)` revision clock (`mark_ran_clean` never clears `is_unsaved`), 12-bit minimal-fiber undo codec, workspace-clipped cursor dirty rects (`y0 >= 36`, `<= 192 px`), total `step_op` refusal immutability, and exact text+cursor undo invertibility proofs for insert/backspace/newline. |
| `verified/sys_theorem_v2.rs` (`16`) | **Abstract model proof + boot check** | Proves inductive invariant preservation and hostile-op rejection over `WorkstationPosture`. `verify_prod_sys_theorem_v2` populates the posture from measured boot-time observations plus a scripted abstract trace; live interactive session transitions are governed separately by `session_v2` and `app_edit_v1`. |
| `kernel/core/src/` & `kernel/prod_core/src/` (`#![forbid(unsafe_code)]`) | **Safe Rust (unverified logic)** | Zero `unsafe`, zero `asm!`, zero floats, zero `std`. Includes unverified Ring-0 workstation UI, 2-level AEAD tag-chained CoW vault orchestration (`vault_fs_v2.rs`), and unverified Ring-3 demo compiler (`r3_jit_v2.rs`). |
| `kernel/hal/src/` (`420` asm lines) & UEFI entry crates | **Unverified TCB (`unsafe` + `asm!`)** | All hardware writes: paging, KPTI `.kpti` trampolines, CR3 switches, LAPIC preemption timer, XSAVE/VERW, Intel VT-d MMIO, PCIe quarantine, NVMe queue/doorbell I/O (with phase-bit tracking and session-bound `LbaWall` + `nsid = 1`), PS/2 HID, TPM2 CRB MMIO, and secret vault scrubbing. |
| `build/src/` (Gates 1–8, Gate 2b, 34 Z3/fingerprint checks, 26 QMP oracles) | **Unverified verification tooling (TCB)** | Gate 1 locks 329 sysroot + 114 QEMU DLL hashes. Gate 2 runs a Rust lexical scanner (28 plants). Gate 2b runs 116 scoped mutation canaries + 4 OS-crate mutants + cross-crate `assert(false)`. Post-link binary checks split into **15 CFG symbolic-execution Z3 checks** and **19 linear disassembly binary fingerprints** (not seL4 graph refinement). QMP + TCG oracles inspect live QEMU registers, VT-d tables, page walks, and disk forensics. |
| Toolchain, Firmware & Silicon | **Trusted** | `rustc`/LLVM (`1.99.1`), Verus (`0.2026.11.02.8bf68ee`), Z3 (`4.16.0`), `vstd`, UEFI/OVMF, SMM, and CPU microcode. |

## 3. Authentication, Vault Cryptography & Hardware Caveats

1. **Login vs. Vault Key Derivation:**
   - Passphrase login checks against one compiled domain-separated 4,096-round salted SHA-256 digest (`PROD_EXPECTED_AUTH_DIGEST` in `kernel/prod_core/src/boot.rs`; multi-user provisioning is not implemented).
   - After login succeeds and **before** `SecretLease::scrub_now()`, `hal_derive_vault_key_argon2id` derives the 32-byte Vault Master Key directly from the **typed passphrase** in `SECRET_VAULT` plus a per-vault 16-byte `SLT2` salt stored in `SB_A`/`SB_B` using verified `argon2id_mem` (`m = 32 KiB, t = 3, p = 4` in static `.bss`). `PROD_EXPECTED_AUTH_DIGEST` is never used as key material. Gate 5c verifies post-link that `hal_derive_vault_key_argon2id`, `hal_verify_passphrase_ct`, `scrub_prod_editor_and_jit`, `SessionCtx::clear_cmd_buf`, and `JitScratch::scrub_zero` retain live `hal_explicit_zero` / `hal_scrub_stack_below` calls against LLVM dead-store elimination.
   - **Remaining vault limitations:** the in-kernel Argon2id derivation uses `32 KiB` memory (RFC 9106 §5.3 parameter set) rather than the `64 MiB` production parameter set (awaiting a dynamic 64 MiB physical slab allocator); superblock rollback protection across cold reboots still depends on a provisioned TPM NV monotonic counter (`tpm_nv_counter = 0` today), though mid-session rollback and partial-save nonce reuse are blocked by in-memory monotonic floors and fail-closed `SbReadState::IoOrCorrupt` checks.

2. **TPM 2.0 Anti-Evil-Maid Status (Stubbed Unseal):**
   - `kernel/hal/src/tpm2.rs` performs live hardware `GetCapability` and `PCR_Read` over UC-mapped CRB MMIO when ACPI TPM2 is present, but no persistent NV/seal handle is provisioned yet. `unseal_rc` stays non-zero (`0xFFFF_FFFF`), so `aem_verified` is always honestly `false`.

3. **Bare-Metal NVMe Write Fence & Hardware Evidence Gap:**
   - NVMe writes are blocked whenever `CPUID` reports `!is_hypervisor` (`kernel/hal/src/types.rs`) and re-audited against the session-bound `LbaWall` and `nsid = 1` (`kernel/hal/src/nvme.rs`).
   - Only **Cut 8 (Dec 8, verify foundation)** has been booted and verified on real silicon (MSI Stealth 16 `i7-13620H`). All Phases 2–15B workstation features are QEMU QMP + TCG verified only until a fresh bare-metal USB boot is captured.

4. **Known Architectural Limits Still Open:**
   - **No top-level kernel refinement proof** connecting `verified/*.rs` to `kernel/hal/src/` machine code.
   - **Dynamic leaf page-table pools remain `S_RW` in Kernel CR3** (`PT_POOL`, `DOM1_PT`, `DOM2_PT`, `V1_PT`, `PROD_DOMAIN_PTS`) so live swaps can update PTEs without disabling `CR0.WP`, while upper Kernel CR3 tables, VT-d tables, GDT/IDT, and clean XSAVE page are sealed `S_RO`.
   - **iGPU ACPI RMRR mapped `R|W`** on bare-metal Intel UHD (`DRHD#0`, `{00:02.0}`) per Intel hardware requirements for stolen VRAM, while GOP framebuffer is `R|O` and all other devices/RAM are `P=0`.
   - **Single CPU core only**, Windows x86-64 build host only (`.gitattributes` pins `tools/*.lock.json` to CRLF for hash reproducibility).
