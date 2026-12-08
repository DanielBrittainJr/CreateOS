# CreateOS v2 Security Model & TCB

This document defines what CreateOS v2 **actually proves today**, what remains **unverified trusted computing base (TCB)**, what threats are in scope, and what gaps are explicitly open at Milestone 1.

## 1. Design Thesis: Dual Isolation (Hardware + Machine-Code Validation)

Most isolated kernels pick one primary wall:
- **seL4 / Atmosphere:** Hardware MMU + capabilities + formally verified kernel implementation (no static verifier over user machine code).
- **Singularity:** Language/compiler verification (Sing#/MSIL/Bartok) in a single address space (no hardware MMU wall).
- **Linux:** Commodity monolithic kernel with retrofitted hardware mitigations (`KPTI`/`SMEP`/`SMAP`/`IOMMU`) and an unverified eBPF verifier + JIT.

CreateOS v2's prototype explores requiring **both walls simultaneously** for admitted user compute blocks:
1. **Hardware wall (Ring-3 KPTI):** User blocks run in CPL=3 on a per-domain CR3 (`SMEP`, `SMAP`, `UMIP`, W^X, zero syscalls `EFER.SCE=0`/`SYSENTER_CS=0`, `TSS.IOMAP_BASE=104`, `VERW` on Ring-3 return, single-`xrstor64` clean XSAVE/AVX2 scrub on entry).
2. **Static machine-code wall (`verified/validator.rs`):** Before staging, user machine-code bytes (not IR, not compiler output trusted on faith — closer to NaCl / RockSalt) must pass a Verus-proved deterministic x86-64 + 2-byte VEX (`0xC5`) decoder requiring allowlisted deterministic instructions, valid instruction-boundary `rel8` targets, `ud2` (`0x0F 0x0B`) as the sole terminator at the final 2 bytes, and an atomic `LiveSwapSlot` whose refusal leaves active state unchanged.

A flaw in the validator alone does not breach Ring-0 memory; a flaw in a single page-table policy alone does not admit arbitrary privileged/indirect instructions. **However, today this dual wall sits on top of unverified kernel glue (`kernel/src/main.rs`), which is the single biggest gap separating CreateOS v2 from seL4 or Atmosphere.**

## 2. Proved vs. Unverified TCB Table

| Component | Status | Exact Scope & Caveat |
|---|---|---|
| `verified/validator.rs` | **Verus-proved** | `validate_block` returns `Ok` iff bytes decode under `spec_decode_one_insn` into `<= max_insns` allowlisted ops ending in `0F 0B` with every `rel8` landing on a decoded boundary; `LiveSwapSlot::try_admit_and_swap` leaves state unchanged on `Err`; `audit_clean_xsave_image` is exact `<==>` over all 832 bytes; `compute_xcr0_avx2` returns `7`. **Unproved:** faithfulness of `spec_decode_one_insn` to real Intel x86-64 hardware decode (no formal ISA model; relies on manual review) and dynamic termination (enforced by LAPIC preemption timer, not static instruction count). |
| `verified/vtd.rs` | **Verus-proved** | Legacy deny-all root entry, empty IRTE, `RTADDR`, `CCMD`, `IOTLB`, `IQA`, `IRTA`, `GCMD` (never sets one-shot or `CFI`), and `GSTS` audit predicates. **Unproved:** register write/wait sequencing in `kernel/src/main.rs` and ACPI DMAR parsing. |
| `verified/cap_pt.rs` & `ptable.rs` | **Verus-proved** | Single-PTE encoding/audit (`audit_pte_for_view`), W^X (`lemma_global_wx` per view), non-exec MMIO/GOP, disjoint domain-column ownership. **Unproved:** `kernel/src/main.rs` only samples key VAs rather than sweeping all `512^4` reachable entries, intermediate link entries are unaudited, and page-table frames remain in writable `.bss` outside the model. |
| `verified/boot_guards.rs` & `slots.rs` | **Verus-proved** | Boot control-register masks, `classify_exit` / `classify_exit_ud2` (`CPL != 3 <==> KernelBugHalt`), `DomainColState` torn-column invariants, rational `Rate` stepping, `SlotTable` bounds. |
| `build/verified/*.rs` | **Verus-proved** | Flat ECS reverse-bucket DAG soundness, `O(1)` `ReleaseGate` ticket/image binding, overflow-safe `CostGate`. **Unproved:** `build/src/main.rs` decides the boolean passed to `report(ticket, passed)` and hashes the EFI. |
| `kernel/src/main.rs` (~4.6k LOC, 267 asm lines) | **UNVERIFIED TCB** | All hardware writes: page-table mutation, `CR3` switches, `.kpti` assembly, `xrstor64`/`verw`, VT-d MMIO sequencing, ACPI/DMAR/PCIe parsing, `stage_dom1_code_sealed`, and reboot. |
| `build/src/gates.rs` (Gates 1, 2, 5, 5b, 6, 7, 8) | **UNVERIFIED TCB** | Textual source/disassembly/link-map scanners (`llvm-objdump` linear sweep, `.pdata` bounds, `__CxxFrameHandler3` map check). These are regression lints, **not** seL4-style binary translation validation. Gate 1 hashes locked launcher/tool binaries (`rustc.exe`, `verus.exe`, `z3.exe`, etc.) rather than every transitive DLL or `core` `.rlib`; using a local lockfile override (`tools.lock.local.json`) prints the resolved lock path and SHA-256 in the build log so custom tool pins are never silent. |
| Toolchain, Firmware & Silicon | **TRUSTED** | `rustc`/LLVM, Verus/Z3, `vstd`, UEFI/OVMF, SMM, CPU microcode, and firmware-owned `DRHD#0` VT-d tables on bare metal. |

## 3. Explicit Known Limitations & Accepted Risks (Milestone 1)

1. **iGPU `DRHD#0` Firmware Tables on Bare Metal (Open / Accepted for M1):** On the target MSI Stealth 16 laptop, `DRHD#0` (`0xFED90000`, verified in ACPI DMAR to have single-endpoint device scope `{00:02.0}`) keeps firmware-owned VT-d translation tables with `TES=1` so the UEFI GOP framebuffer scanout stays alive. Those firmware tables are **not** audited or owned by the kernel. Kernel deny-all (`P=0` all 256 buses) applies to `DRHD#1` (`INCLUDE_PCI_ALL`), and the kernel halts if `igpu_bios_te > 1` or `deny_all_mask == 0`. Closing this requires kernel-owned verified context + 3-level SLPT encoders for `00:02.0`.
2. **Legacy Beat Path vs. Validator Path:** `validate_block` (`ud2`-only exit) and `LiveSwapSlot` currently gate the Slice 6 live-swap path (with post-seal in-memory re-validation of the sealed `U_RX` page). The earlier 60 Hz and 144 Hz beat loops still execute a hardcoded 34-byte `ret`-terminated constant block via the legacy guard-VA `#PF` path.
3. **Speculation / Side-Channel Mitigations Incomplete:** Uniform KPTI and `VERW` (`0x10` data descriptor) are enforced on Ring-3 return, but `IA32_SPEC_CTRL` (`IBRS`/`RRSBA_DIS_S`/`BHI_DIS_S`), cross-domain `IBPB`, and Gracemont E-core RFDS mitigations are not yet implemented.
4. **No Top-Level Kernel Refinement Theorem Yet:** Unlike seL4 or Atmosphere, CreateOS v2 has no end-to-end refinement proof connecting `verified/*.rs` to the running machine state of `kernel/src/main.rs`. Closing that gap is the primary engineering challenge after Milestone 1.
5. **QEMU TCG vs. Bare-Metal Coverage:** Automated CI/local verification runs under QEMU TCG (`MD_CLEAR=0`, no TSC-deadline, 1 DRHD), which never exercises the bare-metal `DRHD#0` preservation branch or firmware QI/IR teardown branch.
