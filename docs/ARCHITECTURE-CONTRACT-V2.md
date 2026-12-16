# CreateOS Microkernel v2 — Architecture-Independent Proof Foundation & Hardware Abstraction Contract

- **Status:** Phase 0 Founding Specification (Microkernel v2)
- **Baseline:** `F:/CreateOS` (`52` frozen Verus crates, `3,961` verified obligations, `0` `assume`/`admit`/`external_body`)
- **Inspiration:** `seL4/l4v/docs/arch-split.md` (separating generic mathematical proofs from independently dischargeable CPU-specific obligations).

---

## 1. Two-Layer Proof Organization (Architecture-Independent From Inception)

Every new Microkernel v2 verification crate MUST separate **Layer A (CPU-independent mathematics)** from **Layer B (hardware-specific contract discharges)**:

```mermaid
flowchart TD
    A["Layer A: Architecture-Independent Mathematics\n(0 x86-64 / ARM64 / RISC-V types)"]
    B["Security Policy (PAS)"]
    C["Authority Confinement\n(incl. AI Agents)"]
    D["ADT_IF Nonleakage"]
    E["Temporal Beat Budgets"]
    F["Layer B: Explicit Hardware Abstraction Contract (ArchContract)\nH1..H6 Independently Dischargeable Obligations"]
    G["Intel x86-64 Discharge\n(KPTI, 4-lvl CR3, VT-d, int 0x80, PAT1=WC)"]
    H["Future ARM64 Discharge\n(TTBR0/1, SMMU, SVC)"]
    I["Future RISC-V 64 Discharge\n(Sv48/Sv39, IOPMP, ECALL)"]

    A --> B
    A --> C
    A --> D
    A --> E
    B --> F
    C --> F
    D --> F
    E --> F
    F --> G
    F --> H
    F --> I
```

### Layer A — Architecture-Independent Mathematics (`verified/nuc_*_v2.rs`)
Zero CPU registers, page-table bit encodings, MSR numbers, or PCI/ACPI formats may enter Layer A. Layer A proves the connected inductive top-level theorem over abstract `KernelState`, `CreateOsPolicy` (`PAS`), and `KernelStep`:
$$I(S_0, P) \quad\land\quad \forall S, \text{act}, S':\;\big(I(S, P) \land \text{KernelStep}(S, \text{act}, S')\big) \implies I(S', P)$$
yielding:
1. **Functional Correctness** of the `8`-syscall microkernel state machine (`Init0` + `8` total Gate-8 syscalls).
2. **Integrity** ($\forall x \notin W_A,\; S'(x) = S(x)$ across memory objects, capabilities, surfaces, storage walls, and IPC mailboxes).
3. **Authority Confinement** ($Authority_{t+1}(A) \subseteq Authority_t(A) \cup AuthorizedGrants_t(A)$ — explicitly confining AI Agents to layout metadata only).
4. **Architectural Confidentiality** (`ADT_IF` `Nonleakage_init` across partitioned state and explicit `PSched` scheduler partition).
5. **Temporal Budget Feasibility** ($\sum b_i \le B$, non-blocking IPC, and `Withheld` fault isolation).

### Layer B — Explicit Hardware Abstraction Contract (`ArchContract`, Obligations `H1`–`H6`)
Any concrete CPU/platform backend (`Intel x86-64` today; `ARM64` or `RISC-V 64` later) MUST independently discharge every obligation below via explicit typed, non-`Copy` hardware receipts (never boolean literals!):

| ID | Contract Obligation | Intel x86-64 Discharge (`createos-prod.efi`) | Verification Evidence |
|---|---|---|---|
| **`H1`** | **VSpace Isolation & `W^X`** — No domain accesses ungranted frames or writable+executable memory; kernel/device tables immutable once sealed. | 4-level `CR3` (`PML4..PT`), `CR0.WP=1`, `EFER.NXE=1`, `SMEP/SMAP/UMIP`, `N=16` KPTI `DomainPtSet`, `S_RO` upper KPT + GDT/IDT/XSAVE. | Verus `ptable.rs`, `cap_pt.rs`, `nuc_vspace_v2.rs`, Gate `5c` `0 W+X`, Host QMP CR3 walk. |
| **`H2`** | **Privilege & Register-State Boundary** — Traps enter a single audited gate, restore safe kernel context, and scrub GPR + FPU/SIMD state between domains. | `.kpti` (`<= 4,096 B`), `int 0x80` -> `iretq`, `STAR/LSTAR/CSTAR/FMASK = 0`, `0` `syscall`/`sysret`/`swapgs`, `kpti_isr_common` GPR scrub, eager `xsave64`/`xrstor64` (`RFBM=0x7`), `0` Ring-0 SIMD. | Verus `boot_guards.rs`, `validator.rs`, Gate `5`, Gate `5b`, Gate `6`, Host QMP/TCG fault suite. |
| **`H3`** | **DMA & Device Isolation** — Untrusted peripherals cannot read/write unauthorized RAM; storage writes cannot cross partition walls. | Intel VT-d `DRHD#0` (`iGPU` RO FB + RMRR) & `DRHD#1` (deny-all / asymmetric `TxOutSlab` `R=1,W=0` + `RxInSlabs` `R=0,W=1`), 256-bus PCIe BME/MSI/MSI-X seal, `DMAR`/`ECAM` unmapped, `0xFED4_0000..0xFED4_5000` `UC`, GPT `LBA` wall. | Verus `vtd.rs`, `vtd_nvme.rs`, `lba_wall.rs`, `vtd_nvme_rw.rs`, Host QMP VT-d + 2-disk/1-disk anti-brick oracles. |
| **`H4`** | **Synchronous Revocation & Secret-Wipe Barrier** — Revoking a domain/membrane synchronously removes translations, flushes TLBs/caches, wipes secret cells/stack/display, and drains input before re-grant. | Non-`Copy` typed `R1–R6` barrier receipts (`PTE P=0` + `CR3` TLB reload + `hal_explicit_zero` + `clflush_range` + `hal_scrub_stack_below` + `IBPB`/`VERW` + full-stride FB overwrite + HID drain). | Verus `nuc_policy_v2.rs`, Gate `5c v2`, Z3 `Micro-asmrefine` on `ct_eq_32`/`ct_eq_16`/`hal_scrub_stack_below`. |
| **`H5`** | **Monotonic Timer & Preemption Metering** — Bounded beat intervals and preemption cannot be forged or starved by Ring-3 domains. | Calibrated `TSC-Deadline` / LAPIC timer (`boot_guards::MonotonicClock`), masked legacy 8259/IOAPIC, `Withheld` fault accounting. | Verus `boot_guards.rs`, `sched.rs`, `sys_gov.rs`, Host TCG timer-preempt oracle. |
| **`H6`** | **Trusted Path HID & Display Gate** — Physical SAS (`Super+Shift+Esc`), `Super+L`, and authentication input cannot be spoofed or intercepted by Ring-3 domains. | Ring-0 `DisplayGate` (`~400` SLOC Verus) owning physical PS/2 + `36 px` `TrustedBar` + `R1–R6` lock; Ring-3 `DisplayServer` (`y >= 36`) + zero-pixel-read `WM`/`AI Clerk`. | Verus `shadow_fb.rs`, `ui_view_proj.rs`, `kbd_ps2.rs`, `aux_ps2.rs`, `Mode::Session` QEMU visual oracle. |

---

## 2. Strict Three-Way Assurance Separation (Mandatory Across All Claims)

CreateOS NEVER collapses distinct assurance domains into a single vague "mathematically secure" claim. Every theorem, gate, and report MUST classify what it proves into exactly one of these three categories:

1. **Architectural Security (Proved Over Abstract + Concrete Software State):**
   - Memory spatial isolation, `W^X`, capability monotonicity, AI-agent authority confinement, software `ADT_IF` nonleakage, VT-d DMA address restrictions, GPT LBA disjointness, constant-time branchless crypto primitives, and anti-DSE zeroing retention.
   - *Evidence:* Escape-free Verus proofs (`0` `assume`), Gate `2`/`5`/`5b`/`5c`/`6`/`8`, scoped Z3 `Micro-asmrefine`, and independent Host QMP/TCG/NVMe fault oracles.
2. **Temporal Guarantees (Proved Under Explicit Execution-Budget & Timer Models):**
   - Beat budget feasibility ($\sum b_i \le B$), bounded non-blocking IPC, deterministic Ring-3 `blang` fuel bounds, `Withheld` fault isolation, and bounded `Super+L` preemption/lock responsiveness.
   - *Evidence:* Verus `sched.rs`/`sys_gov.rs`/`nuc_ipc_sched_v2.rs` proofs + bare-metal latency telemetry (`RDTSC`/`SMI` measurements).
3. **Physical & Microarchitectural Hardware Assumptions (Explicit TCB Boundary & Best-Effort Silicon Mitigation):**
   - Correctness of Intel x86-64 ISA execution, UEFI firmware pre-`ExitBootServices`, Intel BIOS/SMM/CSME, physical DRAM integrity, and microarchitectural timing/speculative side channels.
   - *Honest Boundary:* Architectural noninterference does **NOT** constitute a proof over physical timing channels or closed CPU microarchitecture. CreateOS mitigates evaluated x86-64 microarchitectural channels aggressively (`KPTI`, `IBPB`, `VERW`, `STIBP`/`SSBD`/`RRSBA_DIS_S`/`BHI_DIS_S`, eager `XSAVE` wipe, `CLFLUSH`, branchless Gate `5c`, `IA32_SMI_COUNT` warning) while keeping hardware trust assumptions explicitly enumerated and audited.

---

## 3. Binary Separation & Zero-Drift Rule (Phase 0 Enforced)

| Binary | Output Path | Purpose | Hard Enforced Boundaries |
|---|---|---|---|
| **Verification Harness (`createos-verify.efi`)** | `out/esp/EFI/BOOT/BOOTX64.EFI` | Frozen legacy regression harness exercising `Mode::Verify` (`DOM1/DOM2/V1/V1L`, `21/21` Host QMP/TCG/NVMe/Console/Blang oracles). | `0`-byte diff on all `52` frozen Verus crates; `HAL asm <= 305`; `21/21` QMP oracles PASS. |
| **Production Microkernel (`createos-prod.efi`)** | `out/esp-prod/EFI/BOOT/BOOTX64.EFI` | Thin verified Microkernel v2 Nucleus (`kernel_prod_core` `#![forbid(unsafe_code)]` + shared `libkernel_hal.rlib`). | Links the **exact same compiled `libkernel_hal.rlib`** (`0` `#[cfg(feature="verify")]`); `check_prod_map_zero_bloat` (`.text <= 250 KiB`, `0` `studio*`/`console*`/`blang_v3_front`/`beat_v1*`/`DOM1_PT`/`V1L_PT`/`selftest` symbols); passes Gates `5`/`5b`/`5c`/`6` + `check_no_imports` + independent QMP Host Oracle bound to `prod_gate` SHA-256! |
