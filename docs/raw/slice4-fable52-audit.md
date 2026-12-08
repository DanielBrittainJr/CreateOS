# Slice 4 LLM-Assisted Adversarial Review Archive

> **Archive note:** This is an archived LLM-assisted static review of Slice 4 code excerpts (run without executing Verus or QEMU). Verdict at the time of review was **CONDITIONAL PASS**. Core trap/timer/EOI/GDT/gate findings (`H1`, `H2`, `H3`, `H6`, `H7`, `H8`, `M1`–`M8`) were remediated in Slice 4; `H4` (speculation controls / E-core RFDS) and `H5` (`cap_pt` full `512^4` sweep / RO page tables) remain open limitations documented in [`SECURITY-MODEL.md`](../../SECURITY-MODEL.md).

---

# CreateOS v2 Slice 4 audit: CONDITIONAL PASS

**Scope.** This is a read-only audit of the lines you pasted; I ran nothing. I did not see main.rs 700–1450 and 2750–2900, boot_guards.rs below 900 (including `compute_t8_control_regs`, `encode_idt_interrupt_gate`, `gdt_uefi_cs_alias_slot`), or `split_range_to_4k`. Items that depend on those are marked "verify".

## 1. CRITICAL

None found in the visible code. I traced every Ring-3 entry and exit path and found no Ring-3 → Ring-0 escape.

- **Frame layout and error-code vectors** (main.rs:443–447, 469–490): offsets match the CPU frame; the error-code list 8, 10–14, 17, 21, 29, 30 is right.
- **Register scrub** (main.rs:399–423): all 16 GPRs and DS/ES/FS/GS are cleared or set to arguments.
- **IRET frame** (main.rs:393–397): constant CS/SS/RFLAGS; there is no return-to-user path with a user-controlled frame.
- **VERW** (main.rs:420): after the CR3 switch, memory-operand form, with only register xors and `iretq` after it.
- **TSS/GDT**: `iomap_base=104` with limit 103 denies all port I/O; Accessed and Busy bits are set before the S_RO seal.

## 2. HIGH

**H1. 144 Hz loop has no preemption timer and no IRR drain (main.rs:3397–3418).**
- No deadline is armed, so a non-terminating block hangs the kernel forever.
- If the beat-15 deadline fires between the #PF exit and the disarm at 3321, vector 64 stays pending in IRR. It is delivered at the first Ring-3 instruction of BEAT144 1, giving a false `FATAL: Ring-3 144 Hz beat failed`.
- The same no-timer problem applies to hostile cases 1–24 (2585) and to the 60 Hz loop in one-shot mode (3303 arms only for `TscDeadline`).
- Fix: before every `kpti_enter_user`, run the drain sequence from 3249–3252 and arm a deadline in both timer modes; disarm and EOI afterwards as H25 does.

**H2. NMI, #MC and #DF from CPL3 are treated as ordinary domain exits (main.rs:454–506).**
- The user path leaves the IST stack with `ret`, not `iretq`. NMIs stay latched off, `MCG_STATUS.MCIP` is never cleared (the next #MC resets the machine), and the event is blamed on the domain as `Ring3FaultQuarantine(2/8/18)`.
- Fix: after `mov cr3, rax` at 464, add `cmp qword ptr [rsp+16], 2 / 8 / 18` and jump to a path that calls `kernel_exception_halt`.

**H3. External interrupts other than vector 64 arriving in Ring 3 are never EOI'd (main.rs:451, 453–506).**
- `isr_unexpected` reports every such vector as 254, and vector 255 from Ring 3 is also treated as a domain fault.
- A stuck ISR bit in a priority class above 4 blocks vector 64, and the wait at 3266–3268 then hangs.
- Fix: generate 224 per-vector stubs for 32..255. In the user path, EOI any vector ≥ 32 other than 255 and classify it as a machine event, not a domain fault.

**H4. No speculation controls are visible.**
- ARCH_CAP 0x88FD6B has IBRS_ALL=1 and RRSBA=1, but I see no write to `IA32_SPEC_CTRL` (0x48) and no IBPB (0x49) between dom1 and dom2 runs.
- RFDS_NO and RFDS_CLEAR are both 0, so VERW does not clear the register file on Gracemont E-cores with this microcode.
- Fix: at T8 (after 2987), set IBRS, plus RRSBA_DIS_S and BHI_DIS_S when CPUID.7.2 enumerates them. Write `PRED_CMD.IBPB` whenever `user_cr3` differs from the previous entry. Assert the BSP is a P-core (CPUID.1A) or require microcode with RFDS_CLEAR.

**H5. cap_pt spec/exec gap (main.rs:2298–2426; cap_pt.rs:93–223).**
- *Sampling, not a sweep.* The domain audit checks 11 positive and 4 negative identity-VA lookups. `lemma_domain_kpti_isolation` therefore says nothing about the other entries of `pml4`, `sup_pts[*]` and `usr_pt[7..]`, or about a secret frame aliased at another VA.
- *Intermediate entries unaudited.* `PTE_SUP_LINK` and `PTE_US_LINK` entries are never checked.
- *Page tables not in the model.* No `FrameType::PageTable` region is registered. The spec says page tables are kernel-RO, but `PML4`, `PD_LOW`, `PT_POOL` and `DOMx_PT` are RW .bss.
- *Kernel view contradicts reality.* The spec makes `UserCode` kernel-RW (cap_pt.rs:105–113), but `BLOCK_CODE_PAGE` is sealed S_RO at 3172. `DOM2_CODE_PAGE` is kernel-W and domain-X, so `lemma_global_wx` holds per view only.
- *Audit is a snapshot.* The kernel CR3 is audited once (1723–1762) and then mutated at 2096, 2112, 2177, 3161, 3176, 3285 and 3346 with no re-audit.
- *Latent write grant.* `owner: 0` is used as "kernel-owned" at 2310 and 2314, so `View::Domain{dom:0}` would get RW.
- Fix:
  - Walk all 512⁴ reachable entries of each domain PML4 and require every present leaf to pass `audit_pte_for_view`, with each PFN appearing at most once.
  - Check link entries exactly.
  - Register page-table frames and map them RO, or drop the claim.
  - Re-audit after the last PTE mutation.
  - Use a reserved owner id ≥ `MAX_DOMAINS` for kernel-owned columns.

**H6. PCI seal fails open (main.rs:2041–2043, 3041–3051).**
- If `ecam_base` is 0 or ≥ 36 GiB the function returns zeroed stats, and the caller still prints `PCI_SEAL: OK` and `ECAM_UNMAPPED: OK`. Bus-mastering stays on and the IOMMU is not enabled.
- The sweep also assumes 256 buses (2046) regardless of the MCFG end bus, so it can read MMIO past the window.
- Fix: `fatal_halt` on bare metal when the ECAM is absent or unmapped or `total_funcs == 0`; bound `bus` by the MCFG range.

**H7. Gate 5b passes when `.kpti` is missing (gates.rs:797–803, 819).**
- `kpti_vsize == None` (section renamed or merged into `.text`) produces no violation.
- Fix: push a banned hit on `None`; also assert at runtime that `__kpti_end - __kpti_start <= 4096` and that `__kpti_start` is page-aligned.

**H8. Inherited CPU state not sealed in the visible code.**
- LDTR: `l0_reload_gdt_and_tss` (main.rs:347–362) never runs `lldt`. Fix: add `xor eax,eax; lldt ax` before `ltr dx`.
- DR7: no clear visible. A firmware-armed breakpoint gives #DB at CPL0 on user CR3, which halts. Fix: write DR7=0x400 and DR6=0xFFFF0FF0.
- STAR/LSTAR/CSTAR/SFMASK: not zeroed beside the SYSENTER seal (3010–3014).
- Verify in T8: CR4.TSD=1, PCE=0, FSGSBASE=0, DE=1, MCE=1.

**H9. Gate 6 bounds a single frame, not call depth (gates.rs:913–1026).**
- The reported maximum is 2664 B, while the IST stacks and `KPTI_ENTRY_STACK` are 4096 B. `kernel_exception_halt` plus the serial helpers run on them (main.rs:562–564).
- `global_asm!` and leaf functions have no .pdata and are invisible to the gate.
- Fix: add a worst-case call-chain check rooted at `kernel_exception_halt` of at most about 3 KiB, or grow the IST stacks to 16 KiB.

## 3. MEDIUM

- **M1. Unconditional `clac` (main.rs:430, 439).** `has_smap` is optional at 2978, and on a CPU without SMAP the stubs take a recursive #UD and triple-fault. Make SMAP a hard boot guard.
- **M2. `kpti_enter_user` assumes IF=0 (main.rs:371–392).** An IRQ after `lea rsp` at 392 would corrupt the frame. Add `cli` at 371.
- **M3. Identity map covers everything in 0–36 GiB as RW 2 MiB leaves (main.rs:1513–1543).** That includes page 0 and all MMIO and reserved holes, so a kernel NULL dereference does not fault. Map only what the UEFI memory map and explicit MMIO require; set page 0 to P=0.
- **M4. `lidt` runs after the GDT is sealed (main.rs:1920–1927 vs 1987).** An NMI in that window uses the UEFI IDT with a dead CS and triple-faults. Load the IDT before zeroing the alias.
- **M5. Alias slot can overwrite a live descriptor (main.rs:1908–1910).** If `alias_idx` is 1–6 it overwrites and then zeroes a real slot. Verify `gdt_uefi_cs_alias_slot` returns `None` below 7, or add `alias_idx >= 7`.
- **M6. Vector 64 is hardcoded in asm (main.rs:449, 523)** while the Rust side uses `VEC_BEAT_TIMER`. Add `const _: () = assert!(VEC_BEAT_TIMER == 64 && VEC_SPURIOUS == 255);`.
- **M7. One-shot mode with a crystal TSC gives `lapic_hz = 0` (main.rs:3091).** The count becomes 1 at 2660 and 3261, so H25 can be preempted before the poison write. Always calibrate `lapic_hz` when not in TSC-deadline mode.
- **M8. Evidence strings are constants.** `colB_ok=1 cpl=3` (3372) is printed even when quarantined. The PASS lines at 3225–3226 are unconditional and say "vec=32". Derive them from `trap.cs & 3`, `b_val` and `tr_pre.vec`.
- **M9. `commit_clean` is called on `CleanExitOverrunSmi` (main.rs:3331–3334)**, against its contract at boot_guards.rs:1249. `DomainColState` is also bookkeeping only; no PTE