# CreateOS v0.1.0 — Fixed Quality & Proof Release Bar

**Policy:** Fixed Quality & Proof Bar, Variable Time. **Zero calendar dates.** CreateOS `v0.1.0` ships only when every requirement below is formally proved in Verus, mechanically gated with zero trust escapes, adversarially audited at hard boundaries, and measured on both QEMU and real MSI Stealth 16 (i7-13620H) silicon.

---

## Pillar 1 — Making (`M-Bar`: Offline Build, Proof & Release Engine)

1. **Pure Rust + Verus Build Engine (`build/`, zero Python):** Replaces `tools/build.py` and `tools/m0_gate.py` with zero coverage loss (`R12`), compiled by locked `rustc 1.99.1` and verified by locked `verus-host`.
2. **Proved Flat ECS Build Graph & Read-Bound:** Integer-indexed `FileId`/`JobId` tables + reverse `file -> [jobs]` buckets with Verus-proved opaque `Reader<'a>` (`final(jobs).seen() == old(jobs).seen() + buckets[file]@`), acyclic single-producer DAG, transitive reuse soundness, and early-cutoff (`out_same`).
3. **Proved `O(1)` Release `Gate` & Cost Gate:** Verus-proved `Gate` (`blocking == recount(slots@)`) over `source` and `image` checklists with `(Key, generation, slot, attempt)` `Ticket`s binding publication to exact `BOOTX64.EFI` bytes, plus overflow-safe `card x costs * margin` cost gate.
4. **Hardened Runner Trust & Scaling Controls:**
   - Gate 1: SHA-256 verification of every locked tool (`rustc`, `rust-lld`, `llvm-objdump`, `verus-core`, `verus-host`, `z3`, `vstd.vir`, QEMU, OVMF).
   - Gate 2–8: Recursive trust/escape/float/asm-ratchet scan; content-hashed `.vir`/`.rlib` proof cache with exact verified counts; anti-vacuity `assert(false)` plant; hardened Gate 5 (SIMD/FP/x87/`*64`/memory-only x87); Gate 5b (privileged-opcode census & `.kpti <= 4,096 B`); Gate 6 (`.pdata`/`.xdata` stack ceiling `<= 4,096 B` + `__CxxFrameHandler3` stripped); Gate 8 (zero `requires` on `pub` exec fns in `verified/`, private fields on `type_invariant` structs).
   - Compiler `.d` depfile enforcement (`R3`): any undeclared read or unexpected write fails the job and blocks caching.
   - Scoped per-job keys (canonical all-output hashing, atomic temp+rename cache commits, hard per-job timeout + clean child kill, zero raw env-var dumps).
   - Automated `N` vs `10N` count gate (`N = 10, 100, 1000`) + failing planted-fault controls for every rule.

---

## Pillar 2 — Running (`R-Bar`: Online Verified Security-First Real-Time OS)

1. **Sealed Kernel & Uniform Ring-3 KPTI Isolation:**
   - Every admitted block runs in Ring 3 (`CPL=3`, `IF=1`, `IOPL=0`, `RFLAGS=0x202`) inside its own minimal `PML4_DOM[d]` mapping ONLY its manifest frames + 7 supervisor pages (28 KB: `.kidt`, `.kgdt` + TSS + `KptiConstants`, `.kpti <= 4,096 B`, `.kstk`, `IST1..3`). Kernel runs `IF=0`.
   - Zero syscalls (`EFER.SCE=0`, `IA32_SYSENTER_CS=0`, all 256 IDT gates `DPL=0`, `lldt 0`, `TSS.IOMAP_BASE=104`); clean completion via **Exit-by-Fault** (`EXIT_VA = 0x0000_0080_0000_0000`, `#PF vec=14, err=0x14, rip==cr2==EXIT_VA`).
   - All P0/P1 mitigations active: `cld; clac` first 2 instructions of every Ring-0 entry, `verw` MDS/L1TF buffer clear on Ring-3 return, RO GDT/TSS/IDT with `USER_DS=0x2B` / `USER_CS=0x33` / TSS `0x18`, kernel-view NX on user code, static `PT_POOL` + `RegionList` refining `ft: Seq<FrameType>`.
2. **Proved 39-bit Intel VT-d & Interrupt Remapping:**
   - Fail-closed DMA remapping (empty/minimal domain tables, zero unauthorized DMA), Interrupt Remapping Table (`IRTE`) locking xAPIC delivery, verified on both QEMU `intel-iommu` and MSI Stealth 16 silicon.
3. **Deterministic Hardware Isolation & Overrun Containment:**
   - AVX2 user execution with `MXCSR = 0x9FC0` (`FTZ=1, DAZ=1`, all FP exceptions masked) + single-`XRSTOR` clean-image scrub between domains (zero FPU/SIMD cross-domain leakage).
   - **Reset-on-any-overrun:** Any non-`Finished` exit (including 1st/SMI overrun) marks the domain's RW columns `torn = true`; only its declared reset block may run next beat. `MSR_SMI_COUNT` (`0x34`) blame filter separates machine SMIs from block faults.
   - Rate-agnostic rational beats (`Rate::new(num, den, tsc_hz)` running-remainder stepping, zero `u128` division, exact across 60 Hz / 48 kHz / arbitrary rational rates).
4. **Proved Block Admission (`verified/validator.rs`):**
   - Verus-proved `T1`–`T12` safety, memory bounds, work limits, CFI, and termination for arbitrary compiled user blocks.
5. **Flat-Cost Hostile Proof Wall & Bare-Metal Demo:**
   - 20+ hostile Ring-3 blocks (kernel read/write, privileged opcodes, syscall/sysenter, W^X, cross-domain read/write, infinite loop, FPU/SIMD leak, torn-state replay, etc.) trapped in **ONE single QEMU boot** of untouched shipped `BOOTX64.EFI`.
   - Live hot-swap & bare-metal showcase on MSI Stealth 16 with honest telemetry and clean reboot.
6. **Adversarial Audits & Honest Claims:**
   - Fable 5.2 adversarial audits passed at hard boundaries (Build Engine / KPTI Trampoline / VT-d + IR / AVX2 `XRSTOR` / `validator.rs`) with all P0/P1 findings closed.
   - `SECURITY-MODEL.md` documenting exact TCB, proved guarantees, hardware assumptions, and honest out-of-scope boundaries (~1% speculation budget, single-core xAPIC, GOP framebuffer deadline vs. display vsync).