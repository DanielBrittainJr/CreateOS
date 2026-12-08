# CreateOS v2 — Locked Architectural Decisions

**Updated:** 2026-12-08 (Security-First v2 & Making Foundation Pivot — Rex + Neon + Fable 5.2 Pass #1/#2)

1. **Repository & Archive:**
   - Active repo: `F:\creation-os-v2` (`F:\creation-os` and `F:\creation-os-trials` remain read-only references).
   - Pre-pivot Ring-0 M3a laptop-bootable prototype permanently preserved at git tag `archive/v2-ring0-prototype` (`44be7dc`).
2. **Release Process (Fixed Bar, Zero Calendar Dates):**
   - Dec 21 deadline permanently dropped. Work proceeds in **Release-Gated Slices** anchored to `RELEASE-BAR.md` (`SLICE.md` holds 3–5 active checks; `git log` is history; Fable 5.2 adversarial audits at hard boundaries).
   - **Execution Order:** **Order A** — Making Foundation first (Slice 1), then M1b + Ring-3 silicon spike (Slice 2) run through the proved build engine.
3. **Pillar 1 — Making (`build/`, Pure Rust + Verus, Zero Python):**
   - Single authoritative Rust + Verus build & release engine (`build/`) compiled with locked `rustc 1.99.1` and verified with locked `verus-host`.
   - Flat ECS reverse-index graph with Verus-proved `Reader<'a>` read-bound, acyclic DAG + early cutoff, Verus-proved `O(1)` release `Gate` with `(Key, generation, slot, attempt)` `Ticket`s, and overflow-safe cost gate.
   - Enforces compiler `.d` depfiles (`R3`), scoped per-job keys with canonical all-output hashing, atomic temp+rename cache commits, hard timeouts + clean child kills, M0 Gates 1–8 (including hardened Gate 5, Gate 5b privileged-opcode census, and Gate 8 total `pub` exec API), `N` vs `10N` count gates, and failing planted-fault controls.
4. **Pillar 2 — Uniform Ring-3 KPTI Isolation (Amends Prior Ring-0 Policy):**
   - Every admitted block runs in **Ring 3 (`CPL=3`, `IF=1`, `IOPL=0`, `RFLAGS=0x202`)** inside its own `PML4_DOM[d]` mapping ONLY its manifest frames + 7 supervisor pages (28 KB: `.kidt`, `.kgdt` + TSS + `KptiConstants`, `.kpti <= 4,096 B`, `.kstk`, `IST1..3`). Kernel runs `IF=0`.
   - **Zero Syscalls — Exit-by-Fault:** `EFER.SCE=0`, `IA32_SYSENTER_CS=0`, all 256 IDT gates `DPL=0`, `lldt 0`, `TSS.IOMAP_BASE=104`. Normal block completion returns to `EXIT_VA = 0x0000_0080_0000_0000`, trapping `#PF` (`vec=14, err=0x14, rip==cr2==EXIT_VA`) -> `Finished`. (`INT 0x80` fallback only if silicon spike exposes a hardware quirk.)
   - **P0/P1 Trampoline & Descriptor Hardening:** `cld; clac` mandatory first 2 instructions of every Ring-0 entry; `verw word ptr [rip + KPTI_VERW_SEL]` (`0x10`) before Ring-3 return; GDT layout `USER_DS=0x2B` (slot 5), `USER_CS=0x33` (slot 6), 16-byte TSS at `0x18` (slots 3–4), two-step boot GDT sealing with alias slots `>= 7` zeroed; no EOI inside Ring-3 exit asm (Rust sends EOI while `IF=0`); xAPIC-only to start (refuse boot if x2APIC enabled); kernel-view NX on `U_RX` user code; static `PT_POOL` + `RegionList` refining `ft: Seq<FrameType>`.
5. **Overrun, Torn State & Rate-Agnostic Timing:**
   - **Reset-on-any-overrun:** Any non-`Finished` exit (including 1st overrun or SMI-triggered overrun) marks the domain's RW columns `torn = true`; only its declared reset block may run next beat. `beat` starts at `1`, `valid_beat` starts at `0`, `PrevBeat` feedback edges supported.
   - `MSR_SMI_COUNT` (`0x34`) blame filter tags `smi_delta > 0` as machine-induced (never penalizes block health); 3 consecutive non-SMI overruns permanently Quarantine the block.
   - **Rate-agnostic rational beats:** `Rate::new(num, den, tsc_hz) -> Result<Rate, RateErr>` running-remainder stepping (zero `u128` division, exact across 60 Hz, 48 kHz, and arbitrary rational rates).
   - Display timing stated honestly as *"pixels written to GOP framebuffer before deadline"* until a dedicated display/vsync driver exists.
6. **SIMD/FP & Speculation Budget:**
   - Early integer-only milestone disables SSE/x87 in hardware (`CR0.EM=1, TS=1, CR4.OSFXSR=0, OSXSAVE=0`); full `v0.1.0` enables AVX2 for user blocks with `MXCSR = 0x9FC0` (`FTZ=1, DAZ=1`, all FP exceptions masked) + single-`XRSTOR` clean-image scrub between domains.
   - Speculation mitigations (KPTI + `verw` + RSB/IBPB boundaries) targeted within ~1% beat budget; documented honestly in `SECURITY-MODEL.md`.
7. **Block Validator (`verified/validator.rs`) & Flat-Cost Hostile Testing:**
   - Verus-proved `T1`–`T12` safety, memory bounds, work limits, CFI, and termination for arbitrary compiled user blocks.
   - 20+ hostile Ring-3 blocks execute in ONE single QEMU boot of untouched shipped `BOOTX64.EFI` (zero per-fault kernel recompiles).
8. **Hardware Truth (`M1` Baseline):**
   - MSI Stealth 16 Studio A13VG (Intel i7-13620H, `2,918,400,000 Hz` crystal TSC) measurements in `docs/LAPTOP-HARDWARE-REPORT.md`. M1b extends probe with VT-d `DMAR`/CAP/ECAP, SMEP/SMAP, PCID, XSAVE, and `MD_CLEAR` checks.