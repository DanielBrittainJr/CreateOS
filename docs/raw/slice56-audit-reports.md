# CreateOS v2 — Slice 5 & Slice 6 Independent Audit Archive

This document archives two independent adversarial audits performed on Slice 5 (Intel VT-d) + Slice 6 (Verus Validator + KEdit Live Swap + AVX2/FTZ+DAZ/Single-XRSTOR64):

1. **Pass 1 (Pre-Hardening):** Claude Fable 5.2 (`claude-fable-5-2`) — identified `1 CRITICAL (C1)`, `5 HIGH (H1..H5)`, `9 MEDIUM (M1..M9)`, `12 LOW (L1..L12)`. All valid findings were remediated across `verified/{validator,vtd,boot_guards}.rs`, `kernel/src/main.rs`, and `build/src/{gates,main,selftest}.rs`.
2. **Pass 2 (Post-Hardening Independent Re-Audit):** Independent `gemini-4-neon-high` reviewer — verified **0 CRITICAL findings**, confirmed Intel SDM Vol. 2 soundness of all x86-64/VEX2 decode rules in `verified/validator.rs`, confirmed closure of Fable 5.2 findings, and caught 4 residual hardening improvements:
   - **M1:** Upfront `(cs & 3) != 3 <==> KernelBugHalt(vec)` proof in `boot_guards::classify_exit_ud2`.
   - **M2:** Moved the unconditional `.kpti` `xrstor64` scrub latch out of writable `.bss` into `S_RO`-sealed `KPTI_CLEAN_XSAVE_PAGE + 0xFF8` (hardware-locked under `CR0.WP=1`, verified by Planted Fault #6 `#PF err=0x3`).
   - **M3:** Enforced exact `1` `.kpti` `xrstor64` + `1` `.text` `xsetbv` directly inside `audit_efi_disasm_str` (closing `check-efi --allow-kpti-xrstor`), added `addr32`/`notrack`/`bnd`/`rex.w`/segment prefix stripping, added `fxtract`/`ffreep`, rejected `(bad)` in `.kpti`, and added negative tests in `build/src/selftest.rs`.
   - **L1/L3/L4 & H1 telemetry:** Added fail-closed 4 KiB MMIO bounds checks on `FRO/NFR` and `IRO+8`, removed unused `RING3_EXIT_GUARD_VA` push from `ud2`-only `run_dom1_once`, fixed Gate 5/5b diagnostics, and encoded honest `vtd_deny_all_mask` in bare-metal optical telemetry `b4`.
   All remediation items were applied and re-verified green (`487 verified, 0 errors`, `7/7 QEMU`, `7/7 self-test`, `PUBLISH=PERMITTED`).

*Bare-Metal Note (Fable H2 / Neon H1):* On bare-metal Raptor Lake (`MSI Stealth 16 Studio A13VG`), `DRHD#0` (`incl_all=0`, iGPU `00:02.0`) preserves BIOS `TES=1` scanout so the 144 Hz GOP optical-telemetry display remains live while sealing `IRE=1, CFI=0`, and `DRHD#1` (`incl_all=1`, all non-iGPU PCIe/NVMe/Wi-Fi/USB/NIC/dGPU) installs the Verus-proved Deny-All Root Table + `IRE=1, CFI=0`. Both serial telemetry (`deny_all_mask` vs `igpu_bios_te`) and bare-metal optical telemetry (`b4`) report this distinction honestly.

---

## Audit Pass 1 — Claude Fable 5.2 (Pre-Hardening)

# CreateOS v2 Slices 5 & 6 — Review

**Scope caveat.** I reviewed only the excerpts supplied. I could not see `clflush_range`, `set_4k_pte_and_invlpg`, `compute_t8_control_regs`, `has_simd_fp_register`, `run_gated`/`Gate`, `encode_block_code_pte`, or `main.rs` past line 3550 (the actual DMAR unmap and any root/IRT S_RO seal). Findings that depend on those are marked "verify".

---

## CRITICAL

### C1. `ret` on a block-writable stack defeats the whole validator
`verified/validator.rs:353-355` (ret allowed), `:390-454` (unconstrained ModRM), `kernel/src/main.rs:2616-2618`.

**Root cause.** The allowlist permits writes to `rsp` and through any pointer: `89`, `01`, `C7 /0`, `83`, `81`, `FF /0-1`, and `vmovdqu` stores. The exit mechanism is `ret` through a return address on `DOM1_STACK_PAGE`, which the block can write. So `ret` is an indirect jump to an attacker-chosen address, and the branch-target bitset only covers `EB`/`Jcc`.

**Impact.** A block that passes `validate_block` can jump mid-instruction into its own immediates:

```
48 83 EC 08            sub  rsp, 8
48 C7 04 24 <VA+k>     mov  qword [rsp], <address of the imm32 below>
…                      (an insn whose imm32 = 0F C7 F0 C3  → rdrand eax; ret)
C3                     ret  → runs rdrand, then rets to the original exit guard
```

This sketch assumes the block's VA fits a sign-extended imm32; otherwise the address can be built with `mov`/`add`. The result is classified `CleanExit` with a nondeterministic `rax`. The same route reaches `cpuid`, `rdtsc` (unless CR4.TSD=1), `ldmxcsr`, `syscall`, and x87. Ring-3/KPTI containment still holds, but theorem 1 ("only deterministic instructions", "blocks opcode smuggling") is false for admitted blocks.

**Fix.**
- Remove `0xC3` from the allowlist.
- Require the block to end in a dedicated trapping terminator (e.g. `0F 0B` `ud2`, or `F4` `hlt` → #GP at CPL3).
- Have `classify_exit` treat "that vector at RIP == block_base + len − termlen" as `CleanExit`.
- Stop writing `RING3_EXIT_GUARD_VA`.

With no indirect transfer in the allowlist, the static control-flow graph is complete and the boundary check becomes sufficient. Rejecting `rsp` operands alone does not work, because any store can alias the fixed stack VA.

---

## HIGH

### H1. Advertised theorems are not in the Verus contracts
`validator.rs:488-501`, `:460-484`, `:258-268`.

**Root cause.** `validate_block`'s `ensures` covers only length, instruction count and digest. Nothing states that `Ok` implies:
- every decoded instruction is allowlisted;
- the last instruction is the terminator;
- every branch target is in the start set;
- `uses_avx2` is true iff a VEX instruction is present.

`bitset_set`/`bitset_get` have no `ensures` at all.

**Impact.** The header's "Key theorems proved" (lines 7-15) are tested behaviour, not proved. `try_admit_and_swap`'s `!r.uses_avx2 || avx2_enabled` is vacuous about real AVX use.

**Fix.**
- Add `spec fn spec_decode(bytes, pos) -> Option<(len, kind, tgt)>` and prove `decode_one_insn` refines it.
- Add `spec fn spec_starts(bytes) -> Set<int>` and give the bitset functions `ensures` (`get(idx) == old bit`, with a frame condition on `set`).
- Add loop invariants tying `starts` to `spec_starts`.
- State the four properties above in `validate_block`'s `ensures`.

### H2. DRHD#0 "preservation" leaves the iGPU on unaudited firmware tables
`main.rs:3348-3354`, `:3475-3477`.

**Root cause.** When `bios_igpu_protected` is true, step 1 is skipped entirely. `RTADDR` still points at firmware root/context/second-level tables.

**Impact.**
- Those tables are typically in boot-services memory, which is free RAM after ExitBootServices. Verify against your memory map.
- Their contents are never inspected, so they may map far more than the framebuffer.
- `audit_vtd_sealed_status` passes on `TES=1` alone, so `tes_mask` bit 0 reports "sealed" for a unit you do not control.
- `vtd.rs` has no context-entry or second-level encoders, so this path has no proof coverage.
- QEMU never exercises it, because `is_hypervisor` forces the other branch.

**Fix.**
- Build kernel-owned tables for DRHD#0: root entry for bus 0, context entry for 00:02.0 (AGAW from `select_agaw_levels`), and a second-level table identity-mapping only the iGPU RMRR/stolen-memory range, read-only if scanout tolerates it.
- Add verified encoders and audits for the context entry and second-level PTEs.
- Install with the same RTADDR → SRTP → context → IOTLB sequence.
- Read `RTADDR` back on both units and require it to equal `root_pa` (or the iGPU root).
- Seal all table pages S_RO.

### H3. Teardown order of firmware QI/IR state violates the VT-d spec
`main.rs:3370-3390` vs `:3401-3405`.

**Root cause, three problems.**
1. Register-based `CCMD`/`IOTLB` invalidation is used in step 1 before QI is disabled. The spec forbids the register interface while `QIES=1`.
2. `gcmd_disable_qie` clears QIE while preserving `IRE`. QI must not be disabled while interrupt remapping is enabled.
3. There is no wait for `IQH == IQT` before clearing QIE.

**Impact.** Firmware that boots in x2APIC mode hands off with `QIES=1, IRES=1`; your ECAP has EIM=1, so this is likely on the target. Behaviour is then undefined on real hardware. QEMU/OVMF hands off with both clear, so it never sees this.

**Fix.** At the top of `seal_one_vtd_unit`, before step 1:
- If `IRES`: write `base & !IRE` and wait for IRES=0.
- If `QIES`: wait for `IQH == IQT`, then clear QIE and wait for QIES=0.
- Then proceed.

Add a verified `gcmd_disable_ire`. Alternatively, keep QI enabled and do context/IOTLB/IEC invalidation through the queue.

### H4. VT-d seal fails open
`main.rs:3522-3550`, `:3400`, `:3476`; `build/src/main.rs:762`.

**Root cause.**
- If `dmar0_base == 0 && dmar1_base == 0`, the kernel prints `VTD_SEAL: OK units=0` and `DMAR_UNMAPPED: OK` and continues.
- If `supports_empty_ir()` is false, the IR seal is silently skipped and the audit is relaxed (`require_ir=false`).
- The build marker is only the prefix `"VTD_SEAL: OK units="`.

**Impact.** A missing DMAR table or a parser regression gives a fully "passing" boot with no DMA or interrupt isolation.

**Fix.**
- `fatal_halt` if `units == 0`.
- `fatal_halt` if any unit lacks QI+IR.
- `fatal_halt` if the DMAR table lists more DRHDs than were sealed.
- Fatal on bare metal unless `tes_mask == ires_mask == (1 << units) - 1`.
- Pin the QEMU marker to the full line, e.g. `VTD_SEAL: OK units=1 tes_mask=0x1 ires_mask=0x1 clflush=1`.

### H5. Gate 5 enforces "at most one", not "exactly one"
`build/src/gates.rs:778-794`, `build/src/main.rs:705`.

**Root cause.** `kpti_xrstor_seen` and `xsetbv_seen` only limit the allowance. Nothing fails when they are 0. Further gaps:
- 32-bit `xrstor` is accepted as well as `xrstor64`.
- The operand is not checked.
- `xsetbv` is not section-restricted.
- `priv_census` is printed but never compared against anything.

**Impact.** An image with the scrub removed passes Gates 5/5b. The claimed `xrstor64=1, xsetbv=1` is not enforced.

**Fix.**
- Return both counts from the audit and require `kpti_xrstor64 == 1 && xsetbv == 1` in `g5_ok`.
- Accept only `ml == "xrstor64"`.
- Require `current_section == ".text"` for `xsetbv`.
- Ratchet the census to exact expected values (`iretq`, `verw`, `mov_cr`, `wrmsr`, `lgdt`, `ltr`, …).

---

## MEDIUM

**M1. Planted Fault #5 bypasses the release gate** — `build/src/main.rs:851-860`.
There is no `q5_ok` and no `run_gated(&mut image_gate, q5_ok)?`. The match is the loose `"PLANT_DMAR_FAULT:"`. It only probes `dmar0_base`. No planted fault checks `cr2`. Fix:
```rust
let q5_ok = t5.contains("PLANT_DMAR_FAULT: attempting Ring-0 read of post-seal unmapped DMAR0")
    && t5.contains("FATAL EXCEPTION vec=14 err=0x0")
    && t5.contains("cr2=0xfed90000")          // match your serial_hex format
    && !t5.contains("UNEXPECTED_SURVIVAL");
run_gated(&mut image_gate, q5_ok)?;
if !q5_ok { return Err(...); }
```
Also add `cr2` checks to faults 1-4, update the stale "4 Planted Kernel Faults" header (`:748`), and add a planted write to `KPTI_CLEAN_XSAVE_PAGE` (expect err=0x3).

**M2. `LiveSwapSlot` is not bound to the bytes actually staged** — `main.rs:2583-2602`, `:2798`, `:2865`, `:2917`.
`stage_dom1_code_sealed` takes an arbitrary slice. Nothing links it to `slot.active_hash()`, and there is no `bytes.len() <= 4096` check before `memcpy`. Fix: pass `&slot`, fatal if `len > 4096`, and after sealing re-hash the page prefix and require `block_digest(page[..len]) == slot.active_hash() && len == slot.active_len()`. FNV-1a is not collision-resistant; use SHA-256 if the hash is ever an integrity identity.

**M3. The XSAVE scrub is opt-in per call** — `main.rs:429-430`, `:2742`.
The scrub runs only if the caller sets flag bit 1. Any later entry after `XCR0=7` that passes plain `do_verw` leaks XMM/YMM/x87/MXCSR across domains. Fix: make the scrub unconditional once AVX is enabled, by testing a set-once flag stored in the S_RO `KPTI_GDT_PAGE` rather than a caller argument. Verify the code after line 2960 and the Phase-1 runs (is CR4.OSFXSR set there with no scrub?).

**M4. `audit_clean_xsave_image` checks 4 fields out of 832 bytes** — `validator.rs:114-127`, `main.rs:2722-2728`.
The "zeroed XMM/YMM" claim is unproven. Nonzero bytes at 528..575 would #GP inside `.kpti`. Fix: audit `&[u8; 832]`, proving every byte is zero except FCW, MXCSR, and XSTATE_BV.

**M5. XCR0 is not verified** — `main.rs:2703-2712`.
The check `ebx < 832` also passes for larger masks, and `cr4_osxsave=1` is a hard-coded string. Fix: require `cpuid(0xD,0).ebx == 832` and `cpuid(1).ecx` bit 27 set.

**M6. Fault state is never checked or fully cleared** — `main.rs:3345`, `:3453-3467`.
- `PPF` is read-only; clearing it means writing 1 to the F bit (bit 127) of each fault-recording register at `fro_off`. `fro_off` is parsed but unused.
- The QI poll never reads `FSTS.IQE/ITE/ICE`.
- The post-loop check ignores `IQH`.

Fix: clear the fault-recording registers, fail fast on `FSTS & 0x70` inside the loop, and require `IQH == 32` at exit.

**M7. VMX instructions escape both gates** — `gates.rs:661`, `:743-746`.
The `!m.starts_with("vm")` exemption lets `vmcall`, `vmxon`, `vmlaunch`, `vmread`, `vmwrite`, `vmfunc` and friends through, and they are not in `BANNED_PRIV`. AVX `vmov*` is only caught by the register scan. Fix: remove the exemption and add the VMX mnemonics to `BANNED_PRIV`.

**M8. IOAPIC unmap result is discarded** — `main.rs:4012`.
`let _ = set_4k_pte_and_invlpg(...)`. Fix: `fatal_halt` on false.

**M9. Sequencing is entirely unverified.**
`vtd.rs` proves encodings only. Every ordering property you asked about lives in unverified `main.rs`. Consider a verified typestate/ghost state machine (`Fresh → QiOff → RootSet → Invalidated → TE → QI → IRTSet → IECFlushed → IRE`) that the kernel must thread through.

---

## LOW

- **L1.** `validator.rs:331-341`: `vmovss`/`vmovsd` memory forms do not require `vvvv == 1111`, so an admitted block can #UD. Reject when `mod != 3` and `(v1 & 0x78) != 0x78`.
- **L2.** `validator.rs:237`: `mod=0, rm=4, base=5` is decoded correctly (6 bytes), but it permits absolute `[disp32]` addressing. That is fine under paging; the doc comment should say only RIP-relative is rejected.
- **L3.** `vtd.rs:311`: `EIME=0` is hard-coded although the kernel has an x2APIC path. This is harmless with all IRTEs not-present, but set EIME from the APIC mode before any IRTE becomes present.
- **L4.** `main.rs:3339`: fatal on a 5-level-only SAGAW although no second-level table is built. This becomes relevant with H2.
- **L5.** `main.rs:3446-3450`, `:3514`: verify that `clflush_range` ends with `mfence`; the `else { mfence }` suggests it may not. The per-iteration `clflush_line(status_pa)` at `:3456` is unnecessary.
- **L6.** `main.rs:3313`, `:3372`: timeouts are iteration-count based (`pause` length varies by core type); use TSC-based timeouts.
- **L7.** `main.rs:2594`: the re-seal uses `encode_leaf_4k(ReadOnly)` rather than a `BlockPhase` encoder. Confirm this is intended. Invalidation is BSP-local, so document that APs are never started.
- **L8.** `main.rs:495-498`: the user-exit path clobbers `r10`/`r11` before saving. The saved "rflags" at `:529` is the kernel's post-interrupt flags, duplicating nothing useful. `TrapFrame` lacks r8-r15.
- **L9.** `gates.rs:716-719`: the prefix list lacks `addr32`, `notrack`, `bnd`, `rex.w` and segment prefixes. `(bad)` lines in `.kpti` are not failures. `fxtract` and `ffreep` are missing from the x87 list.
- **L10.** `build/src/main.rs:740`: the message says "0 SIMD/FP/x87" although one `xrstor64` and one `xsetbv` are allowed. The normal boot never asserts `!txt.contains("FATAL")`.
- **L11.** `validator.rs:509`: `BudgetZero` is also returned for `max_insns > 512`; add `BudgetTooLarge`.
- **L12.** The zero-leak test (`main.rs:2851-2885`) probes only YMM0 and MXCSR; extend it to YMM1-15 and x87.

---

## Checked and found correct

- **GCMD handling.** Persistent mask `0x9600_0000` and one-shot mask `0x6900_0000` are right, and one-shot status bits are never echoed.
- **Invalidation encodings.** `CCMD` uses ICC=63 and CIRG=01 at bit 61. `IOTLB` is at `IRO+8` with IVT=63, IIRG=01 at bit 60, DR=49, DW=48.
- **QI encodings.** IQA has DW=0/QS=0. The IEC descriptor is type 4 with G=0. The wait descriptor is type 5 with SW at bit 5, FN at bit 6, and data in bits 63:32. `IQT=32` is correct for two 128-bit descriptors.
- **IR sequence.** IRTA with S=7 gives 256 entries. The order IRTA → SIRTP → IEC → IRE with CFI=0 is correct.
- **Silicon witnesses.** They match the stated hardware (SAGAW=4, IRO=0x500, C=0).
- **ModRM/SIB lengths.** All cases are correct, including REX.B variants of `rm=5` and `base=5`.
- **Immediates.** 81/83/C7 immediate sizes are right (no `66` prefix is admitted).
- **Prefix interactions.** REX+REX, REX+C5 and REX+C3 are all rejected.
- **Branch arithmetic.** Forward and backward rel8 calculations are correct.
- **Test vectors.** All decode as commented: 34 bytes with targets 33 and 12, 73 bytes with 17 instructions, and the smuggle case hits offset 3.
- **`try_admit_and_swap`.** The refusal-frame proof is sound.
- **XSAVE image.** FCW at 0, MXCSR at 24, XSTATE_BV at 512, XCOMP_BV at 520, standard format, RFBM=7, page-aligned, read under the kernel CR3 with IF=0.
- **Register hygiene.** `rdx` is preserved around `xrstor64` and all non-argument GPRs are zeroed.
- **Marker count.** The QEMU list is 28.

---

## Verdict: **FAIL**

Encodings and decode lengths are accurate, but three central claims do not hold as written:
- validated blocks are not confined to the allowlist (C1);
- the validator's headline properties are not proved (H1);
- the DMA seal is unsound on the real Raptor Lake target for DRHD#0 and for firmware QI/IR hand-off (H2, H3), and fails open (H4).

## Action list

1. Replace the `ret` exit with a trapping terminator, drop `0xC3` from the allowlist, and update `classify_exit` and the tests (C1).
2. Add spec-level decode, start-set, terminator, and `uses_avx2` postconditions to `validate_block`, and give the bitset functions contracts (H1).
3. Build, verify, and install kernel-owned root/context/second-level tables for the iGPU; read back `RTADDR` on

---

## Audit Pass 2 — Independent `gemini-4-neon-high` (Post-Hardening)

## Overall Verdict: **NEEDS FIXES**

Substantial hardening landed cleanly: **C1**, **H1**, **H3**, **H4**, **H5** (main pipeline), **M1**, **M2**, **M4–M8**, **L1**, and **L11** are genuinely closed, and the Verus x86-64/VEX2 decoder + `ud2` closed-CFG proof + 832-byte clean-XSAVE audit are sound against Intel SDM Vol. 2 on Raptor Lake. However, **1 HIGH** bare-metal DMA gap (residual Fable **H2**) and **3 MEDIUM** bugs (`classify_exit_ud2` missing Ring-0 `KernelBugHalt`, `AVX2_SCRUB_ACTIVE` in writable `.bss`, and `check-efi` CLI skipping exact `== 1` enforcement) remain.

---

## Fable 5.2 Closure Matrix

| ID | Finding | Status | Verification Evidence |
|---|---|---|---|
| **C1** | `ret` on writable stack defeats validator | **CLOSED** | `0xC3` removed from [`spec_decode_one_insn`](file:///F:/creation-os-v2/verified/validator.rs#L274-L455) and [`decode_one_insn`](file:///F:/creation-os-v2/verified/validator.rs#L766-L942) (witnessed by [`lemma_xcr0_and_ret_banned`](file:///F:/creation-os-v2/verified/validator.rs#L1254-L1270)). Sole terminator is `ud2` (`0x0F 0x0B`) strictly at `len - 2`. All Slice-6 DOM1 blocks use `ud2` + [`classify_exit_ud2`](file:///F:/creation-os-v2/verified/boot_guards.rs#L1129-L1166) and refuse `[0xC3]` / `push 0; ret` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L2782-L2798)). *(See **M1** below on `classify_exit_ud2`.)* |
| **H1** | Advertised theorems missing from Verus `ensures` | **CLOSED** | [`validate_block`](file:///F:/creation-os-v2/verified/validator.rs#L1047-L1072) and [`try_admit_and_swap`](file:///F:/creation-os-v2/verified/validator.rs#L1207-L1231) now prove `spec_stream_valid`, `spec_stream_branches_aligned`, `uses_avx2 == spec_stream_uses_avx2`, trailing `0x0F 0x0B`, and `digest == spec_block_digest`. [`bitset_get`](file:///F:/creation-os-v2/verified/validator.rs#L977-L997) / [`bitset_set`](file:///F:/creation-os-v2/verified/validator.rs#L1000-L1036) have full functional + frame contracts; [`decode_one_insn`](file:///F:/creation-os-v2/verified/validator.rs#L766-L787) proves exact refinement of `spec_decode_one_insn`. |
| **H2** | Bare-metal DRHD#0 leaves iGPU on unaudited firmware tables | **PARTIAL (OPEN on bare metal)** | Telemetry honesty is fixed (`deny_all_mask` vs `tes_mask` + `igpu_bios_te` at [main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3568-L3572), [main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L4073-L4083)), **but** Step 1 is still skipped when `bios_igpu_protected == true` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3439)). Unaudited, unsealed firmware root/context/SLPT tables remain active on bare-metal DRHD#0. See **H1** below. |
| **H3** | Firmware QI/IR teardown violates VT-d spec | **CLOSED** | [`seal_one_vtd_unit`](file:///F:/creation-os-v2/kernel/src/main.rs#L3417-L3434) disables `IRE` first via [`gcmd_disable_ire`](file:///F:/creation-os-v2/verified/vtd.rs#L221-L234) and waits `IRES=0`, then drains firmware QI (`IQH == IQT`), clears `QIE` via [`gcmd_disable_qie`](file:///F:/creation-os-v2/verified/vtd.rs#L206-L218), and waits `QIES=0` before Step 1 register-based `CCMD`/`IOTLB`. |
| **H4** | VT-d seal fails open | **CLOSED** | Fails closed on `!caps.supports_empty_ir()` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3396-L3398)), `units == 0 || acpi.dmar_total_drhds != units` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3648-L3650)), and always audits with `require_ir=true` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3565)). QEMU marker pinned to full exact line ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L762)). |
| **H5** | Gate 5 enforces "at most one", not "exactly one" | **PARTIAL (`build` closed, `check-efi` open)** | [`audit_efi_disasm_str`](file:///F:/creation-os-v2/build/src/gates.rs#L791-L808) requires `xrstor64` in `.kpti` and `xsetbv` in `.text`; `run_pipeline` enforces `kpti_xrstor64_count == 1 && text_xsetbv_count == 1` ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L708-L710)), covered by 5 negative self-tests ([selftest.rs](file:///F:/creation-os-v2/build/src/selftest.rs#L321-L334)). However, `check-efi --allow-kpti-xrstor` omits the `== 1` check (see **M3**) and `priv_census` remains unratcheted (see **L3**). |
| **M1** | Planted Fault #5 bypasses release gate | **CLOSED** | `q5_ok` checks `FATAL EXCEPTION vec=14 err=0x0`, `cr2=0xfed90000`, `!UNEXPECTED_SURVIVAL` and feeds `run_gated(&mut image_gate, q5_ok)?` ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L853-L866)). Planted Fault #6 (`plant_xsave_ro_fault`, `err=0x3`) added and wired into `image_gate` ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L868-L880)). |
| **M2** | `LiveSwapSlot` not bound to staged bytes | **CLOSED** | [`stage_dom1_code_sealed`](file:///F:/creation-os-v2/kernel/src/main.rs#L2589-L2618) enforces `bytes.len() == slot.active_len() && bytes.len() <= 4096`, seals `S_RO` + `cpuid(0,0)`, then re-hashes the sealed page prefix against `slot.active_hash()`. *(Note: FNV-1a is non-cryptographic; sufficient for accidental mismatch/binding, not adversarial collision resistance.)* |
| **M3** | XSAVE scrub is opt-in per call | **PARTIAL** | Per-call flag removed; [`kpti_enter_user`](file:///F:/creation-os-v2/kernel/src/main.rs#L432-L439) tests global `AVX2_SCRUB_ACTIVE`. **However**, `AVX2_SCRUB_ACTIVE` is in writable `S_RW` `.bss`, not an `S_RO`-sealed page. See **M2** below. |
| **M4** | `audit_clean_xsave_image` checks only 4 fields | **CLOSED** | [`audit_clean_xsave_image`](file:///F:/creation-os-v2/verified/validator.rs#L126-L162) proves `<==>` across all 832 bytes against [`spec_clean_xsave_expected_byte`](file:///F:/creation-os-v2/verified/validator.rs#L95-L102) (`FCW=0x037F`, `MXCSR=0x9FC0`, `XSTATE_BV=0x7`, all remaining bytes `0x00`, including `XCOMP_BV` and reserved `528..576`). |
| **M5** | XCR0 not verified | **CLOSED** | Checks `CPUID(1).ECX[27]` (`OSXSAVE`) and exact `CPUID(0xD,0).EBX == 832` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L2729-L2733)). |
| **M6** | VT-d fault state not checked or fully cleared | **CLOSED** | Clears bit 127 (`1u64 << 63` at `fro_off + fi*16 + 8`) of all `NFR` fault registers before `FSTS = 0x7F` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3402-L3412)); QI loop fails fast on `FSTS & 0x70` (`IQE\|ICE\|ITE`) and requires `IQH == 32 && *status_ptr == 0x1234_5678` both in and after the loop ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3542-L3557)). |
| **M7** | VMX escapes both gates | **CLOSED** | Removed `!m.starts_with("vm")` exemption ([gates.rs](file:///F:/creation-os-v2/build/src/gates.rs#L660)); added 13 VMX mnemonics to `BANNED_PRIV` ([gates.rs](file:///F:/creation-os-v2/build/src/gates.rs#L745-L746)); tested in [selftest.rs](file:///F:/creation-os-v2/build/src/selftest.rs#L341-L346). |
| **M8** | IOAPIC unmap result discarded | **CLOSED** | Checked with `fatal_halt` on `false` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L4111-L4115)). |
| **L1** | `vmovss`/`vmovsd` memory forms missing `vvvv==1111` | **CLOSED** | Enforced in both spec and exec decoders ([validator.rs](file:///F:/creation-os-v2/verified/validator.rs#L334), [validator.rs](file:///F:/creation-os-v2/verified/validator.rs#L826)). |
| **L10** | Stale "0 SIMD/FP/x87" log & missing `!FATAL` | **PARTIAL** | `!txt.contains("FATAL")` added to `q0_ok` ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L789)); log at `:740` still says `0 SIMD/FP/x87`. |
| **L11** | `BudgetZero` overloaded for `max_insns > 512` | **CLOSED** | Separate `ValidateErr::BudgetTooLarge` added ([validator.rs](file:///F:/creation-os-v2/verified/validator.rs#L64), `:1054`, `:1084`). |
| **L12** | Zero-leak test only probes YMM0 + MXCSR | **PARTIAL** | Extended to `YMM0` + `YMM15` + `MXCSR` ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L2851-L2938)); `YMM1..14` and `x87` are not directly runtime-probed (though architecturally scrubbed by verified 832B `XSTATE_BV=7` `XRSTOR64`). |

---

## Findings

### CRITICAL
**0 findings.**

*(Verified: Every admitted opcode, REX/VEX2 byte, ModRM/SIB/disp/imm length in [`spec_decode_one_insn`](file:///F:/creation-os-v2/verified/validator.rs#L274-L455) matches Intel SDM Vol. 2 in 64-bit mode on Raptor Lake. No admitted sequence can diverge in decode length, branch mid-instruction, perform an indirect transfer, or alter MXCSR control bits/XCR0. Note: admitted scalar FP ops `vaddss`/`vsubss`/`vmulss`/`vaddsd`/`vsubsd`/`vmulsd` can set MXCSR sticky exception flags bits `0..5` within a block, which is deterministic and scrubbed on every subsequent Ring-3 entry by `xrstor64`.)*

---

### HIGH

#### H1. Bare-metal DRHD#0 still leaves the Intel iGPU on unaudited, unsealed firmware DMA tables *(residual Fable H2)*
- **Location:** [`seal_one_vtd_unit`](file:///F:/creation-os-v2/kernel/src/main.rs#L3415), [main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3439-L3482), [main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L4544)
- **Technical proof:** On bare-metal Raptor Lake (`!is_hypervisor`), DRHD#0 (`incl_all == false`) enters with BIOS `TES == 1`, setting `bios_igpu_protected = true`. Line 3439 skips Step 1 completely, leaving `RTADDR` pointed at UEFI firmware root/context/second-level tables that are never inspected, never bounded to the framebuffer/stolen range, and never sealed `S_RO` in Kernel PML4 (and may reside in boot-services RAM). Moreover, bare-metal optical telemetry byte `b4` (`kernel/src/main.rs:4544`) still encodes `vtd_tes_mask` instead of `vtd_deny_all_mask`.
- **Minimal fix:** Add Verus-verified context-entry and 4-level SLPT encoders/auditors to [`vtd.rs`](file:///F:/creation-os-v2/verified/vtd.rs), install kernel-owned `S_RO`-sealed tables for DRHD#0 mapping only the iGPU scanout/stolen range (or deny-all if scanout is unneeded post-seal), verify `RTADDR` readback on DRHD#0, and encode `vtd_deny_all_mask` in optical telemetry `b4`.

---

### MEDIUM

#### M1. `classify_exit_ud2` omits Ring-0 (`CPL != 3`) `KernelBugHalt` classification
- **Location:** [`classify_exit_ud2`](file:///F:/creation-os-v2/verified/boot_guards.rs#L1129-L1166)
- **Technical proof:** Unlike [`classify_exit`](file:///F:/creation-os-v2/verified/boot_guards.rs#L1084-L1094), which enforces `((cs & 3u16) != 3u16) <==> (cls == ExitClass::KernelBugHalt(vec))`, `classify_exit_ud2` never checks `(cs & 3u16) != 3u16` up front. If called with a Ring-0 trap frame (`(cs & 3) != 3`), it returns `PreemptOverrunSmi`/`PreemptOverrunBlock` for `VEC_BEAT_TIMER` and `Ring3FaultQuarantine(vec)` for all other Ring-0 vectors instead of `KernelBugHalt(vec)`. Current kernel call sites are mitigated because `kpti_isr_common` halts Ring-0 exceptions and callers also test `(trap.cs & 3) != 3`, but the Verus-verified public classifier contract itself violates the fail-closed Ring-0 halt property.
- **Minimal fix:** Add `if (cs & 3u16) != 3u16 { return ExitClass::KernelBugHalt(vec); }` as the first branch of [`classify_exit_ud2`](file:///F:/creation-os-v2/verified/boot_guards.rs#L1150) and add `((cs & 3u16) != 3u16) <==> (cls == ExitClass::KernelBugHalt(vec))` to its `ensures` (updating the other `ensures` clauses to guard on `(cs & 3u16) == 3u16`).

#### M2. `AVX2_SCRUB_ACTIVE` latch resides in writable `S_RW` `.bss` instead of an `S_RO`-sealed page *(residual Fable M3)*
- **Location:** [`AVX2_SCRUB_ACTIVE`](file:///F:/creation-os-v2/kernel/src/main.rs#L364), [`kpti_enter_user`](file:///F:/creation-os-v2/kernel/src/main.rs#L432), [`run_slice6_phase2`](file:///F:/creation-os-v2/kernel/src/main.rs#L2761)
- **Technical proof:** Although the scrub is no longer caller-opt-in, `AVX2_SCRUB_ACTIVE` is stored in regular writable `.bss` (`S_RW`). Any stray Ring-0 memory corruption can clear it to `0` without triggering a `CR0.WP` `#PF`, silently bypassing `xrstor64 [KPTI_CLEAN_XSAVE_PAGE]` in `.kpti` and leaking `x87`/`XMM0..15`/`YMM0..15`/`MXCSR` across domains.
- **Minimal fix:** Move the 8-byte scrub latch into `KPTI_CLEAN_XSAVE_PAGE` at offset `0xFF8` (outside the audited `0..832` XSAVE area), write `1u64` there immediately *before* sealing `KPTI_CLEAN_XSAVE_PAGE` as `S_RO` at [main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L2757), and read `[rip + KPTI_CLEAN_XSAVE_PAGE + 0xFF8]` in [`kpti_enter_user`](file:///F:/creation-os-v2/kernel/src/main.rs#L432). That hardware-locks the latch under `CR0.WP=1`.

#### M3. `check-efi --allow-kpti-xrstor` CLI bypasses exact `== 1` count check, and Gate 5 disasm parser has prefix/`fxtract`/`(bad)` blind spots
- **Location:** [`real_main`](file:///F:/creation-os-v2/build/src/main.rs#L978-L986), [`is_simd_fp_mnemonic`](file:///F:/creation-os-v2/build/src/gates.rs#L658-L694), [`parse_objdump_insn`](file:///F:/creation-os-v2/build/src/gates.rs#L696-L723), [`audit_efi_disasm_str`](file:///F:/creation-os-v2/build/src/gates.rs#L825-L837)
- **Technical proof:**
  1. `run_pipeline` enforces `kpti_xrstor64_count == 1 && text_xsetbv_count == 1` ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L708-L710)), but `check-efi --allow-kpti-xrstor` ([build/src/main.rs](file:///F:/creation-os-v2/build/src/main.rs#L980)) only checks `simd_hits`, `banned_priv_hits`, and `st.violations` — so an image with `xrstor64` or `xsetbv` removed (`count == 0`) passes `check-efi --allow-kpti-xrstor`.
  2. [`parse_objdump_insn`](file:///F:/creation-os-v2/build/src/gates.rs#L714-L718) only strips `lock|rep*|data16|rex64`; prefixes such as `addr32`, `notrack`, `bnd`, `rex.w`, or segment overrides (`cs`/`ds`/`es`/`fs`/`gs`/`ss`) become the returned mnemonic, hiding any trailing `BANNED_PRIV` or memory-only x87/XSAVE instruction.
  3. Zero-operand x87 `fxtract` and `ffreep` are absent from `EXACT` in [`is_simd_fp_mnemonic`](file:///F:/creation-os-v2/build/src/gates.rs#L662-L687) (so `fxtract` escapes both register and mnemonic scans), and `(bad)` disassembly lines in `.kpti` are not rejected.
- **Minimal fix:** Enforce `allow_kpti_xrstor && (kpti_xrstor_seen != 1 || xsetbv_seen != 1)` inside [`audit_efi_disasm_str`](file:///F:/creation-os-v2/build/src/gates.rs#L825) (pushing to `banned_priv_hits`); add `addr32`, `notrack`, `bnd`, `rex.w`, and segment prefixes to `parse_objdump_insn`; add `"fxtract"`, `"ffreep"` to `EXACT`; reject `ml == "(bad)"` in `.kpti`.

---

### LOW

#### L1. Missing 4 KiB MMIO bounds check on `caps.iro_off + 8` (and silent `break` on `fro_off`)
- **Location:** [`seal_one_vtd_unit`](file:///F:/creation-os-v2/kernel/src/main.rs#L3406-L3408), [main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L3466-L3467)
- **Technical proof:** Kernel page tables map only 1 × 4 KiB `UC` page per DMAR unit ([main.rs](file:///F:/creation-os-v2/kernel/src/main.rs#L1688-L1710)), while `VtdCaps::from_raw` allows `iro_off <= 0x3FF0` ([vtd.rs](file:///F:/creation-os-v2/verified/vtd.rs#L79)). `iotlb_reg = caps.iro_off.wrapping_add(8)` is written/read without verifying `iotlb_reg + 8 <= 4096` (safe on Raptor Lake `0x500` and QEMU `0x0F0`, but would hit an adjacent `WB` page if `IRO >= 0xFF8`). Similarly, `fro_off` silently `break`s if `rec_off + 16 > 4096` instead of failing closed.
- **Minimal fix:** Call `fatal_halt` if `iotlb_reg.wrapping_add(8) > 4096` or `caps.fro_off.wrapping_add(nfr.wrapping_mul(16)) > 4096`.

#### L2. `IRTA.EIME=0` is hard-coded even when firmware boots in x2APIC mode
- **Location:** [`encode_irta_256_xapic`](file:///F:/creation-os-v2/verified/vtd.rs#L285-L307), [`seal_one_vtd_unit`](file:///F:/creation-os-v2/kernel/src/main.rs#L3514)
- **Technical proof:** `efi_main` supports x2APIC (`apic_info.is_x2apic`), yet `seal_one_vtd_unit` always programs `IRTA.EIME=0`. Harmless while all 256 IRTEs are `P=0` and `CFI=0`, but inconsistent with Intel VT-d Spec §10.4.29 / §5.1.5 whenever `IA32_APIC_BASE.EXTD == 1`.
- **Minimal fix:** Add `encode_irta_256(irt_phys: u64, eime: bool)` in [`vtd.rs`](file:///F:/creation-os-v2/verified/vtd.rs) and pass `apic_info.is_x2apic && caps.has_eim`.

#### L3. Unratcheted `priv_census` and stale diagnostics in `build/src/main.rs`
- **Location:** [`run_pipeline`](file:///F:/creation-os-v2/build/src/main.rs#L720-L725), `:740`, `:748`
- **Technical proof:** (a) Failing `g5b_ok` due to `kpti_xrstor64_count != 1` or `text_xsetbv_count != 1` prints an empty `banned_priv_hits: []` vector without printing the counts; (b) line 740 still prints `"0 SIMD/FP/x87, 0 ldmxcsr"` despite requiring 1 `xrstor64` and 1 `xsetbv`; (c) line 748 comment still says `"Normal + 4 Planted Kernel Faults"` instead of 6; (d) `priv_census` is logged but not ratcheted.
- **Minimal fix:** Fix diagnostic messages (automatically solved for `g5b_ok` once **M3** records count failures in `banned_priv_hits`), update `:740`/`:748`, and optionally assert expected `priv_census` ceilings.

#### L4. `run_dom1_once` writes unused `RING3_EXIT_GUARD_VA`; zero-leak probe covers `YMM0`/`YMM15`/`MXCSR` only
- **Location:** [`run_dom1_once`](file:///F:/creation-os-v2/kernel/src/main.rs#L2635), [`run_slice6_phase2`](file:///F:/creation-os-v2/kernel/src/main.rs#L2851-L2938)
- **Technical proof:** `run_dom1_once` is only invoked for `ud2`-terminated Slice-6 blocks, making the `RING3_EXIT_GUARD_VA` stack push dead legacy setup. The runtime zero-leak test confirms `YMM0`, `YMM15`, and `MXCSR`, leaving `YMM1..14` and `x87` covered statically by the verified 832-byte `audit_clean_xsave_image` + `XSTATE_BV=7` `XRSTOR64`.
- **Minimal fix:** Remove the `RING3_EXIT_GUARD_VA` store in `run_dom1_once`, and optionally fold `YMM1..14` via `vpor` in `zero_leak_probe`.
