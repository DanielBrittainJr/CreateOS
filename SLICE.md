# Current Slice — Slice 5: Proved Intel VT-d DMA Isolation + Empty Interrupt Remapping (COMPLETE — QEMU 6/6 Verified)

## Goal
Close Tier D (hostile PCIe/USB/NVMe DMA & forged MSI interrupts) with a Verus-verified Intel VT-d module (`verified/vtd.rs`, 100% Gate 8 total), live hardware Deny-All Root Table (`P=0` all 256 buses) + Queued Invalidation + Empty Interrupt Remapping (`IRE=1, CFI=0`, all 256 IRTEs `P=0`) with explicit `CLFLUSH` for `ECAP.C=0`, S_RO table sealing, and post-seal DMAR/IOAPIC MMIO unmapping.

## Pass / Fail Checks (ALL PASSED)
1. **Verus & Gate 8 Totality:** **399 verified** (`63` build + `336` OS: `boot_guards=128, ptable=62, slots=7, cap_pt=35, vtd=104`), `0` errors, `0` proof escapes, **100% Gate 8 total** across all 8 verified crates; `7/7` `cargo xtask self-test` PASS.
2. **M0 Binary Gates (Gates 5, 5b, 6):** `kernel/src/main.rs` `asm = 257/260`; `0` SIMD/FP/x87, `0` `ldmxcsr`, `0` banned priv ops, `.kpti = 942 B <= 4,096 B`, max `.pdata` frame `2,792 B <= 4,096 B`, `__CxxFrameHandler3` stripped.
3. **QEMU 6/6 Suite PASS (`16.2s -> WITHIN`, `RELEASE GATE -> PUBLISH=PERMITTED`):**
   - Normal Boot verified all 23 Slice-5 markers: `VTD_SEAL: OK units=1 tes_mask=0x1 ires_mask=0x1 clflush=1`, `DMAR_UNMAPPED: OK`, 25/25 hostile Ring-3 blocks, flag scrub, torn-column zeroing, 15 beats @ `60/1` Hz + 5 beats @ `144/1` Hz in `CPL=3`, `SPURIOUS_IRQS=0`.
   - All **5** planted Ring-0 kernel faults trapped: `#1 CR0.WP+W^X`, `#2 COL_B isolation`, `#3 Post-Seal ECAM unmap`, `#4 Sealed S_RO GDT`, **`#5 Post-Seal DMAR unmap (`#PF err=0x0 cr2=0xfed90000`)`**.
4. **Bare-Metal Raptor Lake Readiness:** Supports both `DRHD#0` (iGPU `00:02.0`, preserves BIOS `TES=1` scanout while sealing `IRE=1, CFI=0`) and `DRHD#1` (`incl_all=1`, installs Verus Deny-All Root Table + `IRE=1, CFI=0`) with explicit `CLFLUSH + mfence` for `ECAP.C=0`, plus S_RO sealing of `VTD_ROOT_TABLE`/`VTD_IRT_TABLE` and post-seal unmap of `dmar0`/`dmar1`/`ioapic`.
