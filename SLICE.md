# CreateOS v2 — Milestone 1 Slice Log

> **Scope note:** "Slices 1–6 Complete" marks completion of **Milestone 1** (the bare-metal isolation microkernel prototype and build/release engine), **not** a complete general-purpose or audio operating system. See [`README.md`](README.md), [`SECURITY-MODEL.md`](SECURITY-MODEL.md), and [`RELEASE-BAR.md`](RELEASE-BAR.md) for what works today vs. open gaps.

## Completed Milestone 1 Slices

1. **Slice 1 — Pure-Rust + Verus Build & Release Engine (`build/`):**
   - Replaced legacy Python/PowerShell tooling with a zero-crates.io-dependency pure-Rust build engine (`build/bootstrap.rs`, `build/src/*`) and 3 Verus crates (`ecs_graph.rs`, `release_gate.rs`, `cost_gate.rs`: `63 verified, 0 errors`, 100% Gate 8).
   - Portable lockfile resolution (`CREATEOS_TOOLS_LOCK`, gitignored `tools/tools.lock.local.json`, or `${VAR}` placeholders in `tools/tools.lock.json`), atomic SHA-256 `.vir`/`.rlib` cache, `.d` depfile read enforcement, and `7/7` self-test suite.
2. **Slice 2 — M1b Security Hardware Probe & Ring-3 KPTI Silicon Spike (`probes/`):**
   - Read-only bare-metal capture on MSI Stealth 16 (i7-13620H) surfaced 256 GiB (`PDPT[256]`) GOP framebuffer, BIOS-enabled non-coherent VT-d (`TES=1, ECAP.C=0, SAGAW=0x4`), and active `00:20.3` Wi-Fi MSI-X.
   - `8/8` Ring-3 KPTI spike verified on QEMU and bare metal (`VERW` overhead measured at `+53` cycles / `~18 ns`, checksummed optical frame archived in `docs/raw/ring3-spike-laptop-optical-f22.jpg`).
3. **Slice 3 — Verus `cap_pt` + 100% Gate 8 OS Core + Sealed Minimal Kernel:**
   - 2-step boot GDT seal, 256-bus PCIe BME/MSI/MSI-X sweep, NVMe `CC.EN=0`, ECAM unmap, `SMEP`/`SMAP`/`UMIP`, and `cap_pt::audit_pte_for_view` checks.
   - Archived bare-metal optical telemetry (`docs/raw/slice3-sealed-kernel-laptop-optical-s087.jpg`, `docs/raw/slice3-laptop-telemetry-decode.txt`, exact XOR checksum `0x87`).
4. **Slice 4 — Uniform Ring-3 KPTI Kernel, 25 Hostile Blocks & 60/144 Hz Timing:**
   - 25 hostile Ring-3 blocks executed inside a single unmodified `BOOTX64.EFI` under QEMU TCG; rate-agnostic rational `Rate::new(num, den, tsc_hz)` beats; LLM-assisted adversarial review (`CONDITIONAL PASS`, archived in `docs/raw/slice4-fable52-audit.md`) remediated core trap/timer/EOI/GDT/gate findings while documenting open speculation/page-table-sweep items.
5. **Slice 5 — Intel VT-d Encoders, Deny-All DMA, Empty IR & DMAR Unmap:**
   - Proved legacy deny-all root/IRTE/QI/GCMD/GSTS encoders (`verified/vtd.rs`, `108 verified, 0 errors`), `CLFLUSH` for `ECAP.C=0`, empty Interrupt Remapping (`IRE=1, CFI=0`), read-only PTE sealing (`CR0.WP=1`), post-seal DMAR & IOAPIC unmap, and Planted Fault `#5` (`cr2=0xfed90000`).
   - **Bare-metal caveat:** On Raptor Lake, `DRHD#0` (verified single-endpoint `{00:02.0}` iGPU scope) preserves firmware-owned VT-d tables so GOP scanout stays live; kernel deny-all applies to `DRHD#1` (`INCLUDE_PCI_ALL`), and the kernel halts if `igpu_bios_te > 1` or `deny_all_mask == 0`.
6. **Slice 6 — Deterministic x86-64/AVX2 Validator, `KEdit` Live Swap & Single-`XRSTOR64` Scrub:**
   - Proved deterministic x86-64 + 2-byte VEX (`0xC5`) decoder (`verified/validator.rs`, `83 verified, 0 errors`), closed-CFG `ud2`-only exit (`0x0F 0x0B`), `LiveSwapSlot` (*"refusal changes nothing else"*), post-seal in-memory `validate_block` re-verification of sealed `U_RX` bytes, `XCR0=0x7`, exhaustive 832-byte clean XSAVE audit (`MXCSR=0x9FC0` FTZ+DAZ), read-only PTE scrub latch (`KPTI_CLEAN_XSAVE_PAGE + 0xFF8`, verified by Planted Fault `#6`), and `0xCF9` full cold reset (`0x0A -> 0x0E`).
   - **Current verification summary:** `487` Verus verified (`63` build + `424` OS), `0` errors, `0` escapes, `0` floats, `100%` Gate 8 total; `0` disallowed SIMD/FP/x87 (`1` `.kpti` `xrstor64`, `1` `.text` `xsetbv`, `0` `ldmxcsr`), `0` banned priv/VMX ops, `.kpti = 980 B <= 4,096 B`, `<unknown>`/`(bad)` rejected in `.kpti`, asm lines `267/275`; `7/7` QEMU TCG boots (`MD_CLEAR=0`, no TSC-deadline, 1 DRHD) and `7/7` build self-tests pass.
   - **Bare-metal optical status:** Slices 4–6 booted on the MSI Stealth 16 laptop without `fatal_halt` and returned cleanly to Windows, but optical barcode decoding is **not yet archived** for Slices 4–6 (archived optical frames currently cover Slices 2 and 3).
   - **LLM-assisted adversarial reviews:** Archived with closed / partial / accepted-risk tracking in [`docs/raw/slice56-audit-reports.md`](docs/raw/slice56-audit-reports.md).
