# CreateOS — ARM64 Bare-Metal Port (Lenovo IdeaPad Chromebook Duet 5)

This branch (`feat/arm64-duet5`) tracks the standalone bare-metal AArch64 (`#![no_std]`, `aarch64-unknown-none-softfloat`) bring-up of CreateOS on Qualcomm Snapdragon 7c Gen 2 (`sc7180`) hardware.

## Target Hardware (Measured Live)
- **Device:** Lenovo IdeaPad Chromebook Duet 5 (`13Q7C6`, Model `82QS001HUS`)
- **Board / SoC:** Google `Homestar` (`HOMESTAR-MBLE`, rev4+, `board-id=5`, `sku-id=0`), Qualcomm Snapdragon 7c Gen 2 (`sc7180`, Kryo 468, `MIDR_EL1 = 0x51df805e`)
- **Display:** Samsung `ATNA33XC20` 13.3" 1920×1080 OLED behind Parade `PS8640` DSI-to-eDP bridge (`fb_phys = 0xfd617000`, stride `7680` bytes, 32 bpp)
- **Firmware / Bootloader:** Coreboot + Depthcharge (ChromeOS FIT `.kpart`, LZ4-compressed Linux ARM64 `Image` + FDT)
- **Boot Handoff:** Non-Secure **EL2** -> dropped cleanly to **EL1** (`load_base = 0x80000000`, `fdt_pa = 0xf0000000`, `CNTFRQ_EL0 = 19,200,000 Hz`)
- **Interrupt Controller & Timer (from live DTB):**
  - ARM GICv3: `GICD = 0x17a00000` (64 KiB), `GICR = 0x17a60000` (1 MiB)
  - ARMv8 Generic Timer PPIs (Qualcomm `sc7180` custom mapping): Secure Phys `INTID 17`, Non-Secure Phys `CNTP_*_EL0` **`INTID 18`**, Virtual `CNTV_*_EL0` **`INTID 19`**, Hyp `INTID 16`
- **Persistent Telemetry:** `ramoops` at `0xffec7000` (1 MiB, `console-ramoops-0` at `0xfff47000`, `pmsg-ramoops-0` at `0xfff87000`), preserved across reboot via **PSCI 1.1 `SYSTEM_RESET2` (`0x8400_0012`)** warm reset.

## Bring-Up Milestones

| Milestone | Status on Real Hardware | Key Proof |
|---|---|---|
| **V2 (Slice 0)** | Verified on Duet 5 | First bare-metal Rust AArch64 boot, EL2->EL1 handoff, `apps_smmu` (`0x15000000`) probe, live framebuffer discovery (`0xfd617000`), `ramoops` warm-reset return |
| **V3 (OLED Bring-Up)** | Verified on Duet 5 | Power-cycled `PP3300_DX_EDP` (TLMM north 67 `0x03943000` off 550 ms -> on 550 ms), re-enabled DSI + MDP timing + `EL_ON3` (`0x03d0c000`), verified visible OLED output at `59.98 Hz` |
| **V4 (MMU + W^X + Normal-NC)** | **Verified on Duet 5** | Full 4 GiB stage-1 identity page tables, `SCTLR_EL1` `M+C+I+WXN`, unmapped 4 KiB stack guard, Normal-NC write-combining framebuffer: **`72.31×` faster full-screen fill (`111.91 ms -> 1.55 ms`, `646 FPS`, `5.36 GB/s`)** and `11.77 µs` worst-case 64×64 dirty-box update |
| **V5 (GICv3 IRQs + 60 Hz Animation)** | Building locally | GICv3 + `INTID 18` periodic timer interrupts (`WFI`), live 60 Hz tear-free animated rendering synchronized to MDP frame counter (`0x0ae6b8ac`) |

## V4 Measured Real-Silicon Numbers (`19.2 MHz` Hardware Timer)
Full verbatim log in [`evidence/v4-hardware-log.md`](evidence/v4-hardware-log.md).

| Benchmark | Measured Ticks | Real Time | Bandwidth / Rate |
|---|---:|---:|---|
| Full 1920×1080 fill (MMU off) | `2,148,614` (`0x20c906`) | `111.907 ms` | `8.94 FPS` (`74.12 MB/s`) |
| Full 1920×1080 fill (MMU on + Normal-NC) | `29,714` (`0x7412`) | `1.548 ms` | **`646.16 FPS` (`5.36 GB/s`, `72.31×` speedup)** |
| 60 Hz frame budget (`19.2 MHz / 60`) | `320,000` (`0x4e200`) | `16.667 ms` | `10.77×` headroom on full-screen fill |
| 64×64 dirty box (min / max of 60) | `222` / `226` | `11.56 µs` / `11.77 µs` | `0.0706%` of 60 Hz frame budget |
| 64×64 dirty box (total across 60 runs) | `13,332` (`0x3414`) | `0.694 ms` | `11.57 µs` average per 8,192-pixel update |
| OLED hold (`vcc.on=3`, `el.on=3`) | `130,560,186` (`0x7c830ba`) | `6.80001 s` | `408` frames = **`60.000 Hz`** (`hold_58_to_62hz=1`) |

## Directory Layout
- `v4/src/main.rs` — ARM64 Linux Image header, position-independent EL2->EL1 entry, VBAR_EL1 vectors, Coreboot/FDT checks, `ramoops` writer, PSCI warm reset
- `v4/src/mmu.rs` — 4 KiB-granule 0..4 GiB identity page table builder + independent full-table auditor (W^X, stack guard, Device-nGnRnE / Normal-WB / Normal-NC)
- `v4/src/arch.rs` — Cache maintenance (`dc ivac` / `ic iallu` / `tlbi vmalle1` / `dc civac`), `MAIR_EL1=0x44ff00`, `TCR_EL1=0x80a03520`, `SCTLR_EL1` activation & teardown, `AT S1E1R/W` live walk verification
- `v4/src/bench.rs` — Isolated MMU-off vs Normal-NC full-screen fill and 60-iteration 64×64 dirty-rectangle benchmarks
- `v4/src/board.rs` — Strict Homestar FDT validator (board-id, sku-id, coreboot table, ramoops layout, PS8640 bridge, ATNA33XC20 OLED, GPIOs 12 & 67)
- `v4/src/screen.rs` — Safe OLED power-cycle, MDP/DSI timing start, 60 Hz hold measurement, and clean shutdown sequence
- `v4/checks/` — 29 host unit tests (`mmu_tests.rs`, `bench_tests.rs`, `tests.rs`)
- `v4/tools/pack.sh` — Reproducible LZ4 + FIT (`mkimage`) + `futility vbutil_kernel` ChromeOS `.kpart` packager
