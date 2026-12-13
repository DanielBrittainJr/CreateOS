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
| **V5 (GICv3 IRQs + 60 Hz Animation)** | **Verified on Duet 5** | ARM GICv3 + `sc7180` custom `INTID 18` 100 Hz timer interrupts (**`933` total IRQs, `0` spurious, `0` missed, `2.40 µs` jitter**) running live alongside **`360/360` tear-free 60 Hz animated OLED frames** (`76.61 µs` worst-case draw, `anim_end_line_max = 6`, `0` missed vblanks, `0` late draws) |
| **V6 (8-Core SMP + SGI + `WFI`)** | **Verified on Duet 5** | **All `8/8` Kryo 468 cores online** (`6` Silver `0x51df805e` + `2` big Gold `0x51ff804f`), real `WFI` sleep (`0.47 µs` wake, `0` jitter), `28/28` inter-core SGI round-trips (`1.88–3.02 µs`), **`0.796 ms` 8-core 1080p fill (`10.42 GB/s`, `3.45×` over 1-core)**, `360/360` 8-lane live 60 Hz OLED animation (`2,880` lane updates, `0` missed, `1,041` total IRQs), `7/7` secondaries confirmed `OFF` via `PSCI_AFFINITY_INFO` |
| **V7 (EL0 User-Space + Syscalls)** | **Verified on Duet 5** | Unprivileged ARM64 `EL0` isolation (`AP` + `PXN` + `UXN` + `AT S1E0`, `cntkctl=0`), **`104.2 ns` min / `177.4 ns` avg `SVC #0` syscalls** (`64/64`), **4/4 real hardware break-out attacks trapped** (`EC=0x24`, `0x24`, `0x20`, `0x00`), **`360/360` live 60 Hz EL0 OLED frames** (`558.7 µs` avg 1 MiB `SYS_PRESENT` incl. readback, `0` missed, `0` late, scanline `<= 66`), `3` live EL0 timer preemptions (`934` total IRQs), `60.000 Hz` hold |
| **V8 (Multi-Process 8-Core SMP + ASIDs)** | **Verified on Duet 5** | 3-ASID multi-process W^X MMU (`nG=1` on all process leaves, 10 invalid guards), **6/6 hardware attacks trapped** (incl. bidirectional cross-process `ASID 1 <-> ASID 2` spying with **no TLB flush**), **`127` real 100 Hz timer-preemptive switches** + `64/64` kernel IPC round-trips, **all `8/8` Kryo 468 cores online & verified in EL0 (`0xff`)**, **`360/360` genuinely overlapping Silver (`cpu0`) + big Gold (`cpu6`) 60 Hz OLED frames** (`360` live SGIs, `360` live IPC tokens, `572.3 µs` avg 1 MiB present, `0` missed, `0` late, `1,062` IRQs), `7/7` secondaries `OFF`, `60.000 Hz` hold |
| **V9 (Live Block IR v1 VM + PC = ARM64 SHA-256)** | **Verified on Duet 5** | Executes two unmodified CreateOS Block Language v1 programs (`blackhole_q16.block` on Silver `cpu0` `ASID 1` + `bouncing_ball_q16.block` on big Gold `cpu6` `ASID 2`) via lowered `Block IR v1` bytecode inside isolated `EL0` sandboxes with atomic `BeatPublisher` commit/withhold and incremental SHA-256: **exact bit-for-bit cryptographic SHA-256 match to Windows x86-64 (`verified/block_ir_v1.rs`) across all 360 beats** (`4.19 µs` avg/beat Silver, `2.54 µs` avg/beat Gold), `beat_withhold_ok=1` (fuel + OOB), `6/6` hardware traps, `127` timer switches, `8/8` EL0 cores, `360/360` overlapping 60 Hz OLED frames (`0` missed, `0` late, scanline `<= 91`), live OLED `PC=ARM64` proof photos |

## V9 Measured Real-Silicon Numbers (`19.2 MHz` Hardware Timer)
Full verbatim log & live OLED proof photos in [`evidence/v9-hardware-log.md`](evidence/v9-hardware-log.md) and [`evidence/v9-oled-proof/`](evidence/v9-oled-proof/).

| Test | Measured on Real Duet 5 | Meaning |
|---|---:|---|
| `blackhole_q16.block` (`ASID 1`, Silver `cpu0`) | **`cf6d486e...ae0ca7d5`** (`blackhole_pc_match=1`) | **Exact 360-beat SHA-256 match to Windows x86-64** (`92,160` B, 60 IR ops/beat, 6 captures `0xf5`, **`4.06–4.79 µs`, `4.19 µs` avg/beat**) |
| `bouncing_ball_q16.block` (`ASID 2`, Gold `cpu6`) | **`bcfc718c...002fad6e`** (`balls_pc_match=1`) | **Exact 360-beat SHA-256 match to Windows x86-64** (`69,120` B, 37 IR ops/beat, 37 bounces `0xff`, **`2.50–5.57 µs`, `2.54 µs` avg/beat**) |
| Atomic `BeatPublisher` Withhold Controls | `beat_withhold_ok=1` (`fuel` + `oob`) | Fuel exhaustion (3 ops / 11 steps) and OOB region (0 ops / 0 steps) both withheld cleanly with `version=0`, `cursor=0` |
| 3-ASID `AT` + W^X Audit & 6/6 Hardware Traps | `wx_audit=1`, `faults_contained=6`, `sentinels_ok=1` | Kernel/FB/W^X/Sysreg + bidirectional `ASID 1 <-> ASID 2` traps with **no TLB flush** (`at_a0/a1/a2_ok=1`) |
| Preemptive Multitasking + IPC + 8-Core EL0 | `127` timer switches, `64/64` IPC, `8/8` EL0 (`0xff`) | 6 Silver (`0x51df805e`) + 2 Gold (`0x51ff804f`), `28/28` SGI pings (`1.82–2.81 µs`), `188` live EL0 IRQs |
| Simultaneous Silver + Gold 60 Hz OLED | **`360 / 360` frames** (`overlapping_calls=360`) | `0` missed vblanks, `0` late draws, scanline `<= 91`, `572.93 µs` avg 1 MiB present (`567.76–583.75 µs`), live `PC=ARM64` OLED photo |
| Teardown & Return | `7 / 7` secondaries `EXIT_CLEAN` + `PSCI_AFFINITY_INFO=OFF` | `1,062` total IRQs (`0` missed/spurious), `60.000 Hz` hold (`408` frames / `6.8000 s`), `CREATEOS_DUET5_V9_RETURN` in `10.901 s` |

## V8 Measured Real-Silicon Numbers (`19.2 MHz` Hardware Timer)
Full verbatim log in [`evidence/v8-hardware-log.md`](evidence/v8-hardware-log.md).

| Test | Measured on Real Duet 5 | Meaning |
|---|---:|---|
| 3-ASID `AT` + W^X Audit (`nG=1`) | `wx_audit=1`, `at_a0/a1/a2_ok=1`, `at_audit=1` | Kernel (`ASID 0`), Proc A (`ASID 1`), and Proc B (`ASID 2`) verified live with 10 unmapped guard pages |
| 6/6 Hardware Fault Containment | `faults_contained=6`, `isolation_ok=1`, `sentinels_ok=1` | Kernel read, OLED FB write, W^X exec, `SCTLR_EL1` read, AND bidirectional **`ASID 1 <-> ASID 2` cross-process access trapped with no TLBI** |
| Preemptive Multitasking + IPC (`cpu0`) | **`127` real timer switches**, **`64/64` IPC round-trips** | Real 100 Hz `INTID 18` IRQs switched full user state + `TTBR0_EL1` (`1.270 s`, exits `0x11` & `0x22`, `sched_ok=1`) |
| 8-Core Kryo 468 SMP + All-Core EL0 | **`8 / 8` cores online & EL0-verified (`0xff`)** | 6 Silver (`0x51df805e`) + 2 big Gold (`0x51ff804f`), `28/28` SGI pings (`1.93–3.02 µs`), all 8 cores ran real EL0 + `SVC` |
| Simultaneous Silver + Gold 60 Hz OLED | **`360 / 360` frames** (`overlapping_calls=360`) | Proc A (`cpu0` Silver) + Proc B (`cpu6` Gold, `360` live SGIs & IPC tokens) overlapped on **every frame**; `0` missed, `0` late, scanline `<= 76`, `572.3 µs` avg present |
| Teardown & Return | `7 / 7` secondaries `EXIT_CLEAN` + `PSCI_AFFINITY_INFO=OFF` | `1,062` total IRQs (`0` missed, `3.33 µs` jitter), `60.000 Hz` OLED hold, `CREATEOS_DUET5_V8_RETURN` in `10.902 s` |

## V7 Measured Real-Silicon Numbers (`19.2 MHz` Hardware Timer)
Full verbatim log in [`evidence/v7-hardware-log.md`](evidence/v7-hardware-log.md).

| Test | Measured on Real Duet 5 | Meaning |
|---|---:|---|
| Dual-Privilege `AT` + W^X Audit | `wx_audit=1`, `at_audit=1`, `cntkctl=0` | All 19 regions verified via `AT S1E1R/W` & `AT S1E0R/W`; both kernel & user 4 KiB guards unmapped (`0`) |
| `SVC #0` Round-Trip (`64` pings) | **`104.2 ns` min / `177.4 ns` avg** / `1.82 µs` max | `~5.6M` syscalls/sec on 1 Silver Kryo 468 core (`2` ticks min, `3.41` ticks avg, exit `0x5a`) |
| Rogue 1 (`rogue_kread`) | `EC=0x24`, `ESR=0x9200000f`, `FAR=0x80000000` | Kernel memory read trapped at L3 in hardware; kernel kept running (`contained=1`) |
| Rogue 2 (`rogue_mmio_fb`) | `EC=0x24`, `ESR=0x9200004f`, `FAR=0xfd617000` | Direct OLED framebuffer write trapped at L3 in hardware (`contained=1`) |
| Rogue 3 (`rogue_wx_exec`) | `EC=0x20`, `ESR=0x8200000f`, `ELR=FAR=0x8004e000` | Execution of writable user canvas (`UXN=1`) trapped in hardware (`contained=1`) |
| Rogue 4 (`rogue_priv_sysreg`) | `EC=0x00`, `ESR=0x02000000`, `ELR=0x8000d080` | `mrs x0, sctlr_el1` from EL0 trapped in hardware (`contained=1`) |
| Live EL0 60 Hz OLED App | **`360 / 360` frames** (`el0_app_exit=0`) | `0` missed vblanks, `0` late draws, finished by **scanline `66`**, `558.71 µs` avg 1 MiB `SYS_PRESENT` (`1.88 GB/s` net incl. readback) |
| Live EL0 Timer Preemption | **`el0_irq_count=3`** (`el0_stream_irqs=3`) | Real 100 Hz `INTID 18` IRQs interrupted EL0 via `VBAR+0x480` & resumed cleanly (`934` total IRQs, `0` missed, `2.40 µs` jitter) |
| OLED Hold & Return | `408` frames in `6.8000 s` = **`60.000 Hz`** | `v7_result=sequence_complete`, `irq_shutdown_ok=1`, `CREATEOS_DUET5_V7_RETURN` in `9.475 s` |

## V6 Measured Real-Silicon Numbers (`19.2 MHz` Hardware Timer)
Full verbatim log in [`evidence/v6-hardware-log.md`](evidence/v6-hardware-log.md).

| Test | Measured on Real Duet 5 | Meaning |
|---|---:|---|
| 8-Core PSCI SMP Bring-Up | **`8 / 8` cores online** (`0xff`), `PSCI 1.1` | 6 Silver (`0x51df805e`) + 2 Gold (`0x51ff804f`), all `EL2->EL1` + shared W^X MMU |
| Real `WFI` Sleep (`5 × 10 ms`) | `5 / 5` wakes, `9` ticks (`0.47 µs`) every sleep | `0` jitter, `0` spurious wakes (`wfi_ok=1`) |
| Inter-Core GICv3 SGI (`INTID 1/0`) | `28 / 28` round-trips (`1.88–3.02 µs`) | True `Aff1`-addressed SGIs across all 7 secondary cores |
| Full 1080p Fill (1-core vs 8-core) | `2.743 ms` (`3.02 GB/s`) → **`0.796 ms` (`10.42 GB/s`)** | **`3.45×` multi-core scaling**, `1,256 FPS` |
| Live 8-Core 60 Hz OLED Animation | **`360 / 360` frames** (`2,880` lane updates) | `0` missed vblanks, `0` late draws, `361.46 µs` max draw, scanline `<= 25` |
| Teardown & Return | `7 / 7` cores `EXIT_CLEAN` + `PSCI_AFFINITY_INFO=OFF` | `1,041` total IRQs (`0` missed), `60.000 Hz` OLED hold, `CREATEOS_DUET5_V6_RETURN` |

## V5 Measured Real-Silicon Numbers (`19.2 MHz` Hardware Timer)
Full verbatim log in [`evidence/v5-hardware-log.md`](evidence/v5-hardware-log.md).

| Test | Measured on Real Duet 5 | Meaning |
|---|---:|---|
| GICv3 + `sc7180` Timer PPI | `GICD=0x17a00000`, `GICR=0x17a60000`, `timer_intid=18` | Parsed & verified from live FDT (`gic_handoff_ok=1`) |
| 100 Hz Timer Proof (`20` IRQs) | `191,954..192,000` ticks (`9.9976..10.0000 ms`) | **`2.40 µs` jitter**, `irq_ok=1` |
| Total Hardware Interrupts | **`933`** (`600` during live animation) | `0` spurious, `0` unexpected, `0` missed, `irq_shutdown_ok=1` |
| Live 60 Hz Animated Frames | **`360 / 360`** in `5.9971 s` (`60.029 FPS`) | `0` missed vblanks, `0` late draws, finished by **scanline `6`** |
| Animated Frame Draw Time | `72.50 µs` min / `74.40 µs` avg / **`76.61 µs` max** | `0.460%` of `16.67 ms` 60 Hz budget (`Normal-NC` dirty-rect) |
| OLED Hold | `408` frames in `6.80000 s` = **`60.000 Hz`** | `v5_result=sequence_complete`, `CREATEOS_DUET5_V5_RETURN` |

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
- `v9/` — Latest verified build: live AArch64 `EL0` `Block IR v1` virtual machine (`src/block_vm.rs`) with exact 128-bit `Q16MulWide`, atomic double-buffered `BeatPublisher` + FIPS 180-4 `Sha256` (`src/beat.rs`, `src/program.rs`), lowered unmodified `blackhole_q16` & `bouncing_ball_q16` IR bytecode (`generated/`), 3-ASID 8-core SMP microkernel + dual-pane `CREATEOS V9` OLED compositor (`src/anim.rs`), and 100 host unit tests (`checks/`)
- `v8/` — Prior verified 3-ASID multi-process W^X MMU + 8-core SMP + 127 timer preemptions + kernel IPC build
- `v7/` — Prior verified single-core EL0 user-space isolation + `177.4 ns` `SVC` syscalls + 4 hardware-contained rogue probes
- `v6/` — Prior verified 8-core PSCI SMP (`src/smp.rs`, `src/dispatch.rs`), real `WFI` sleep + GICv3 SGI (`src/irq.rs`), and 8-lane parallel 60 Hz OLED renderer (`10.42 GB/s`, `1,256 FPS`)
- `v5/` — Prior verified single-core GICv3 `INTID 18` IRQ + live 60 Hz OLED animation build
- `v4/` — Prior verified MMU + W^X + Normal-NC write-combining benchmark (`72.31×` full-screen fill speedup)
- `evidence/` — Verbatim `console-ramoops-0` real-hardware logs (`v4-hardware-log.md` through `v9-hardware-log.md`) and live Duet 5 OLED proof photos (`v9-oled-proof/`)
