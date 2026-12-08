# CreateOS v2 — M1 Real Hardware Report (MSI Stealth 16 Studio A13VG) — COMPLETE

**Measured:** 2026-12-08  
- **Part A (Windows read-only probe):** MSI Stealth 16 Studio A13VG — raw dumps `docs/raw/laptop-acpi-dump.txt`, `docs/raw/laptop-cpuid-dump.txt`
- **Part B (Bare-metal UEFI Ring-0 probe via USB ESP `EFI/BOOT/BOOTX64.EFI`):** M0-gated (`0` SSE/AVX/x87 ops, max `.pdata` frame `616 B <= 4096 B`, SHA-256 `67E5D57E2CA1E0D651DF65C117E426C11993EE5F9D2ABBF1207EF00787F0CF8E`), booted via one-shot UEFI bootsequence, logged to USB ESP `m1-probe-out.txt` (`1852` bytes), auto-rebooted back to Windows — raw dump `m1-probe-out-laptop.txt`

**Status:** M1 baseline hardware characterization complete.

---

## 1. Platform & Firmware State `[Measurement]`
- **Model:** MSI Stealth 16 Studio A13VG (`BIOS E15F2IMS.10D`, `2023-08-07`)
- **Secure Boot:** `False` (OFF)
- **Windows VBS / Hyper-V:** `VBS Status = 2 (Running)`, `HypervisorPresent = True` -> confirms bare-metal UEFI runs are mandatory for TSC/margin measurements (never trust Windows TSC timing under VBS).
- **Bare-Metal UEFI USB Boot Loop Verified:** FAT32 USB ESP supports unattended one-shot UEFI boot-next sequencing, UEFI `SimpleFileSystem` log write-back, and cold reset return to Windows in ~60–75 s.

## 2. CPU, TSC & Core Topology `[Measurement]`
- **CPU:** `GenuineIntel`, Family `0x6`, Model `0xBA` (Raptor Lake-H i7-13620H), Stepping `2`, `max_leaf = 0x20`, `hv = 0` on bare metal.
- **Capabilities:** `inv_tsc = 1`, `tsc_deadline = 1`, `x2apic = 1`, `avx2 = 1`, `hybrid = 1`, **`rdt_a_cat = 0` (Intel CAT NOT supported — permanently ruled out)**.
- **Exact TSC Crystal Frequency (CPUID Leaf `0x15`):**
  - `crystal_hz = 38,400,000`, `numer = 152`, `denom = 2` (`CPU_LEAF16: base = 2900 MHz, max = 4900 MHz, bus = 100 MHz`)
  - **Exact TSC rate = `2,918,400,000 Hz` (2.9184 GHz)**
  - **Exact 60 Hz beat = `48,640,000` ticks** (exact integer, zero remainder)
  - *(Cross-check: UEFI `BS.Stall(1_000_000)` measured `3,003,688,976`–`3,004,276,442` TSC ticks = ~2.9% slow drift; never use `BS.Stall` for TSC calibration, always use CPUID Leaf `0x15`.)*
- **Exact P-Core / E-Core Map (CPUID Leaf `0x1A`):**
  - **6 P-cores (12 threads, `0x40000001`):** APIC IDs `0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 41` — **BSP (APIC ID `0`) is a P-core.**
  - **4 E-cores (4 threads, `0x20000001`):** APIC IDs `48, 50, 52, 54`.

## 3. Bare-Metal UEFI Handoff CPU & APIC State `[Measurement]`
Captured in Ring 0 before `ExitBootServices` (read-only):
- **`CR0 = 0x80010013`:** `PE=1, MP=1, EM=0, TS=0, ET=1, WP=1, PG=1` (`NE=0`)
  - **Design impact for M2a/M2b:** **`CR0.WP = 1` is ALREADY ON at UEFI handoff** — validates the fixed boot rule (never write read-only pages before `CR3` switch; explicitly verify/enforce `CR0.WP = 1` after `CR3` load). Set `CR0.NE = 1` when configuring FP/SIMD state.
- **`CR3 = 0x5C001000`** (4-level paging).
- **`CR4 = 0x00000668`:** `PGE=0, OSFXSR=1, OSXMMEXCPT=1, LA57=0, OSXSAVE=0, SMEP=0, SMAP=0, CET=0, PKS=0, FRED=0`
  - **Design impact:** **`LA57=0, CET=0, PKS=0, FRED=0`** — clean baseline, no 5-level paging or surprise shadow-stack/FRED extensions enabled. `PGE/SMEP/SMAP/OSXSAVE` are OFF at handoff and must be explicitly configured in M2a/M3.
- **`EFER = 0x00000D00`:** `SCE=0, LME=1, LMA=1, NXE=1` (`NXE` is already ON at handoff).
- **`RFLAGS = 0x206`:** `IF=1` (interrupts enabled at handoff -> `cli` mandatory after `ExitBootServices`).
- **`GDTR` / `IDTR`:** `GDTR base=0x67BBD000 lim=0x47`, `IDTR base=0x5F36F018 lim=0xFFF`.
- **`PAT = 0x0007040600070406`:** `[0:WB 1:WT 2:UC- 3:UC 4:WB 5:WT 6:UC- 7:UC]` (Intel reset default).
  - **Design impact:** **No `WC` (Write-Combining) PAT slot exists at UEFI handoff.** M2b must program `PAT1 = 0x01 (WC)` following Intel SDM Vol. 3 §12.12.4 cache/TLB flush discipline to map GOP as `WC`.
- **`IA32_APIC_BASE = 0xFEE00900`:** `base = 0xFEE00000, BSP = 1, x2APIC = 0, EN = 1` (classic xAPIC MMIO mode at handoff).
- **Read-Only LAPIC Timer State:** `SVR = 0x10F`, `LVT_TIMER = 0x20005` (**unmasked periodic timer on vector `0x05`**), `INIT_CNT = 0xFFFFFFFF`, `DIV_CFG = 0x0`.
  - **Design impact:** Confirms UEFI leaves an active periodic LAPIC timer running -> M2a MUST mask all LVT entries + drain stale IRR (`sti; nop; cli` after masking) before arming TSC-Deadline 60 Hz beats.

## 4. Bare-Metal GOP Framebuffer & UEFI Memory Map `[Measurement]`
- **GOP Framebuffer:**
  - `fb = 0x40_0000_0000` (**256 GiB physical address — above 4 GiB**)
  - Default boot mode: `mode = 2/8`, `800x600`, `ppsl = 800`, `fmt = 1` (`PixelBlueGreenRedReserved8BitPerColor`), `size = 0x1D4C00` (1.83 MiB). *(8 GOP modes available; higher-res modes e.g. `1920x1200` / `2560x1600` share base `0x40_0000_0000`.)*
  - **Design impact for M2b:** Static 4-level page table MUST map the GOP physical window at `0x40_0000_0000` (fits inside the first 512 GiB PML4 entry AND inside Intel VT-d's 39-bit HAW = 512 GiB).
- **UEFI `GetMemoryMap`:**
  - `entries = 69`, `desc_size = 48`, `ver = 1`, `max_end = 0x8_8BC0_0000` (~34.18 GiB), `unknown_types = 0`.
  - **Largest contiguous `EfiConventionalMemory` (type 7):** `base = 0x1_4002_1000`, `7,650,271` pages (**~29.18 GiB contiguous RAM**).
  - **Total `EfiConventionalMemory` (type 7):** `7` regions, `8,283,191` pages (~31.60 GiB).
  - **All types seen (`type:count/pages`):** `0:9/60097`, `1:1/33`, `3:19/3806`, `4:23/24306`, `5:1/153`, `6:1/13437`, `7:7/8283191`, `9:1/282`, `10:1/327`, `11:6/69652`.
  - **Design impact:** Only 69 descriptors (well under 512 cap), zero unexpected memory types, and every physical address on the entire laptop (`RAM`, `LAPIC`, `IOAPIC`, `ECAM`, `DMAR`, `RMRR`, `GOP`) sits inside `0..512 GiB` (`< 2^39`).

## 5. Bare-Metal `MSR_SMI_COUNT` (`0x34`) & Pause Measurement `[Measurement]`
- **`MSR_SMI_COUNT` (`0x34`) is readable on bare metal.**
- **Baseline count after BIOS POST:** `502`.
- **3-second `BS.Stall` window:** `smi_delta = 0, 0, 0` (**0 SMIs in 3 s**).
- **2-second continuous `RDTSC` spin window (`5,836,800,036` cycles = `2.0000 s`):**
  - **`smi_delta = 0`**, **`max_smi_gap_tsc = 0`** (**0 SMIs observed across the 5-second sample window**)
  - Worst single pause with UEFI `IF=1` active: `max_gap_tsc = 212,942` cycles = **`72.97 µs`** (`gt100us = 0`, `gt1ms = 0`, `gt10us = 1975` ≈ 1 kHz UEFI timer tick).
- **Design impact:** Zero SMIs occurred during the 5-second idle measurement window (note: 5 seconds is a short baseline sample, not a long-duration guarantee). Still keep `MSR_SMI_COUNT` bracketing around block execution so thermal/AC/hotkey SMIs are accurately attributed to `"machine"` rather than falsely quarantining a block.

## 6. Intel VT-d / IOMMU (`ACPI DMAR`, 136 bytes) — Confirmed Identical in Windows & Bare-Metal UEFI `[Measurement]`
- **Status:** Present and enabled by firmware.
- **Host Address Width (`HAW`):** **`39-bit`** (`MGAW=39`); however `CAP.SAGAW = 0x4` (bit 2 per Intel VT-d §11.4.2) supports **4-level 48-bit** SLPT only (`AW=0b010`), NOT 3-level 39-bit! *(Confirmed by raw capture `cap=0x01c0000c40660462` in `docs/raw/m1b-probe-out-laptop.txt` and `verified/vtd.rs::select_agaw_levels`.)*
- **Flags:** `0x5` (`INTR_REMAP = 1`, `X2APIC_OPT_OUT = 0`, `DMA_CTRL_PLATFORM_OPT_IN = 1`).
- **DRHD #0 (`0xFED90000`, `INCLUDE_PCI_ALL = 0`):** Scoped **exclusively** to `PCI_Endpoint 00:02.0` (Intel UHD Graphics).
- **DRHD #1 (`0xFED91000`, `INCLUDE_PCI_ALL = 1`):** Covers **all other PCI devices** (Samsung PM9A1 NVMe, RTX 4070, xHCI/USB, Wi-Fi, etc.), plus IOAPIC (`00:1e.7`) and HPET (`00:1e.6`).
- **RMRR:** **`0x70000000..=0x743FFFFF` (`68.00 MiB`)** scoped **exclusively** to `00:02.0` (Intel UHD Graphics).
- **Direct consequence for M3b:**
  - `DRHD #1 (0xFED91000)` locks out **every non-graphics PCI device** with an empty/zero-permission translation table (deny-all DMA lockdown).
  - `DRHD #0 (0xFED90000)` only needs a static identity map for `00:02.0`'s `RMRR` (`0x70000000..=0x743FFFFF`) to keep the laptop display scanout active. *(Note: GOP framebuffer `0x40_0000_0000` is a PCI MMIO BAR target on `00:02.0` backed by stolen/graphics aperture; M3b will verify whether `00:02.0` scanout uses only RMRR or also requires mapping any other aperture on `DRHD #0`.)*

## 7. Interrupt Controllers & PCIe (`ACPI MADT` & `MCFG`) — Confirmed Identical in Windows & Bare-Metal UEFI `[Measurement]`
- **PCIe ECAM (`MCFG`):** `base = 0xC0000000`, `seg = 0`, `bus = 0..255`.
- **LAPIC (`MADT`):** `LAPIC_BASE = 0xFEE00000`, `flags = 0x1` (`PCAT_COMPAT = 1`, legacy 8259 PIC present -> masking mandatory), `16` enabled LAPICs, `0` x2APIC entries.
- **IOAPIC (`MADT`):** `id = 2`, `base = 0xFEC00000`, `gsi_base = 0`.
- **LAPIC NMI:** `LINT1` on all CPUs.
