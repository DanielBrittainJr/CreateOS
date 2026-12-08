# M1b Security Hardware Report — MSI Stealth 16 Studio A13VG & QEMU

**Captured:** 2026-12-08 via strictly read-only [`probes/m1b_probe.rs`](../probes/m1b_probe.rs) (`sha256=acba95513844bd23804337a70678ac67e0a70dd2ed62039f1eef37f58970fd64`, 0 SIMD/x87, 0 banned priv ops).
**Raw bare-metal capture:** [`docs/raw/m1b-probe-out-laptop.txt`](raw/m1b-probe-out-laptop.txt) (`4,354 bytes`).

## 1. Key Silicon Facts & Design Implications

| Subsystem | MSI Stealth 16 Studio A13VG (`i7-13620H`) | QEMU (`q35`, `-cpu max`, `intel-iommu`) | Mandatory CreateOS v2 Design Constraint |
|---|---|---|---|
| **CPU / Microcode** | `CPUID.01 EAX=0xB06A2` (Raptor Lake), `UCODE=0x410E` | `CPUID.01 EAX=0x663` (TCG `max`) | Hardware supports all modern Intel isolation features. |
| **Address Widths** | **`phys_bits=39` (512 GiB), `virt_bits=48`, `LA57=0`** | `phys_bits=40`, `virt_bits=57`, `LA57=1` | 4-level paging (`PML4`); 39-bit max physical address (`< 512 GiB`). |
| **CPU Isolation Features** | `SMEP=1, SMAP=1, UMIP=1, PCID=1, INVPCID=1, PKU=1, CET_SS=1, FSGSBASE=1` | `SMEP=1, SMAP=1, UMIP=1, PKU=1, FSGSBASE=1` | Enable `SMEP+SMAP+UMIP+TSD` unconditionally; assert on boot. |
| **Speculation / MDS** | `MD_CLEAR=1, IBRS_IBPB=1, STIBP=1, L1D_FLUSH=1, SSBD=1`, `ARCH_CAP=0x88FD6B` (`RDCL_NO=1, IBRS_ALL=1, MDS_NO=1, TAA_NO=1, PSCHANGE_MC_NO=1, PBRSB_NO=0, SSB_NO=0`), `CPUID.7.2`: `PSFD=1, IPRED_CTRL=1, RRSBA_CTRL=1, BHI_CTRL=1` | `MD_CLEAR=0` (`VERW` still architectural no-op on `0x10`) | Keep uniform KPTI + `VERW` on Ring-3 return (`P1-1`), plus `SPEC_CTRL` options for future hardening. |
| **XSAVE / AVX2** | `AVX=1, AVX2=1, XSAVE=1, XCR0_MASK=0x207` (`x87\|SSE\|AVX\|PKRU`), `cur_sz=832`, `max_sz=2696`, `XSAVEOPT\|XSAVEC\|XSAVES` (`sub1_eax=0xF`) | `AVX=1, AVX2=1, XCR0_MASK=0x21F`, `cur_sz=576`, `sub1_sz=968` | Early integer-only Ring-3 keeps `CR0.EM=1, TS=1, CR4.OSFXSR=0, OSXSAVE=0` (`P0-3`); later AVX2 slice uses `XCR0=0x7` (832 B <= 1 page). |
| **Timer** | `TSC-Deadline=1`, `LAPIC=0xFEE0_0000`, `x2APIC=0` | `TSC-Deadline=0`, `LAPIC=0xFEE0_0000`, `x2APIC=0` | Bare metal uses LAPIC TSC-Deadline; QEMU TCG falls back to LAPIC one-shot. |
| **UEFI GDT & Selectors** | `CS=0x38` (slot 7), `DS=ES=FS=GS=SS=0x30`, `TR=0`, `GDTR lim=0x47`, `CR0=0x80010013`, `CR4=0x668` | Identical (`CS=0x38`, `DS..SS=0x30`, `lim=0x47`) | Two-step GDT load (`alias_slot=7` -> far jump `0x08` -> zero slots `>=7` -> `lim=55` -> `ltr 0x18` -> seal `.kgdt` `S_RO`). |
| **GOP Framebuffer** | **`1920x1200` (`ppsl=1920`), `fb_base=0x40_0000_0000` (256 GiB, `PDPT[256]`), `fb_size=0x8CA000` (8.79 MiB)** | `1280x800`, `fb_base=0x8000_0000` (2 GiB), `fb_size=0x3E8000` | **CRITICAL:** Kernel page tables MUST map `PDPT[fb_base >> 30]` (256 GiB on laptop!), not just `0..64 GiB`. |
| **Panel EDID** | **`1920x1200 @ 144.00 Hz`** (`pclk=389.38 MHz`, `2080 x 1300`) | `NOT_PRESENT` | Confirms native 144 Hz display for rate-agnostic `Rate::new(num, den)` beat scheduler. |
| **Intel VT-d (DMAR)** | **`HAW=39`, 2 DRHDs (`0xFED90000` iGPU, `0xFED91000` incl_all):** **BOTH `SAGAW=0x4` (bit 2 = 48-bit 4-level only per Intel VT-d §11.4.2)**, **`ECAP.C=0` (NON-COHERENT -> requires `CLFLUSH`)**, `QI=1, IR=1, EIM=1, PT=1`, **`GSTS.TES=1` ALREADY ENABLED BY BIOS** (`rtaddr=0x5db87000`, `0x5dae0000`, `TTM=00b` Legacy) | `HAW=48`, 1 DRHD (`0xFED90000`), `SAGAW=0x6`, `ECAP.C=0`, `QI=1, IR=1`, `GSTS.TES=0` | **CRITICAL:** confirms 48-bit 4-level VT-d (`SAGAW=0x4`, `AW=0b010`) + `SLLPS[0]=1` (2 MiB) + mandatory `CLFLUSH` (`ECAP.C=0`) + safe Legacy handover from BIOS-enabled `TES=1` after 256-bus PCI BME-off. |
| **PCIe ECAM (256 buses)** | `ECAM=0xC000_0000`, `26` functions across buses `0, 1, 3, 46, 47`; **`15` have `BME=1`**; **`00:20.3` (Intel Wi-Fi) has `MSI-X ENABLED` (`msix=2`)**; NVMe at `03:00.0` (`144d:a80a`, `BME=1`); Realtek NIC at `47:00.0` (`BME=1`); iGPU at `00:02.0` (`8086:a7a8`, `BME=1, MSI=1`) | `ECAM=0xE000_0000`, `6` functions (bus 0), `6` have `BME=1` | Confirms mandatory **256-bus** ECAM sweep clearing `CMD.BME`, `MSI`, and `MSI-X` (explicitly catching `00:20.3` Wi-Fi MSI-X and non-zero bus NVMe/NIC), followed by NVMe `CC.EN=0` and post-seal ECAM unmap. |
| **SMIs** | `MSR_SMI_COUNT=492` during UEFI boot | N/A (`hv=1`) | Option-A SMI blame (`MSR_SMI_COUNT` delta check) supported on real silicon. |

## 2. Two Live Discoveries That Prevented Bare-Metal Failures

1. **`GOP fb_base = 0x40_0000_0000` (256 GiB):** On MSI Stealth 16, UEFI places the framebuffer at `PDPT[256]`, well above `64 GiB`. Mapping only `0..64 GiB` would immediately `#PF` on the first framebuffer write. Every kernel/spike page-table builder must map the dynamic `PDPT[fb_base >> 30]` region (marked `WC` via `PAT1`).
2. **UEFI Pre-Boot DMA Protection (`GSTS.TES=1`) + `00:20.3` Active MSI-X:** Both VT-d engines enter OS boot with `TES=1` already active and `ECAP.C=0` (non-coherent), and Intel Wi-Fi (`00:20.3`) has `MSI-X` already enabled. Slice 3/4 DMA hardening must sweep all 256 PCIe buses to clear `BME`, `MSI`, and `MSI-X`, flush all VT-d descriptor caches with `CLFLUSH`, and safely reprogram `RTADDR` + `QI` + `IRTA` from an already-`TES=1` initial state.

## 3. Slice 2 Part 2B — Uniform Ring-3 KPTI & Exit-by-Fault Silicon Spike Results

**Image:** [`probes/ring3_spike.rs`](../probes/ring3_spike.rs) (`sha256=bc6338deb8fe28ff7464aa84f9ad47f781fbb981b3f203cf87ee49047223fc73`, `52,224 bytes`).
**M0 Binary Gates:** `0` disallowed SIMD/x87 ops, `0` banned privileged ops, `.kpti = 458 B <= 4,096 B`, `1` `.pdata` fn (`max = 760 B <= 4,096 B`), `__CxxFrameHandler3` stripped.

| Check | QEMU (`q35`, `-cpu max`, `intel-iommu`) | MSI Stealth 16 (`i7-13620H`, Raptor Lake) |
|---|---|---|
| **T1 — Two-Step GDT Seal & 7-Page KPTI** | **PASS** (`gdt_lim=55, tr=0x18, ss=0, .kpti=458B, smep=1, smap=1, umip=1`) | **PASS** (`pass_mask` bit 0 = `1`, `kpti_ok=1`, `.kgdt`/`.kidt` `S_RO` under `CR0.WP=1`) |
| **T2 — Exit-by-Fault `0x80_0000_0000` + `VERW`** | **PASS** (`vec=14, err=0x14, rip==cr2==0x80_0000_0000, cs=0x33, rax=2042`) | **PASS** (**`tsc_noverw = 4,337` cycles, `tsc_verw = 4,390` cycles -> `VERW` overhead = `+53` cycles / `~18 ns`**) |
| **T3 — `std; ret` (`P0-1`) -> `cld; clac`** | **PASS** (`user_df=1, r0_df=0, r0_ac=0, r0_if=0`) | **PASS** (`pass_mask` bit 2 = `1`) |
| **T4 — Hostile Kernel Read** | **PASS** (unmapped secret `#PF 0x04`, KPTI `.kgdt` `#PF 0x05`) | **PASS** (`pass_mask` bit 3 = `1`) |
| **T5 — Hostile `cli` & `rdtsc` (`CR4.TSD=1`)** | **PASS** (`cli_vec=13, rdtsc_vec=13`) | **PASS** (`pass_mask` bit 4 = `1`) |
| **T6 — Hostile `movaps` (`CR0.EM=1, TS=1, OSFXSR=0`)** | **PASS** (`sse_vec=6` `#UD`) | **PASS** (`sse_vec=6` `#UD` confirmed on Raptor Lake) |
| **T7 — Hostile `syscall` (`EFER.SCE=0`)** | **PASS** (`syscall_vec=6` `#UD`) | **PASS** (`pass_mask` bit 6 = `1`) |
| **T8 — `jmp $` Preempt + Rust EOI (`IF=0`) + `SS=0` Idle** | **PASS** (`preempt_vec=32, idle_vec=32, tsc_dl=0, spurious=0`) | **PASS** (**`tsc_dl=1` LAPIC TSC-Deadline confirmed on silicon**, `pass_mask` bit 7 = `1`) |
| **Optical Telemetry Verification** | Serial `=== SPIKE_RING3_ALL_8_PASS ===` | Decoded from [`docs/raw/ring3-spike-laptop-optical-f22.jpg`](raw/ring3-spike-laptop-optical-f22.jpg): `b0=0xFF, b1..b2=0x10F1 (4337), b3..b4=0x1126 (4390), b5=0x36 (sse=6, tdl=1, kpti=1), b6=0xBA` — **exact 8-bit XOR checksum match (`0xBA`)**, clean `0xCF9` reboot back to Windows. |