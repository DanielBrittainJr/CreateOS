<img src="docs/assets/createos-blackhole.webp" alt="" />

<p align="center"><sub><em>Rendered during boot in CreateOS v1.</em></sub></p>

<img src="docs/assets/createos-banner.png" alt="" />

**CreateOS** is a human-first, agent-first operating system foundation — designed from first principles to be fast, non-arbitrary, and backed by mathematical proofs ([Verus](https://github.com/verus-lang/verus)) that guarantee what can and cannot be permitted.

Milestone 1 is a bare-metal x86-64 microkernel written in Rust (not a general-purpose OS yet) that boots on real Intel hardware, locks down the machine, and runs isolated code on deterministic 60 Hz and 144 Hz beats.

> "What can be guaranteed should be guaranteed. What must be measured should be measured. What remains unknown should be explicit." — [*Correct at Construction*](https://github.com/DanielBrittainJr/correct-at-construction)

**Jump to:** [At a Glance](#at-a-glance) · [Why CreateOS Exists](#why-createos-exists) · [Real Hardware](#running-on-real-hardware) · [How It Works](#how-it-works) · [Walk Through the Code](#walk-through-the-code) · [Works Today](#works-today-vs-still-ahead) · [Guarantees](#where-the-guarantees-stop) · [Run the Proofs](#run-the-proofs) · [Deep Docs](#deep-docs)

<a id="at-a-glance"></a>

<details>
<summary><strong>At a Glance</strong> — 561 Verus proofs, real laptop silicon, 25 break-in tests, zero dependencies</summary>

| Property | Milestone 1 Status |
|---|---|
| **Math Proofs** | **561** Verus proofs across 10 crates (`0` errors, `0` proof shortcuts, `0` caller assumptions) |
| **Real Hardware** | Booted and verified on an Intel i7-13620H laptop (MSI Stealth 16) + **7/7** emulator boots |
| **Break-In Tests** | **25** hostile test payloads, **6** planted kernel faults, and **19** build-gate break-in tests |
| **Zero Dependencies** | Pure-Rust build engine — `0` crates.io packages, `0` Python or shell scripts |

</details>

<a id="why-createos-exists"></a>

<details>
<summary><strong>Why CreateOS Exists</strong> — from a game, to a game engine, to an operating system</summary>

> **How do I make it impossible for the agent to make mistakes regardless of intelligence?**

I started out trying to build a game. That turned into a game engine, which turned into an operating system.

The whole time I was chasing one idea: AI agents were already smart enough — they just needed environments that enabled them, that *empowered* them to freely create and innovate without making mistakes, the same way real people do. During my engine rewrite I discovered you can design a codebase whose *structure* prevents mistakes on its own — no brittle rules or code conventions you have to remember and constantly worry about.

Along the way I learned something I never expected: math is the most powerful thing in the universe, because it can actually give us *guarantees* — and as a programmer, I love that. I used to think formal verification was out of reach, so diving into it over these last six months has been genuinely transformative.

Put those two together and you get the goal of CreateOS: the opposite of a pile of rules — an environment that empowers both people and agents to build freely, without worrying about a house of cards underneath. (The full philosophy is in [Correct at Construction](https://github.com/DanielBrittainJr/correct-at-construction).)

</details>

<a id="running-on-real-hardware"></a>

<details>
<summary><strong>Running on Real Hardware</strong> — USB boot and webcam optical barcode on an MSI Stealth 16</summary>

![CreateOS running on an MSI Stealth 16 laptop displaying its checksummed optical telemetry barcode](docs/raw/cut8-laptop-optical-s191.jpg)

Modern laptops don't have serial ports. CreateOS boots from USB on a real MSI Stealth 16, locks down the hardware, runs 25 hostile breakout tests and timed 60/144 Hz loops, and paints a green screen with a checksummed barcode for a webcam to read (`12/12` frames identical) before rebooting cleanly back to Windows.

Links: [bare-metal telemetry decode](docs/raw/cut8-laptop-telemetry-decode.txt) · [first laptop boot milestone](https://github.com/DanielBrittainJr/createos-boot)

</details>

<a id="how-it-works"></a>

<details>
<summary><strong>How It Works</strong> — 3-layer Rust architecture, dual isolation walls, and 4 core ideas</summary>

```mermaid
flowchart TD
    L3["Boot Entry (32 lines)"] --> L2["Safe Kernel Core (0 unsafe code)"]
    L2 --> L1["Hardware Layer (isolated unsafe)"]
    L1 --> L0["Math Proofs (7 Verus crates)"]

    U["Untrusted Code"] --> W1["Wall 1: Verified Code Inspector"]
    W1 --> W2["Wall 2: CPU & Memory Sandbox"]
    W2 --> S["60 / 144 Hz Beat Scheduler"]
```

- **Proofs you can't misuse:** Public functions in all 10 verified crates allow *zero* preconditions — buggy unverified callers cannot break a proof.
- **Boot order as a compile error:** Each hardware lockdown step consumes the previous one in [`kernel/core/src/boot.rs`](kernel/core/src/boot.rs) — skip or reorder a step and it won't compile.
- **Every catch becomes a permanent wall:** After a review found a `ret` stack-hijack trick, `ret` was banned completely in [`verified/validator.rs`](verified/validator.rs) (only an explicit `ud2` trap exit is allowed), and bad hot-swaps are proved to leave running code untouched.
- **Measured on real silicon first:** Probing a real laptop caught a 256 GB screen address, half-configured firmware DMA protection, and active Wi-Fi interrupts that emulators hide.

</details>

<a id="walk-through-the-code"></a>

<details>
<summary><strong>Walk Through the Code</strong> — follow execution step by step from power-on to the beat loop</summary>

Follow execution from power-on to the timed beat loop, file by file:

| Step | What happens | Read next |
|---|---|---|
| **1. Power-on handoff** | UEFI jumps into a 32-line entry point, grabs a single-use boot handle, and hands off immediately to safe Rust. | [`kernel/src/main.rs`](kernel/src/main.rs) |
| **2. Ordered boot sequence** | Drives every lockdown phase in order (`UefiBoot -> ... -> KernelRuntime`); Rust's type system makes skipping a step a compile error. | [`kernel/core/src/boot.rs`](kernel/core/src/boot.rs) |
| **3. Hardware lockdown (HAL)** | The only crate allowed `unsafe` or assembly: sets up page tables, switches to a guarded kernel stack, quiets PCIe/NVMe, locks Intel VT-d DMA, and builds user sandboxes. | [`kernel/hal/src/uefi.rs`](kernel/hal/src/uefi.rs) -> [`paging.rs`](kernel/hal/src/paging.rs) -> [`pci.rs`](kernel/hal/src/pci.rs) -> [`iommu.rs`](kernel/hal/src/iommu.rs) -> [`kpti.rs`](kernel/hal/src/kpti.rs) |
| **4. Verified rules & code inspector** | Pure 0-precondition Verus crates called by the kernel: memory-map rules, VT-d table encoders, and the x86-64/AVX2 machine-code inspector. | [`verified/boot_guards.rs`](verified/boot_guards.rs) · [`cap_pt.rs`](verified/cap_pt.rs) · [`vtd.rs`](verified/vtd.rs) · [`validator.rs`](verified/validator.rs) |
| **5. Hostile breakout & live-swap tests** | Runs 25 hostile payloads inside an isolated sandbox and proves rejected hot-swaps leave running code untouched. | [`kernel/core/src/selftest.rs`](kernel/core/src/selftest.rs) |
| **6. Timed 60 / 144 Hz beat pipeline** | Runs isolated Producer -> Consumer domains on fixed beats under the proved DAG scheduler, blocking broken producers in both proof and hardware. | [`kernel/core/src/beat.rs`](kernel/core/src/beat.rs) + [`verified/sched.rs`](verified/sched.rs) |
| **7. Build & verification engine** | Zero-dependency Rust tool that checks source rules, runs all 561 Verus proofs, audits `BOOTX64.EFI`, and boots the 7/7 QEMU suite. | [`build/src/main.rs`](build/src/main.rs) -> [`gates.rs`](build/src/gates.rs) + [`build/verified/`](build/verified/) |

</details>

<a id="works-today-vs-still-ahead"></a>

<details>
<summary><strong>Works Today vs. Still Ahead</strong> — honest Milestone 1 status and full Cuts 1–8 audit metrics</summary>

| Area | Works Today (Milestone 1) | Still Ahead / Caveats |
|---|---|---|
| **Math Proofs** | 561 Verus proofs across 10 crates (`0` errors). | Proves policy, scheduling, and validation — not the low-level hardware glue yet. |
| **Hardware Sandbox** | Safe core vs. isolated unsafe layer, guarded kernel stack, separated user memory. | Some dynamic page tables stay writable for live swaps; single CPU core only. |
| **Timed Pipeline** | 2 isolated domains on 60/144 Hz beats; broken producers are blocked in proof & hardware. | Fixed 2-domain pipeline; dynamic app spawning and multi-core come later. |
| **Code Inspector** | Raw machine code checked before running; rejected updates change nothing. | Deterministic instruction subset only; infinite loops stopped by a hardware timer. |
| **OS Basics** | Device DMA lockdown, display output, and optical telemetry. | No dynamic allocator, filesystem, networking, audio drivers, or userland apps. |

<details>
<summary>Full Technical Specs &amp; Cuts 1–8 Audit Metrics (for engineers &amp; agents)</summary>

- **Verus Proofs (`561` verified, `0` errors):** `498` across the 7 `#![no_std]` OS crates (`boot_guards.rs`: `129`, `ptable.rs`: `62`, `slots.rs`: `7`, `cap_pt.rs`: `49`, `vtd.rs`: `138`, `validator.rs`: `83`, `sched.rs`: `30`) + `63` across the 3 build-engine crates (`ecs_graph.rs`, `release_gate.rs`, `cost_gate.rs`), 100% Gate 8 total.
- **3-Layer Boundary & Binary Gates (`build/src/gates.rs`):** `275/275` HAL assembly lines (`0` in `kernel/core` under `#![forbid(unsafe_code)]` + `rustc -F unsafe-code`), `0` disallowed SIMD/FP/x87 instructions (allowlisting `1` `xrstor64` in `.kpti` and `1` `xsetbv` in `.text`), `.kpti = 980 B <= 4,096 B` with `<unknown>`/`(bad)` rejected, `87` `.pdata` functions (`max = 2,392 B <= 4,096 B`), `__CxxFrameHandler3` stripped from link map, and `8/8` `cargo xtask self-test` (including 19 Gate 2 plants, 3 Gate 8 plants, and Rule E8 negative control).
- **Post-Step-12 Kernel CR3, VT-d & XSAVE Audit:** `39` upper Kernel CR3 PT pages sealed `S_RO` under `CR0.WP=1`, `13` VT-d pages `S_RO` (kernel-owned iGPU `{00:02.0}` SLPT: GOP `R=1, W=0`, ACPI RMRR `R=1, W=1` disjoint from PE & live stack, `DRHD#1` deny-all, empty IR `IRE=1, CFI=0`, `FSTS == 0` live on silicon), `xsave_ro=1` (832-byte clean image, `MXCSR=0x9FC0` FTZ+DAZ, `XCR0=0x7`), NULL page `0` + `4` stack guard pages + `128 × 2 MiB` ECAM slots + DMAR + IOAPIC verified unmapped (`P=0`) across all 4 PT levels, `VA==PA`, `user=0`, `wx_violations=0`, and exhaustive 4-level `audit_domain_pml4_exhaustive` over `DOM2_PT`.
- **QEMU & Bare-Metal Silicon Proof:** `7/7` QEMU TCG boots (`42` normal-boot markers + `6` planted Ring-0 faults), `25/25` hostile Ring-3 payloads, live `DOM1 -> DOM2` hardware torn-producer `#PF(err=0x4, cr2=USER_RO_COL_VA)` (`hw_torn_ro_pf=1`), and bare-metal Cut 8 MSI Stealth 16 (`i7-13620H`) optical payload `[0xFF, 0x19, 0x0F, 0x05, 0x2B, 0xFF, 0x38]` (`XOR=0x38`, `b5` bit 6 = `1` for `bsp_is_pcore && igpu_slpt_hw && fsts_clean`, clean `0xCF9` return to Windows), yielding **`PUBLISH=PERMITTED`**.

</details>

</details>

<a id="where-the-guarantees-stop"></a>

<details>
<summary><strong>Where the Guarantees Stop</strong> — what Verus proves vs. what remains unverified trusted code</summary>

Verus proves the kernel's **decision logic** (memory rules, scheduling, device tables, code validation, and build gates). The low-level **hardware layer** ([`kernel/hal/src/`](kernel/hal/src/lib.rs), 275 lines of assembly) is still unverified trusted code — see [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the exact proved-vs-trusted boundary and comparisons to seL4, Atmosphere, Singularity, and Linux.

</details>

<a id="run-the-proofs"></a>

<details>
<summary><strong>Run the Proofs</strong> — verify all 10 Verus crates on any OS, or run the full Windows UEFI suite</summary>

All 10 proof crates verify directly on any OS with stock [Verus](https://github.com/verus-lang/verus) (tested against release `0.2026.11.02.8bf68ee`, Rust `1.99.1`):

```bash
# Build-engine proofs:
verus --crate-type=lib build/verified/release_gate.rs
verus --crate-type=lib build/verified/cost_gate.rs
verus --crate-type=lib build/verified/ecs_graph.rs

# Kernel #![no_std] proofs:
verus --crate-type=lib verified/boot_guards.rs
verus --crate-type=lib verified/ptable.rs
verus --crate-type=lib verified/slots.rs
verus --crate-type=lib verified/cap_pt.rs
verus --crate-type=lib verified/vtd.rs
verus --crate-type=lib verified/validator.rs
verus --crate-type=lib verified/sched.rs
```

*(Note on `verus-core`: standalone proof checking works with stock Verus above. Linking the 7 OS crates as `#![no_std]` `.rlib`s into `BOOTX64.EFI` uses a `no_std` `vstd` build via `vargo build --vstd-no-std`.)*

<details>
<summary>Full Windows x86-64 UEFI Build, Binary Gates &amp; 7/7 QEMU Suite</summary>

The full UEFI image build, `llvm-objdump` binary gates, and QEMU `q35` / OVMF / `intel-iommu` test suite target **Windows x86-64** hosts with locked tool binaries:

1. **Toolchain:** [`rust-toolchain.toml`](rust-toolchain.toml) pins Rust `1.99.1` to match the Verus release's `version.json` (`1.99.1-x86_64-pc-windows-msvc`). Required rustup components/targets: `llvm-tools` (for `llvm-objdump`) and `x86_64-unknown-uefi`.
2. **External tool binaries:** Provide a Windows Verus host build, a `no_std` Verus `vstd` build (`verus-core`), and QEMU (`qemu-system-x86_64.exe` + `edk2-x86_64-code.fd` OVMF firmware).
3. **Configure tool paths** (no paths are hardcoded in the repo):
   - Either set environment variables `RUST_SYSROOT`, `VERUS_CORE_DIR`, `VERUS_HOST_DIR`, and `QEMU_DIR` matching [`tools/tools.lock.json`](tools/tools.lock.json), **or**
   - Copy [`tools/tools.lock.json`](tools/tools.lock.json) to gitignored `tools/tools.lock.local.json` with your local paths and binary SHA-256s (or set `CREATEOS_TOOLS_LOCK`).
4. **Run:**
   ```bash
   cargo xtask self-test   # 8/8 build-engine, Rule E8 & M0 gate self-tests (19 Gate 2 plants + assert(false) anti-vacuity)
   cargo xtask map         # Live architecture & layer-boundary index
   cargo xtask build       # Full Verus proof cache, Gates 1-8, BOOTX64.EFI build & 7/7 QEMU suite
   cargo xtask check-efi out/esp/EFI/BOOT/BOOTX64.EFI --allow-kpti-xrstor
   ```
   *(Standalone bootstrap without Cargo: create `out/` first, then `rustc build/bootstrap.rs -o out/xtask.exe` and run `out/xtask.exe build`.)*

</details>

</details>

<a id="deep-docs"></a>

<details>
<summary><strong>Deep Docs &amp; Glossary</strong> — security model, release bar, hardware probes, and Gate 1–8 reference</summary>

- [`SECURITY-MODEL.md`](SECURITY-MODEL.md) — Complete proved-vs-trusted boundary, threat model, and comparisons
- [`RELEASE-BAR.md`](RELEASE-BAR.md) — Milestone 1 checklist with MET / PARTIAL / NOT YET status
- [`SLICE.md`](SLICE.md) & [`DECISIONS.md`](DECISIONS.md) — Chronological build log and Architecture Decision Record
- [`probes/`](probes/) & [`docs/`](docs/) — Read-only laptop hardware probes, silicon reports, optical captures, and adversarial reviews

<details>
<summary>Glossary &amp; Gate 1–8 Reference</summary>

- **Gate 1–8:** Build-time enforcement stages (`1` locked binary hashes, `2` proof-escape/float/`std` source scan, `3` cached Verus verification, `4` anti-vacuity `assert(false)` plant, `5`/`5b` `llvm-objdump` SIMD/x87 & privileged-op disassembly audit, `6` PE32+ `.pdata` stack-frame ceiling, `7` link-map `__CxxFrameHandler3` strip, `8` zero-`requires` total `pub` API).
- **KPTI:** Kernel Page-Table Isolation — Ring-3 domains execute on a minimal CR3 mapping only the 1-page `.kpti` trampoline, descriptors, stacks, and the domain's own pages.
- **`S_RO` / `U_RO` / `U_RX`:** Supervisor read-only PTE (`CR0.WP=1`, `NX=1`) / User read-only data PTE (`NX=1`) / User read+execute code PTE (W^X).
- **`KEdit` / `LiveSwapSlot`:** Atomic code-block admission and swap state machine (`verified/validator.rs`) whose refusal path leaves active state unchanged.
- **`BeatScheduler`:** Deterministic fixed-cap DAG beat scheduler (`verified/sched.rs`) proving acyclicity, budget soundness, Option-A SMI immunity, quarantine, and zero torn-column cross-domain reads.
- **`PUBLISH=PERMITTED`:** Final verdict from `build/verified/release_gate.rs` only after all required build/QEMU tickets match the source tree and re-hashed `BOOTX64.EFI`.

</details>

</details>

**Related:** [Correct at Construction](https://github.com/DanielBrittainJr/correct-at-construction) (philosophy) · [createos-boot](https://github.com/DanielBrittainJr/createos-boot) (first hardware boot) · [faster-formal-verification](https://github.com/DanielBrittainJr/faster-formal-verification) (solver speedup research)

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in this work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
