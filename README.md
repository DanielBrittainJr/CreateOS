<img src="docs/assets/createos-blackhole.webp" alt="" />

<p align="center"><sub><em>Rendered during boot in CreateOS v1.</em></sub></p>

<img src="docs/assets/createos-banner.png" alt="" />

**CreateOS** is a bare-metal microkernel written in Rust whose core security, scheduling, system composition, and code-compiler/validator logic is mathematically proved in [Verus](https://github.com/verus-lang/verus).

> **Current scope (Foundation Sealed — Milestones 1 & 2 complete):** Not a general-purpose OS yet (no allocator, filesystem, networking, or user apps). Today it boots on real Intel hardware, locks down the machine, compiles verified compute blocks through a proved compiler backend (`block_ir` → `block_emit` → `validator`), and runs untrusted code inside two independent walls on fixed 60 Hz and 144 Hz beats. Next up: **the Block Language** frontend and Layer 4 apps.

> "What can be guaranteed should be guaranteed. What must be measured should be measured. What remains unknown should be explicit." — [*Correct at Construction*](https://github.com/DanielBrittainJr/correct-at-construction)

## At a Glance

| Property | Current Status (Foundation Sealed) |
|---|---|
| **Math Proofs** | **1,484** Verus proofs across **16** crates (`0` errors, `0` proof shortcuts, `0` caller assumptions) |
| **Real Hardware & Oracle** | Booted and verified on an Intel i7-13620H laptop (MSI Stealth 16) + **7/7** independent host-side QMP + TCG oracle boots |
| **Break-In Tests** | **25** hostile Ring-3 payloads, **6** planted kernel faults, **28** build-gate break-in plants, and **4** real OS-crate proof-mutation tests |
| **Zero Dependencies & Sealed Tools** | Pure-Rust build engine (`0` crates.io packages, `0` Python/shell scripts) with **329** locked Rust sysroot files + **114** locked QEMU runtime DLLs |
| **Security Audits** | 4 full-repo Daybreak adversarial scans converging **`6 → 5 → 4 → 1 Medium`** (sole remaining Medium is an intentional laptop microcode telemetry policy) |

## Why CreateOS Exists

I started out trying to build a game. That turned into a game engine, which turned into an operating system.

The whole time I was chasing one idea: AI agents were already smart enough — they just needed environments that enabled them, that *empowered* them to freely create and innovate without making mistakes, the same way real people do. During my engine rewrite I discovered you can design a codebase whose *structure* prevents mistakes on its own — no brittle rules or code conventions you have to remember and constantly worry about.

Along the way I learned something I never expected: math is the most powerful thing in the universe, because it can actually give us *guarantees* — and as a programmer, I love that. I used to think formal verification was out of reach, so diving into it over these last six months has been genuinely transformative.

Put those two together and you get the goal of CreateOS: the opposite of a pile of rules — an environment that empowers both people and agents to build freely, without worrying about a house of cards underneath. (The full philosophy is in [Correct at Construction](https://github.com/DanielBrittainJr/correct-at-construction).)

## Running on Real Hardware

![CreateOS running on an MSI Stealth 16 laptop displaying its checksummed optical telemetry barcode](docs/raw/cut8-laptop-optical-s191.jpg)

Modern laptops don't have serial ports. CreateOS boots from USB on a real MSI Stealth 16, locks down the hardware, runs 25 hostile breakout tests and timed 60/144 Hz loops, and paints a green screen with a checksummed barcode for a webcam to read (`12/12` frames identical) before rebooting cleanly back to Windows.

Links: [bare-metal telemetry decode](docs/raw/cut8-laptop-telemetry-decode.txt) · [first laptop boot milestone](https://github.com/DanielBrittainJr/createos-boot)

## How It Works

```mermaid
flowchart TD
    L3["Boot Entry (32 lines)"] --> L2["Safe Kernel Core (0 unsafe code)"]
    L2 --> L1["Hardware Layer (isolated unsafe)"]
    L1 --> L0["Math Proofs (13 OS Verus crates)"]

    B["Block IR (verified/block_ir)"] --> E["Verified Emitter (verified/block_emit)"]
    E --> W1["Wall 1: Verified Code Inspector (verified/validator)"]
    W1 --> W2["Wall 2: CPU & Memory Sandbox (KPTI + VT-d)"]
    W2 --> S["60 / 144 Hz Beat Scheduler & System Governor"]
```

- **Proofs you can't misuse:** Public functions in all 15 verified crates allow *zero* preconditions — buggy unverified callers cannot break a proof.
- **Boot order as a compile error:** Each hardware lockdown step consumes the previous one in [`kernel/core/src/boot.rs`](kernel/core/src/boot.rs) — skip or reorder a step and it won't compile.
- **Every catch becomes a permanent wall:** After reviews caught `ret` stack-hijacking, ambient `VERUS_Z3_PATH` injection, `axiom fn` trust escapes, and unlocked QEMU DLLs, every single one became a permanent compiler/gate/lock check with its own break-in test.
- **Independent verification oracle:** The build engine does not just trust guest serial logs — it inspects live QEMU CPU registers (`CR0`/`CR4`/`EFER`/`GDT`), VT-d `GSTS`, `gva2gpa` page walks, and TCG `-d int` exception traces from the host side over QMP.
- **Measured on real silicon first:** Probing a real laptop caught a 256 GB screen address, half-configured firmware DMA protection, and active Wi-Fi interrupts that emulators hide.

## Works Today vs. Still Ahead

| Area | Works Today (Foundation Sealed) | Still Ahead / Caveats |
|---|---|---|
| **Math Proofs** | **1,484** Verus proofs across **16** crates (`0` errors), including cross-crate `system_isolation` composition and `block_ir` → `block_emit` → `validator` round-trip soundness. | Proves policy, scheduling, compiler backend, and validation — not the low-level hardware glue yet. |
| **Hardware Sandbox** | Safe core vs. isolated unsafe layer (`299` asm lines), guarded kernel stack, separated user memory, `VERW` on every Ring-3 return (`kpti_enter_user` & `isr_spurious`), and kernel-owned Intel VT-d. | Some dynamic leaf page tables stay writable for live swaps; single CPU core only. |
| **Timed Pipeline** | Verified DAG `BeatScheduler` + `KernelSystemGovernor` on 60/144 Hz beats; broken producers are blocked in proof & hardware. | Fixed domain pipeline; dynamic app spawning and multi-core come later. |
| **Verified Compiler Backend** | `block_ir` + `block_emit` + `blockc` CLI emit deterministic scalar x86-64 machine code proved to pass `validator` (which also admits verified AVX2 streams); rejected live swaps change nothing. | Deterministic instruction subset only; **the Block Language** high-level syntax & Layer 4 runtime are next. |
| **OS Basics** | Device DMA lockdown, display output, SHA-256 hashing, and optical telemetry. | No dynamic allocator, filesystem, networking, audio drivers, or userland apps. |

<details>
<summary>Full Technical Specs &amp; Foundation-Seal Audit Metrics (for engineers &amp; agents)</summary>

- **Verus Proofs (`1,484` verified, `0` errors):** `1,408` across the 13 `#![no_std]` OS crates (`boot_guards.rs`: `157`, `ptable.rs`: `62`, `slots.rs`: `7`, `cap_pt.rs`: `59`, `vtd.rs`: `152`, `sha256.rs`: `34`, `validator.rs`: `89`, `sched.rs`: `38`, `sys_gov.rs`: `27`, `block_ir.rs`: `213`, `block_ir_v1.rs`: `169`, `block_emit.rs`: `321`, `system_isolation.rs`: `80`) + `76` across the 3 build-engine crates (`release_gate.rs`: `35`, `cost_gate.rs`: `11`, `ecs_graph.rs`: `30`), 100% Gate 8 total, plus Gate 2b real cross-crate anti-vacuity (`assert(false)` importing all 12 OS `.vir` crates) and 4 real OS-crate proof-mutation negative controls.
- **Sealed Supply Chain & Build Engine (`build/`):** Gate 1 hashes and pins open `FILE_SHARE_READ` handles over all locked toolchain binaries, all **329** Rust sysroot files (`tools/sysroot.lock.json`), Verus core/host, QEMU + OVMF, and all **114** QEMU runtime DLLs (`tools/qemu.lock.json`), rejecting unlisted sysroot/QEMU DLLs and scrubbing ambient `VERUS_Z3_PATH`, `VERUS_SINGULAR_PATH`, `RUSTC_WRAPPER`, `RUSTFLAGS`, and `LINK` before pinning exact `VERUS_Z3_PATH`.
- **3-Layer Boundary & Binary Gates (`build/src/gates.rs`):** `299/305` HAL assembly lines (`0` in `kernel/core` under `#![forbid(unsafe_code)]` + `rustc -F unsafe-code`), `0` disallowed SIMD/FP/x87 instructions (allowlisting `1` `xrstor64` in `.kpti` and `1` `xsetbv` in `.text`), `.kpti = 1,042 B <= 4,096 B` with `<unknown>`/`(bad)` rejected, `verw=2` (`kpti_enter_user` + `isr_spurious` CPL=3 return), `113` `.pdata` functions (`max = 3,000 B <= 4,096 B`), `__CxxFrameHandler3` stripped from link map, and `9/9` `cargo xtask self-test` (including 28 Gate 2 plants covering `axiom`/`verus_verify`/`verus_spec`/`external`, 5 Gate 8 plants, Rule E8 negative control, and Gate 2b real OS-crate mutants).
- **Post-Step-12 Kernel CR3, VT-d & XSAVE Audit:** `39` upper Kernel CR3 PT pages sealed `S_RO` under `CR0.WP=1`, `13` VT-d pages `S_RO` (kernel-owned iGPU `{00:02.0}` SLPT: GOP `R=1, W=0`, ACPI RMRR `R=1, W=1` disjoint from PE & live stack, `DRHD#1` deny-all, empty IR `IRE=1, CFI=0`, `FSTS == 0` live on silicon), `xsave_ro=1` (832-byte clean image, `MXCSR=0x9FC0` FTZ+DAZ, `XCR0=0x7`), NULL page `0` + `4` stack guard pages + `128 × 2 MiB` ECAM slots + DMAR + IOAPIC verified unmapped (`P=0`) across all 4 PT levels, `VA==PA`, `user=0`, `wx_violations=0`, and exhaustive 4-level `audit_domain_pml4_exhaustive` over `DOM2_PT`.
- **Host-Side QMP + TCG Oracle & Bare-Metal Proof:** `7/7` QEMU Q35 + OVMF + Intel VT-d boots verified via host-side QMP register/VT-d/`gva2gpa` queries + TCG `-d int` exception telemetry (`normal boot` + `6` planted Ring-0 faults), `25/25` hostile Ring-3 payloads, live `DOM1 -> DOM2` hardware torn-producer `#PF(err=0x4, cr2=USER_RO_COL_VA)` (`hw_torn_ro_pf=1`), and bare-metal Cut 8 MSI Stealth 16 (`i7-13620H`) optical payload `[0xFF, 0x19, 0x0F, 0x05, 0x2B, 0xFF, 0x38]` (`XOR=0x38`, `b5` bit 6 = `1` for `bsp_is_pcore && igpu_slpt_hw && fsts_clean`, clean `0xCF9` return to Windows), yielding **`PUBLISH=PERMITTED`**.
- **Daybreak Full-Repo Security Scans:** Scan #1 (`6` findings) → Scan #2 (`5` findings) → Scan #3 (`4` findings) → Scan #4 (`0 Critical, 0 High, 1 Medium, 0 Low` — sole remaining Medium is the intentional Raptor Lake-H `UCODE_REV >= 0x4128` telemetry-only policy documented in [`SECURITY-MODEL.md`](SECURITY-MODEL.md)).

</details>

## Where the Guarantees Stop

Verus proves the kernel's **decision logic** (memory rules, scheduling, device tables, system composition, compiler backend, code validation, and build gates). The low-level **hardware layer** ([`kernel/hal/src/`](kernel/hal/src/lib.rs), 299 lines of assembly) is still unverified trusted code — see [`SECURITY-MODEL.md`](SECURITY-MODEL.md) for the exact proved-vs-trusted boundary and comparisons to seL4, Atmosphere, Singularity, and Linux.

## Run the Proofs

All 15 proof crates verify directly on any OS with stock [Verus](https://github.com/verus-lang/verus) (tested against release `0.2026.11.02.8bf68ee`, Rust `1.99.1`):

```bash
# Build-engine proofs (3 crates):
verus --crate-type=lib build/verified/release_gate.rs
verus --crate-type=lib build/verified/cost_gate.rs
verus --crate-type=lib build/verified/ecs_graph.rs

# Kernel & compiler-backend #![no_std] proofs (12 crates):
verus --crate-type=lib verified/boot_guards.rs
verus --crate-type=lib verified/ptable.rs
verus --crate-type=lib verified/slots.rs
verus --crate-type=lib verified/cap_pt.rs
verus --crate-type=lib verified/vtd.rs
verus --crate-type=lib verified/sha256.rs
verus --crate-type=lib verified/validator.rs
verus --crate-type=lib verified/sched.rs
verus --crate-type=lib verified/sys_gov.rs
verus --crate-type=lib verified/block_ir.rs
verus --crate-type=lib verified/block_ir_v1.rs
verus --crate-type=lib verified/block_emit.rs
verus --crate-type=lib verified/system_isolation.rs
```

*(Note: cross-crate proofs such as `block_emit.rs` and `system_isolation.rs` import `.vir` libraries exported from upstream crates; `cargo xtask build` wires the full dependency DAG automatically. Linking the 12 OS crates as `#![no_std]` `.rlib`s into `BOOTX64.EFI` uses a `no_std` `vstd` build via `vargo build --vstd-no-std`.)*

<details>
<summary>Full Windows x86-64 UEFI Build, Binary Gates &amp; 7/7 Host QMP Oracle Suite</summary>

The full UEFI image build, `llvm-objdump` binary gates, and QEMU `q35` / OVMF / `intel-iommu` host-oracle suite target **Windows x86-64** hosts with locked tool binaries:

1. **Toolchain:** [`rust-toolchain.toml`](rust-toolchain.toml) pins Rust `1.99.1` to match the Verus release's `version.json` (`1.99.1-x86_64-pc-windows-msvc`). Required rustup components/targets: `llvm-tools` (for `llvm-objdump`) and `x86_64-unknown-uefi`.
2. **External tool binaries:** Provide a Windows Verus host build, a `no_std` Verus `vstd` build (`verus-core`), and QEMU (`qemu-system-x86_64.exe` + `edk2-x86_64-code.fd` OVMF firmware + runtime DLLs matching [`tools/qemu.lock.json`](tools/qemu.lock.json)).
3. **Configure tool paths** (no paths are hardcoded in the repo):
   - Either set environment variables `RUST_SYSROOT`, `VERUS_CORE_DIR`, `VERUS_HOST_DIR`, and `QEMU_DIR` matching [`tools/tools.lock.json`](tools/tools.lock.json), **or**
   - Copy [`tools/tools.lock.json`](tools/tools.lock.json) to gitignored `tools/tools.lock.local.json` with your local paths (all digests are cross-checked unconditionally against canonical `tools/tools.lock.json`, `tools/sysroot.lock.json`, and `tools/qemu.lock.json`).
4. **Run:**
   ```bash
   cargo xtask self-test   # 9/9 build-engine, Rule E8 & Gate 2b real OS-crate mutation self-tests (28 Gate 2 plants)
   cargo xtask map         # Live architecture & layer-boundary index
   cargo xtask build       # Full Verus proof cache (16 crates), Gates 1-8, BOOTX64.EFI build & 7/7 QMP+TCG oracle
   cargo xtask blockc      # Build & run the verified block_ir -> block_emit -> validator CLI
   cargo xtask check-efi out/esp/EFI/BOOT/BOOTX64.EFI --allow-kpti-xrstor
   ```
   *(Standalone bootstrap without Cargo: create `out/` first, then `rustc build/bootstrap.rs -o out/xtask.exe` and run `out/xtask.exe build`.)*

</details>

## Repository Map & Docs

| Path | Role |
|---|---|
| [`verified/`](verified/) | 12 formally verified `#![no_std]` kernel policy, scheduler, SHA-256, governor, isolation, and compiler-backend crates |
| [`blockc/`](blockc/) | Host CLI driver compiling `block_ir` programs through verified `block_emit` + `validator` |
| [`kernel/core/src/`](kernel/core/src/lib.rs) | Safe kernel core (`#![forbid(unsafe_code)]`, boot sequence, beat loops, self-tests) |
| [`kernel/hal/src/`](kernel/hal/src/lib.rs) | Isolated hardware abstraction layer (sole crate allowed `unsafe` and assembly) |
| [`kernel/src/main.rs`](kernel/src/main.rs) | 32-line UEFI boot entry point |
| [`build/`](build/) | Zero-dependency pure-Rust build, QMP host oracle & release engine (plus 3 verified crates in [`build/verified/`](build/verified/)) |
| [`tools/`](tools/) | Canonical SHA-256 locks (`tools.lock.json`, 329-file `sysroot.lock.json`, 114-DLL `qemu.lock.json`) |
| [`probes/`](probes/) | Read-only hardware probes run on real Intel silicon before writing kernel code |
| [`docs/`](docs/) | Hardware reports, optical captures, and adversarial review logs |
| [`SECURITY-MODEL.md`](SECURITY-MODEL.md) · [`RELEASE-BAR.md`](RELEASE-BAR.md) · [`SLICE.md`](SLICE.md) · [`DECISIONS.md`](DECISIONS.md) | Deep technical docs for auditors and agents |

<details>
<summary>Glossary &amp; Gate 1–8 Reference</summary>

- **Gate 1–8:** Build-time enforcement stages (`1` locked binary + sysroot + QEMU DLL hashes & pinned `FILE_SHARE_READ` handles, `2` proof-escape/float/`std` source scan + `2b` cross-crate anti-vacuity & OS-crate mutation checks, `3` cached Verus verification, `4` anti-vacuity `assert(false)` plant, `5`/`5b` `llvm-objdump` SIMD/x87 & privileged-op disassembly audit, `6` PE32+ `.pdata` stack-frame ceiling, `7` link-map `__CxxFrameHandler3` strip, `8` zero-`requires` total `pub` API).
- **KPTI:** Kernel Page-Table Isolation — Ring-3 domains execute on a minimal CR3 mapping only the 1-page `.kpti` trampoline, descriptors, stacks, and the domain's own pages.
- **`S_RO` / `U_RO` / `U_RX`:** Supervisor read-only PTE (`CR0.WP=1`, `NX=1`) / User read-only data PTE (`NX=1`) / User read+execute code PTE (W^X).
- **`KEdit` / `LiveSwapSlot`:** Atomic code-block admission and swap state machine (`verified/validator.rs`) whose refusal path leaves active state unchanged.
- **`BeatScheduler` / `KernelSystemGovernor`:** Deterministic fixed-cap DAG beat scheduler (`verified/sched.rs`) and system governor (`verified/sys_gov.rs`) composed with KPTI/VT-d/validator invariants in `verified/system_isolation.rs`.
- **`PUBLISH=PERMITTED`:** Final verdict from `build/verified/release_gate.rs` only after all required build/QMP-oracle tickets match the source tree and re-hashed `BOOTX64.EFI`.

</details>

**Related:** [Correct at Construction](https://github.com/DanielBrittainJr/correct-at-construction) (philosophy) · [createos-boot](https://github.com/DanielBrittainJr/createos-boot) (first hardware boot) · [faster-formal-verification](https://github.com/DanielBrittainJr/faster-formal-verification) (solver speedup research)

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in this work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.