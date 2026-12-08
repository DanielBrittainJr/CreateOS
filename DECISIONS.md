# CreateOS v2 — Architecture Decision Record

## Core Decisions (Active)

1. **Verus-First `#![no_std]` Policy Crates + Gate 8 Total Public API:**
   - Pure decision, encoding, and state-machine invariants live in `verified/` (`#![no_std]`) and `build/verified/` (host).
   - Every `pub` exec function in verified crates must have **zero `requires` clauses** (enforced mechanically by Gate 8), with struct invariants protected by private fields + `#[verifier::type_invariant]`. This eliminates unverified-caller precondition assumptions at the crate boundary.
2. **Pure-Rust Build & Release Engine (`build/`):**
   - No Python or shell scripts in the repository, and no crates.io dependencies. The build engine compiles from pure Rust std + its 3 Verus crates (linking Verus `vstd`) and invokes locked external binaries (`rustc`, Verus, Z3, `llvm-objdump`, QEMU/OVMF) configured via `tools/tools.lock.json` env placeholders or gitignored `tools/tools.lock.local.json`.
   - Every build artifact is gated by Verus-proved `ecs_graph`, `release_gate`, and `cost_gate`, plus binary disassembly (Gates 5/5b), `.pdata` stack bounds (Gate 6), and `__CxxFrameHandler3` link-map checking (Gate 7).
3. **Uniform Ring-3 KPTI + Zero Syscalls:**
   - All untrusted/admitted user code executes in CPL=3 on a minimal per-domain CR3 with `SMEP`, `SMAP`, `UMIP`, W^X, `EFER.SCE=0`, `IA32_SYSENTER_CS=0`, all 256 IDT gates `DPL=0`, `lldt 0`, `TSS.IOMAP_BASE=104`, `cld; clac` on Ring-0 entry, and `VERW` (`0x10`) before Ring-3 return.
   - Two-step boot GDT sealing zeroes alias slots `>= 7` and seals `.kgdt`/`.kidt` read-only (`CR0.WP=1`).
4. **Evolution of Ring-3 Exit: `#PF` Exit-by-Fault -> Closed-CFG `ud2` (`#UD`) Only:**
   - *Earlier (Slices 2–4):* Normal Ring-3 completion returned via `ret` to unmapped `EXIT_VA = 0x0000_0080_0000_0000` (`#PF vec=14, err=0x14`), which is still used by the pinned 34-byte constant beat block.
   - *Current (Slice 6):* Adversarial review (`C1`) demonstrated that permitting `ret` allows a user block to overwrite its own writable stack return address and jump mid-instruction. For `verified/validator.rs`-admitted blocks, `ret` (`0xC3`) is **banned** and `ud2` (`0x0F 0x0B` -> `#UD vec=6, err=0` at the exact final 2 bytes) is the sole legal terminator (`classify_exit_ud2`).
5. **AVX2 User Compute with Single-`XRSTOR64` Clean Scrub:**
   - Early boot and Phase 1 keep SSE/x87 disabled (`CR0.EM=1, TS=1, CR4.OSFXSR=0, OSXSAVE=0`).
   - Slice 6 transitions to `XCR0=0x7` (x87 + SSE + AVX) for validated user blocks, builds and exhaustively audits an 832-byte clean XSAVE page (`FCW=0x037F`, `MXCSR=0x9FC0` FTZ+DAZ, `XSTATE_BV=0x7`, `XCOMP_BV=0`), seals the page read-only under `CR0.WP=1`, and executes exactly one `xrstor64` in `.kpti` gated by a read-only latch at `+0xFF8`.
6. **Intel VT-d Deny-All & `DRHD#0` Tradeoff:**
   - All `INCLUDE_PCI_ALL` DMAR units receive a Verus-proved deny-all legacy root table (`P=0` all 256 buses), empty Interrupt Remapping (`IRE=1, CFI=0`), `CLFLUSH` for `ECAP.C=0`, and post-seal DMAR/IOAPIC unmapping.
   - On bare-metal Raptor Lake, `DRHD#0` (verified single-endpoint `{00:02.0}` iGPU) retains firmware-owned VT-d tables to preserve UEFI GOP scanout until kernel-owned verified SLPT encoders are built.
7. **Rate-Agnostic Timing & Display Semantics:**
   - `Rate::new(num, den, tsc_hz)` uses exact integer running-remainder stepping (supporting 60 Hz, 144 Hz, 48 kHz, and arbitrary rational rates without `u128` division).
   - Display deadlines are described strictly as *"pixels written to the GOP framebuffer before deadline"* until a dedicated display/vsync driver exists.
