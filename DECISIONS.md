# CreateOS v2 — Architecture Decision Record

## Core Decisions (Active)

1. **Verus-First `#![no_std]` Policy Crates + Gate 8 Total Public API:**
   - Pure decision, encoding, scheduling, and state-machine invariants live in `verified/` (`#![no_std]`, 7 crates) and `build/verified/` (host, 3 crates).
   - Every `pub` exec function in verified crates must have **zero `requires` clauses** (enforced mechanically by Gate 8), with struct invariants protected by private fields + `#[verifier::type_invariant]`. This eliminates unverified-caller precondition assumptions at the crate boundary.
2. **Pure-Rust Build & Release Engine (`build/`):**
   - No Python or shell scripts in the repository, and no crates.io dependencies. The build engine compiles from pure Rust std + its 3 Verus crates (linking Verus `vstd`) and invokes locked external binaries (`rustc`, Verus, Z3, `llvm-objdump`, QEMU/OVMF) configured via `tools/tools.lock.json` env placeholders or gitignored `tools/tools.lock.local.json`.
   - Every build artifact is gated by Verus-proved `ecs_graph`, `release_gate`, and `cost_gate`, plus full Rust lexical/token Gate 2, R3 strict `.d` depfile auditing, binary disassembly (Gates 5/5b), `.pdata` stack bounds (Gate 6), and `__CxxFrameHandler3` link-map checking (Gate 7).
3. **Uniform Ring-3 KPTI + Zero Syscalls:**
   - All untrusted/admitted user code executes in CPL=3 on a minimal per-domain CR3 with `SMEP`, `SMAP`, `UMIP`, W^X, `EFER.SCE=0`, `IA32_SYSENTER_CS=0`, all 256 IDT gates `DPL=0`, `lldt 0`, `TSS.IOMAP_BASE=104`, `cld; clac` on Ring-0 entry, `VERW` (`0x10`) before Ring-3 return, `IA32_SPEC_CTRL` (`IBRS`+`RRSBA_DIS_S`+`BHI_DIS_S`) + `IBPB`, and fail-closed hybrid BSP P-core verification (`CPUID.0x1A == 0x40`).
   - Two-step boot GDT sealing zeroes alias slots `>= 7` and seals `.kgdt`/`.kidt` read-only (`CR0.WP=1`).
4. **Evolution of Ring-3 Exit: Legacy `#PF` Exit-by-Fault Deleted -> 100% Closed-CFG `ud2` (`#UD`) Only:**
   - *Earlier (Slices 2–4):* Normal Ring-3 completion returned via `ret` to unmapped `EXIT_VA = 0x0000_0080_0000_0000` (`#PF vec=14, err=0x14`). Adversarial review (`C1`) demonstrated that permitting `ret` allows a user block to overwrite its own writable stack return address and jump mid-instruction.
   - *Current (Cut 1 onward):* The legacy `ret/#PF` path is **completely deleted**. 100% of Ring-3 beat execution (60 Hz, 144 Hz, Slice 6 live swap, and Cut 7 2-domain Producer->Consumer pipeline) runs `verified/validator.rs`-admitted blocks where `ret` (`0xC3`) is **banned** and `ud2` (`0x0F 0x0B` -> `#UD vec=6, err=0` at the exact final 2 bytes) is the sole legal terminator (`classify_exit_ud2`), re-validated in memory after sealing `U_RX`.
5. **AVX2 User Compute with Single-`XRSTOR64` Clean Scrub:**
   - Early boot and Phase 1 keep SSE/x87 disabled (`CR0.EM=1, TS=1, CR4.OSFXSR=0, OSXSAVE=0`).
   - Phase 2 transitions to `XCR0=0x7` (x87 + SSE + AVX) for validated user blocks, builds and exhaustively audits an 832-byte clean XSAVE page (`FCW=0x037F`, `MXCSR=0x9FC0` FTZ+DAZ, `XSTATE_BV=0x7`, `XCOMP_BV=0`), seals the page read-only under `CR0.WP=1`, and executes exactly one `xrstor64` in `.kpti` gated by a read-only latch at `+0xFF8`.
6. **100% Kernel-Owned Intel VT-d DMA Isolation (`DRHD#0` iGPU SLPT + `DRHD#1` Deny-All):**
   - *Earlier (Slice 5):* Bare-metal `DRHD#0` temporarily preserved opaque BIOS VT-d tables for `{00:02.0}` iGPU scanout while kernel deny-all covered `DRHD#1`.
   - *Current (Cuts 3 & 5 onward):* Opaque firmware tables are **replaced**. All `INCLUDE_PCI_ALL` DMAR units receive a Verus-proved deny-all legacy root table (`P=0` all 256 buses), while `DRHD#0` (`{00:02.0}`) receives Verus-proved kernel-owned 4-level/3-level SLPT tables (`SAGAW=0x4`, `SLLPS[0]` & `RTADDR.TTM` guarded) mapping only the GOP framebuffer strictly Read-Only (`R=1, W=0`) and ACPI DMAR RMRR stolen memory Read-Write (`R=1, W=1`, verified disjoint from kernel PE image and live stack). All 13 VT-d pages are sealed `S_RO` under `CR0.WP=1`, `DRHD#0 FSTS` is verified clean after a live framebuffer write and >1 frame wait before `DMAR0` unmap, empty Interrupt Remapping (`IRE=1, CFI=0`) is active, and DMAR/IOAPIC/ECAM are unmapped (`P=0`).
7. **Rate-Agnostic Timing & Display Semantics:**
   - `Rate::new(num, den, tsc_hz)` uses exact integer running-remainder stepping (supporting 60 Hz, 144 Hz, 48 kHz, and arbitrary rational rates without `u128` division).
   - Display deadlines are described strictly as *"pixels written to the GOP framebuffer before deadline"* until a dedicated display/vsync driver exists.
8. **Rule E8 3-Layer AI-Proof Kernel Split & Linear Boot Typestates (Cuts 1 & 1.5):**
   - Only Layer 1 (`kernel/hal/src/`, `275/275` asm cap) may use `unsafe` or inline/global assembly; Layer 2 (`kernel/core/src/`) enforces `#![forbid(unsafe_code)]` + `rustc -F unsafe-code` with zero linker/path attributes, orchestrating boot via consuming linear typestates (`UefiBoot -> ... -> PagingSealed -> KStackSealed -> PciSealed -> ... -> KptiDomainsBuilt -> KernelRuntime`) and a revocable/consumable `Dom2SelfTestCap`.
9. **Guarded Ring-0 Stack (`KSTACK_GUARDED`) & 39-Page Upper Kernel PT Sealing (Cut 6):**
   - Immediately after kernel CR3 activation (`PagingSealed`), a 4-instruction `extern "efiapi"` noreturn switch (`jump_to_guarded_kstack`, guarded by a one-shot `KSTACK_ENTERED` `AtomicBool`) permanently abandons the UEFI firmware stack onto 16 KiB `KSTACK_GUARDED.stack` directly above unmapped `P=0` `KSTACK_GUARDED.guard` (with worst-case `.pdata` frame `2,392 B <= 4,096 B`).
   - All 39 upper Kernel CR3 PT pages (`PML4`, `PDPT`, `PD_LOW[0..36]`, `PD_FB`) are sealed `S_RO` under `CR0.WP=1` immediately after ECAM unmap and audited exhaustively by `sweep_kernel_cr3_exhaustive`; only lower dynamic leaf pools (`PT_POOL`, `DOM1_PT`, `DOM2_PT`) remain `S_RW` for live domain column/code swaps.
10. **Deterministic Verus DAG `BeatScheduler` & Zero-Copy `U_RO` Multi-Domain Pipeline (Cuts 7 & 8):**
    - `verified/sched.rs` governs cross-domain beat execution with proved acyclicity, global budget soundness, explicit `running` vs. `torn` tracking, single-dispatch-per-beat, Option-A SMI immunity (never blaming a domain for SMI interruptions), `n = 3` non-SMI quarantine, monotonic `LiveSwapSlot` re-admission, and zero torn-column cross-domain reads.
    - Cross-domain data flow maps `DOM1`'s output column (`COL_A_PAGE`) strictly `U_RO` into `DOM2_PT` (`USER_RO_COL_VA`), verified via exhaustive 4-level `audit_domain_pml4_exhaustive`, and unmapped (`P=0`) whenever the Producer is torn (enforced in hardware by `#PF(err=0x4)`).

## Block Language v1 Semantics Decisions (Active)

11. **`gather` Out-of-Range Semantics (`SEM-1`, `SEM-3`):**
    - Out-of-range or negative indices, and short index regions, return `0` (indistinguishable from a real `0`). `dst` may not alias input regions.
12. **`scatter` Conflict & Footprint Semantics (`SEM-2`, `SEM-3`, `SEM-4`):**
    - Sequential last-write-wins in source index order `0..len`. Out-of-range indices are dropped; a short value region reads `0`. Because untouched cells in `dst` are preserved, `dst` belongs to the read footprint. Parallel or unordered scatter is forbidden until an injective-index or associative-commutative combine proof exists.
13. **`scan` Default & Padding (`SEM-3`, `XFORM-3`):**
    - Surface default is inclusive (`exclusive` and `reverse` are explicit variants). A source shorter than `dst` pads with the reduction identity. Tree scan requires proved `Assoc` + `Identity` lemmas.
14. **`Q16` Fixed-Point Multiplication (`SEM-3`, `PROP-4`):**
    - v1 semantics (`BinOpV1::Q16MulWide` in `verified/block_ir_v1.rs`): exact signed 128-bit product, floor division by `65536` (rounding toward `-inf`), wrapped to `i64` (`total_q16_mul_wide` proved bit-exact via `lemma_i128_u128_shr16_eq_wrap_floor`). Multiplicative identity `65536`, zero absorption, commutativity, and floor-rounding bounds are proved; explicit Verus counterexamples prove non-associativity (`(256 * 128) * 131072 = 0 != 1 = 256 * (128 * 131072)`) and negation non-distribution (`q16(-1, 32768) = -1 != 0 = -q16(1, 32768)`), and `Q16MulWide` is permanently excluded from `RedOp`.
    - Legacy v0 (`blockc`/`block_ir`) currently wraps at 64 bits before arithmetic right shift (diverging from exact 128-bit whenever the raw product overflows signed `i64`, e.g., operands beyond `±2^31`) until frontend lowering switches to IR v1 in a single atomic commit.
15. **Program Limits & Rejection Reasons (`SEM-3`):**
    - v0 (`verified/block_ir.rs`) stays frozen at `32` nodes / `8` columns / `64` rows.
    - v1 (`verified/block_ir_v1.rs`) supports `16` regions, `1_048_576` elements per region, `32` scalar registers, `512` ops, and `1_000_000` repeat fuel, with named `RejectV1` variants (`TooManyOps`, `BadRegions`, `BadOp`, `BadRegionShape`, `BoundOverflow`) proved exact (`<==>`) with zero state mutation and all-zero `ProgCert` on rejection.
16. **Bounded `repeat` & Composition-by-Squaring (`SEM-2`, `XFORM-4`):**
    - Explicit `fuel` bound (`<= 1_000_000`). On exhaustion, the `Repeat` loop stops cleanly in its current state and sets sticky `fuel_exhausted = true` on `ExecResult` (proved OR-monotonic across sequential composition in `lemma_run_prog_fuel_or`, while leaving subsequent IR ops in the reference interpreter total and panic-free).
    - At the beat publication boundary (`docs/SOURCE-BEAT-SPEC.md`, Step 7 `BeatPublisher`), `fuel_exhausted == true` **withholds the entire beat** (zero partial publication). Composition-by-squaring is restricted to proved closed families (affine `ax + b` first).
17. **Atomic Visibility, `SourceBeat` Meaning & Restart Safety (`SEM-5`):**
    - v0 maintains model-level clean-commit linkage in `verified/system_isolation.rs`.
    - v1 source semantics (`docs/SOURCE-BEAT-SPEC.md`) define a beat as a pure function from `(committed_snapshot, frozen_inputs, program_version)` to one indivisible candidate record + status before physical storage assignment. Execution requires read-only input regions, private output/scratch regions, and a single atomic publication switch recording `commit_version` and `next_cursor` so a torn or fuel-exhausted beat publishes nothing and can restart cleanly from committed inputs.
18. **`cost <= k` Contracts, `ProgCert` Effects & Cost-Unit Separation (`COST-1`, `COST-5`):**
    - Every `cost <= k` contract must name its unit and tier (`Proven` / `Modeled` / `Observed`), distinct from legacy node-count `budget <= N`. v0 x86 model steps (`spec_block_steps`) are `Proven` (under assumption `HW-A`); v1 interpreter steps (`spec_run_prog_steps`) are `Modeled` until a v1 native emitter exists.
    - `ProgCert` certifies explicit memory effects (`reads_mask`, `writes_mask: u16`), register effects (`reg_reads_mask`, `reg_writes_mask: u32`), exact `AdmissionBound` (`work_bound: u64`, proved `res.steps == spec_run_prog_steps(...) <= work_bound`), and abstract `model_parallel_span: u64` (`<= work_bound`). `AdmissionBound`, `model_parallel_span`, compiler `RankingCost`, and kernel `TickReservation` are kept strictly separate.
19. **`SortBy` Determinism & Stability (`SEM-2`, `SEM-3`):**
    - Defined as stable ascending signed key order using original element index as tie-breaker, so exactly one output is valid and any later sort schedule can be proved equivalent. Payload (and tag) regions must equal the key region length.
20. **`COST-3` vs `COST-4` Optimization Policy:**
    - Single-block optimization (`block_emit::optimize_block_x86` / `optimize_block_costed`) enforces `COST-3` monotonic x86 model steps (`spec_block_steps` and `spec_block_insn_count` never increase).
    - Adjacent-block fusion (`compile_fused_adjacent_x86`) is governed by `COST-4` final admission rather than per-block `COST-3`.
21. **Recorded IR v1 Edge-Case Rules (`SEM-1`, `SEM-3`):**
    - Signed division by `0` -> `0`; `i64::MIN / -1` -> `i64::MIN`.
    - Signed remainder by `0` -> `0`; `i64::MIN % -1` -> `0`.
    - Shift counts (`Shl`, `Shr`, `Sar`) are masked to `0..63`.
    - Out-of-range or negative `Load` index -> `0`.
    - Out-of-range `Store` or `Swap` index -> no-op.
    - Short source region in `MapUn`/`MapBin`/`MapSelect` -> missing inputs read as `0`; in-place region aliasing (`dst` equal to any input region ID, disjoint-or-exact-same ID only) is allowed and reads pre-operation memory.
    - Short source region in `Scan` -> missing inputs read as reduction identity.
    - Empty `Reduce` -> reduction identity.
    - `Compact` preserves source order, truncates to `dst` capacity, and leaves unused `dst` suffix untouched.
    - `Repeat` fuel exhaustion stops the loop cleanly in its current state, sets sticky OR-combined `fuel_exhausted = true` on `ExecResult`, continues subsequent IR ops in the total interpreter, and causes beat publication (`docs/SOURCE-BEAT-SPEC.md`) to withhold the entire beat.
