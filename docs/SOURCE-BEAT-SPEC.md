# CreateOS Block Language — `SourceBeat` Semantic Contract (Step 5)

This document freezes the storage-independent source meaning of a Block beat before
lowering to IR v1 (`verified/block_ir_v1.rs`), native Ring-3 emission (Step 7), or
end-to-end source translation (Step 8A).

## 1. Pure Mathematical Meaning (`SourceBeat`)

A beat is a total deterministic function evaluated **before** assigning physical memory
slots, scratch buffers, or machine registers:

```text
SourceBeat(
    committed_snapshot,   // immutable logical state at beat start (version v)
    frozen_inputs,        // immutable external input batch pinned for this beat
    program_version,      // exact verified program + arithmetic semantics version
) -> SourceBeatOutcome    // Ready(candidate_record) | FuelExhausted
```

where `candidate_record` (present only when `SourceBeatOutcome == Ready(...)`) bundles
**all** beat outputs into one indivisible public record:
- `next_state`: every logical table column and carried scalar value at beat end,
- `exports`: every declared observable column and scalar export (e.g. a reduction result),
- `events`: any declared observable events produced by the beat,
- `next_cursor`: end of the accepted input batch (advancing the committed input cursor),
- `commit_version`: `v + 1` (assigned only upon publication).

### Visibility & Ordering Laws

1. **Previous reads (`prev(col)` or `update col` input):** Always read
   `committed_snapshot[col]` (version `v`). Earlier writes in the same beat must preserve
   the old value until its last `prev(col)` read and can never hide it.
2. **Current reads (`curr(col)`):** Read the value produced by the unique legal writer of
   `col` earlier in the same beat. Reading `curr(col)` before its producer in the same beat
   is a compile-time order violation; if no step writes `col` in the beat, `curr(col)`
   reads `committed_snapshot[col]`.
3. **Single logical writer per beat:** A logical column may be written at most once per
   beat.
4. **Carried values:** Any column or scalar read via `prev(...)` (or updated across beats)
   commits its beat-end value into `next_state` so it becomes the next beat's `prev(col)`
   even if it is not externally exported.
5. **No partial publication — separating deterministic exhaustion from transient interruption:**
   - **Deterministic fuel exhaustion (`SourceBeatOutcome == FuelExhausted`):** If any
     `Repeat` exhausts its fuel (`fuel_exhausted == true`), the external publisher
     **withholds the entire beat** (`WithheldFuelExhausted`). `committed_snapshot` and
     the public input `cursor` remain bit-identical to version `v`. Because exhaustion is
     a deterministic property of `(committed_snapshot, frozen_inputs, program_version)`,
     an identical retry exhausts again and **never** advances the cursor.
   - **Transient interruption before the publication switch (`InterruptedBeforeSwitch`):**
     If an attempt whose pure meaning is `Ready(candidate_record)` is interrupted before
     the atomic root switch (e.g. preemption or scheduler tick overrun), the beat
     publishes **nothing**: `committed_snapshot` and `cursor` remain bit-identical to
     version `v`. A permitted retry from the same pinned `(committed_snapshot,
     frozen_inputs, program_version)` that runs to completion produces bit-identical
     application outputs and advances the cursor **once**.
   - **Post-switch acknowledgment loss:** Once the atomic publication switch commits
     version `v + 1`, a retry request must recognize the committed logical beat identity
     and never consume the same input batch twice.

## 2. Canonical Reference Example (Shared Across Steps 5 -> 6 -> 7 -> 8A)

Single-row integer state (`nrows = 1`), starting from committed snapshot `x = 3`,
prior exported scalar `count = 0`, input cursor `c0`:

1. `write x = 7` (plain write; does not read `prev(x)`).
2. `old_x = prev(x)` (reads start-of-beat snapshot `x`).
3. `new_x = curr(x)` (reads same-beat written `x`).
4. `count = count_rows(old_x < new_x)` (signed `<` map + `Reduce(Add)` over rows,
   exported as scalar; `0` when `nrows == 0`).

### Expected Outcomes

| Case | `(x, old_x, new_x, count)` | Public Cursor | What it catches |
|---|---|---|---|
| **Initial snapshot** | `(3, 0, 0, 0)` | `c0` | Baseline committed record |
| **Beat 1 (clean)** | `(7, 3, 7, 1)` | `c1` | Lost `prev(x)` history or dropped scalar reduction export |
| **Beat 2 (clean)** | `(7, 7, 7, 0)` | `c2` | Stale carry or unreset scalar accumulator |
| **Interrupted between step 3 and step 4** | `(3, 0, 0, 0)` (unchanged) | `c0` (unchanged) | Partial publication of row writes before scalar count |
| **Completed retry after interruption (same inputs)** | `(7, 3, 7, 1)` | `c1` | Non-idempotent cursor advance or dirty scratch reuse |
| **Deterministic fuel exhaustion (`Repeat` exhausts)** | `(3, 0, 0, 0)` (unchanged) | `c0` (unchanged; identical retry exhausts again, never advances cursor) | Publishing or consuming input on `fuel_exhausted == true` |

## 3. Cost-Unit Separation (Frozen in `verified/block_ir_v1.rs`)

Four distinct quantities govern admission, parallelism estimates, optimization ranking,
and kernel scheduling; they must never be conflated or divided into one another:

| Quantity | Field / Location | Unit & Meaning | Proved Guarantee |
|---|---|---|---|
| **Admission Bound** | `ProgCert.work_bound` (`u64`) | Modeled IR v1 sequential step units (`spec_slice_work`) | `res.steps == spec_run_prog_steps(...) <= cert.work_bound` (exact trace charge) |
| **Parallel Span Estimate** | `ProgCert.model_parallel_span` (`u64`) | Abstract PRAM/tree depth estimate (`spec_slice_span`) | `model_parallel_span <= work_bound`; **not** a speedup ratio or hardware time |
| **Ranking Cost** | Compiler/emitter heuristic (separate from `ProgCert`) | Emitted x86 insns, bytes, register spills, or measured timings | Used only to rank equivalent schedules (`COST-3` / `COST-4`) |
| **Tick Reservation** | Kernel `BeatScheduler` (`verified/sched.rs`) | Hardware TSC / scheduler ticks | Separate from IR steps; never cast from `work_bound` |
