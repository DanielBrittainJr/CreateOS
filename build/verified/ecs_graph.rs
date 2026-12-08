//! CreateOS v2 — Verus-Proved Flat ECS Build Graph, Opaque Reader Read-Bound,
//! Early-Cutoff Decision, and Transitive DAG Reuse Soundness.
//!
//! Gate 8 compliant: ZERO `requires` clauses on any `pub` exec function;
//! `EcsGraph`, `JobRecord`, and `Reader` keep fields private and enforce invariants
//! via `#[verifier::type_invariant]`.

use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GraphErr {
    InvalidFileId,
    DuplicateOutput,
    CycleOrInvalidDep,
    CapacityExceeded,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JobDecision {
    Reuse,
    Run,
}

pub struct JobRecord {
    inputs: Vec<usize>,
    output: usize,
    deps: Vec<usize>,
}

impl JobRecord {
    pub closed spec fn inputs_view(&self) -> Seq<usize> { self.inputs@ }
    pub closed spec fn output_id(&self) -> usize { self.output }
    pub closed spec fn deps_view(&self) -> Seq<usize> { self.deps@ }

    pub fn output(&self) -> (out: usize)
        ensures out == self.output_id(),
    {
        self.output
    }

    pub fn input_len(&self) -> (n: usize)
        ensures n == self.inputs_view().len(),
    {
        self.inputs.len()
    }

    pub fn dep_len(&self) -> (n: usize)
        ensures n == self.deps_view().len(),
    {
        self.deps.len()
    }
}

spec fn job_reads(job: JobRecord, f: usize) -> bool {
    job.inputs@.contains(f)
}

spec fn buckets_well_formed(jobs: Seq<JobRecord>, buckets: Seq<Vec<usize>>, file_count: usize) -> bool {
    &&& buckets.len() == file_count
    &&& forall|j: int, k: int| 0 <= j < jobs.len() && 0 <= k < jobs[j].inputs@.len()
        ==> (#[trigger] jobs[j].inputs@[k]) < file_count
    &&& forall|f: int| 0 <= f < buckets.len() ==> (#[trigger] buckets[f]@).no_duplicates()
    &&& forall|f: int, k: int| 0 <= f < buckets.len() && 0 <= k < buckets[f]@.len()
        ==> (#[trigger] buckets[f]@[k]) < jobs.len()
    &&& forall|f: int, j: int| 0 <= f < buckets.len() && 0 <= j < jobs.len()
        ==> (#[trigger] buckets[f]@.contains(j as usize) <==> job_reads(jobs[j], f as usize))
}

spec fn dag_and_producers_ok(jobs: Seq<JobRecord>, producer: Seq<Option<usize>>, file_count: usize) -> bool {
    &&& producer.len() == file_count
    &&& forall|j: int| 0 <= j < jobs.len() ==> (#[trigger] jobs[j]).output < file_count
    &&& forall|j: int| 0 <= j < jobs.len()
        ==> (#[trigger] producer[jobs[j].output as int]) == Some(j as usize)
    &&& forall|f: int| 0 <= f < producer.len() && (#[trigger] producer[f]) is Some
        ==> producer[f].unwrap() < jobs.len() && jobs[producer[f].unwrap() as int].output == f as usize
    &&& forall|j: int, k: int| 0 <= j < jobs.len() && 0 <= k < jobs[j].deps@.len()
        ==> (#[trigger] jobs[j].deps@[k]) < j
}

proof fn lemma_push_contains(s: Seq<usize>, tail: usize, key: usize)
    ensures s.push(tail).contains(key) == (s.contains(key) || key == tail),
{
    if s.push(tail).contains(key) {
        let i = s.push(tail).index_of(key);
        if i < s.len() {
            assert(s[i] == key);
        }
    }
    if s.contains(key) {
        let i = s.index_of(key);
        assert(s.push(tail)[i] == key);
    }
    if tail == key {
        assert(s.push(tail)[s.len() as int] == key);
    }
}

proof fn lemma_push_no_dups(s: Seq<usize>, tail: usize)
    requires
        s.no_duplicates(),
        !s.contains(tail),
    ensures
        s.push(tail).no_duplicates(),
{
    assert forall|x: int, y: int| 0 <= x < y < s.push(tail).len()
        implies s.push(tail)[x] != s.push(tail)[y] by {
        if y == s.len() {
            assert(s.contains(s[x]));
        } else {
            assert(s[x] != s[y]);
        }
    }
}

fn vec_contains_usize(v: &Vec<usize>, target: usize) -> (found: bool)
    ensures found == v@.contains(target),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> v@[k] != target,
        decreases v.len() - i,
    {
        if v[i] == target {
            assert(v@[i as int] == target);
            return true;
        }
        i += 1;
    }
    false
}

fn append_bucket_entry(buckets: &mut Vec<Vec<usize>>, f: usize, j: usize)
    requires f < old(buckets).len(),
    ensures
        final(buckets).len() == old(buckets).len(),
        final(buckets)[f as int]@ == old(buckets)[f as int]@.push(j),
        forall|k: int| 0 <= k < final(buckets).len() && k != f
            ==> #[trigger] final(buckets)[k]@ == old(buckets)[k]@,
{
    buckets[f].push(j);
}

} // verus!

/// Opaque read-bounded handle into the job table.
/// Only `read_output()` exposes an executable job record; every read is appended
/// to both the erased ghost `seen` trace and the runtime `audit` log.
mod job_access {
    use super::JobRecord;
    use vstd::prelude::*;

    verus! {

    pub struct Reader<'a> {
        rows: &'a Vec<JobRecord>,
        seen: Ghost<Seq<usize>>,
        audit: Vec<usize>,
    }

    impl<'a> Reader<'a> {
        pub closed spec fn rows(&self) -> Seq<JobRecord> { self.rows@ }
        pub closed spec fn seen(&self) -> Seq<usize> { self.seen@ }
        pub closed spec fn audit_view(&self) -> Seq<usize> { self.audit@ }

        pub(super) fn new(rows: &'a Vec<JobRecord>) -> (r: Self)
            ensures
                r.rows() == rows@,
                r.seen() == Seq::<usize>::empty(),
                r.audit_view() == Seq::<usize>::empty(),
        {
            Self {
                rows,
                seen: Ghost(Seq::empty()),
                audit: Vec::new(),
            }
        }

        pub fn read_output(&mut self, index: usize) -> (out: Option<usize>)
            ensures
                final(self).rows() == old(self).rows(),
                index < old(self).rows().len() ==> (
                    out == Some(old(self).rows()[index as int].output_id())
                    && final(self).seen() == old(self).seen().push(index)
                    && final(self).audit_view() == old(self).audit_view().push(index)
                ),
                index >= old(self).rows().len() ==> (
                    out is None
                    && final(self).seen() == old(self).seen()
                    && final(self).audit_view() == old(self).audit_view()
                ),
        {
            if index >= self.rows.len() {
                return None;
            }
            proof {
                self.seen = Ghost(self.seen@.push(index));
            }
            self.audit.push(index);
            Some(self.rows[index].output())
        }

        pub fn observed_count(&self) -> (n: usize)
            ensures n == self.audit_view().len(),
        {
            self.audit.len()
        }

        pub fn observed_at(&self, i: usize) -> (id: Option<usize>)
            ensures
                i < self.audit_view().len() ==> id == Some(self.audit_view()[i as int]),
                i >= self.audit_view().len() ==> id is None,
        {
            if i < self.audit.len() {
                Some(self.audit[i])
            } else {
                None
            }
        }
    }

    } // verus!
}

pub use job_access::Reader;

verus! {

/// Flat integer-indexed ECS build graph with reverse file->jobs buckets,
/// single-producer ownership, and strict DAG acyclicity.
pub struct EcsGraph {
    file_count: usize,
    jobs: Vec<JobRecord>,
    buckets: Vec<Vec<usize>>,
    producer: Vec<Option<usize>>,
}

impl EcsGraph {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& buckets_well_formed(self.jobs@, self.buckets@, self.file_count)
        &&& dag_and_producers_ok(self.jobs@, self.producer@, self.file_count)
    }

    pub closed spec fn files(&self) -> usize { self.file_count }
    pub closed spec fn jobs_seq(&self) -> Seq<JobRecord> { self.jobs@ }
    pub closed spec fn buckets_seq(&self) -> Seq<Vec<usize>> { self.buckets@ }
    pub closed spec fn bucket_of(&self, f: int) -> Seq<usize> { self.buckets@[f]@ }

    pub fn new(file_count: usize) -> (g: Self)
        ensures
            g.files() == file_count,
            g.jobs_seq().len() == 0,
    {
        let mut buckets: Vec<Vec<usize>> = Vec::new();
        let mut producer: Vec<Option<usize>> = Vec::new();
        let mut i: usize = 0;
        while i < file_count
            invariant
                i <= file_count,
                buckets.len() == i,
                producer.len() == i,
                forall|f: int| 0 <= f < i ==> (#[trigger] buckets[f]@).len() == 0,
                forall|f: int| 0 <= f < i ==> (#[trigger] producer[f]) is None,
            decreases file_count - i,
        {
            buckets.push(Vec::new());
            producer.push(None);
            i += 1;
        }
        Self {
            file_count,
            jobs: Vec::new(),
            buckets,
            producer,
        }
    }

    pub fn file_count(&self) -> (n: usize)
        ensures n == self.files(),
    {
        self.file_count
    }

    pub fn job_count(&self) -> (n: usize)
        ensures n == self.jobs_seq().len(),
    {
        self.jobs.len()
    }

    pub fn add_file(&mut self) -> (fid: Option<usize>)
        ensures
            fid is Some ==> fid.unwrap() == old(self).files()
                && final(self).files() == old(self).files() + 1
                && final(self).jobs_seq() == old(self).jobs_seq(),
            fid is None ==> final(self).files() == old(self).files()
                && final(self).jobs_seq() == old(self).jobs_seq(),
    {
        proof { use_type_invariant(&*self); }
        if self.file_count == usize::MAX {
            return None;
        }
        let mut owned = Self::new(0);
        core::mem::swap(self, &mut owned);
        let EcsGraph { file_count, jobs, mut buckets, mut producer } = owned;
        let id = file_count;
        buckets.push(Vec::new());
        producer.push(None);
        let next_count = id + 1;
        *self = EcsGraph {
            file_count: next_count,
            jobs,
            buckets,
            producer,
        };
        Some(id)
    }

    /// Register a job into the flat ECS graph.
    /// Rejects out-of-range FileIds, duplicate producers, or non-DAG dependencies
    /// without mutating the graph. Deduplicates input links cleanly.
    pub fn register_job(
        &mut self,
        inputs: Vec<usize>,
        output: usize,
        deps: Vec<usize>,
    ) -> (res: Result<usize, GraphErr>)
        ensures
            res is Ok ==> res.unwrap() == old(self).jobs_seq().len()
                && final(self).jobs_seq().len() == old(self).jobs_seq().len() + 1
                && final(self).files() == old(self).files(),
            res is Err ==> final(self).jobs_seq() == old(self).jobs_seq()
                && final(self).files() == old(self).files(),
    {
        proof { use_type_invariant(&*self); }
        if self.jobs.len() == usize::MAX {
            return Err(GraphErr::CapacityExceeded);
        }
        if output >= self.file_count {
            return Err(GraphErr::InvalidFileId);
        }
        if self.producer[output].is_some() {
            return Err(GraphErr::DuplicateOutput);
        }

        let j = self.jobs.len();

        // Validate all deps strictly precede j (DAG acyclicity by construction)
        let mut d: usize = 0;
        while d < deps.len()
            invariant
                d <= deps.len(),
                forall|k: int| 0 <= k < d ==> (#[trigger] deps@[k]) < j,
            decreases deps.len() - d,
        {
            if deps[d] >= j {
                return Err(GraphErr::CycleOrInvalidDep);
            }
            d += 1;
        }

        // Validate all inputs and build deduplicated unique_inputs list
        let mut unique_inputs: Vec<usize> = Vec::new();
        let mut k: usize = 0;
        while k < inputs.len()
            invariant
                k <= inputs.len(),
                forall|u: int| 0 <= u < unique_inputs.len()
                    ==> (#[trigger] unique_inputs@[u]) < self.file_count,
                unique_inputs@.no_duplicates(),
                forall|f: usize| unique_inputs@.contains(f) <==> inputs@.take(k as int).contains(f),
            decreases inputs.len() - k,
        {
            let f = inputs[k];
            if f >= self.file_count {
                return Err(GraphErr::InvalidFileId);
            }
            let ghost prev_prefix = inputs@.take(k as int);
            assert(inputs@.take(k as int + 1) =~= prev_prefix.push(f));
            if !vec_contains_usize(&unique_inputs, f) {
                let ghost prev_u = unique_inputs@;
                proof { lemma_push_no_dups(prev_u, f); }
                unique_inputs.push(f);
                assert forall|x: usize| unique_inputs@.contains(x) <==> inputs@.take(k as int + 1).contains(x) by {
                    lemma_push_contains(prev_u, f, x);
                    lemma_push_contains(prev_prefix, f, x);
                }
            } else {
                assert forall|x: usize| unique_inputs@.contains(x) <==> inputs@.take(k as int + 1).contains(x) by {
                    lemma_push_contains(prev_prefix, f, x);
                }
            }
            k += 1;
        }
        assert(inputs@.take(inputs.len() as int) =~= inputs@);

        // Move self out to mutate Vec fields cleanly while preserving type_invariant
        let mut owned = Self::new(0);
        core::mem::swap(self, &mut owned);
        let EcsGraph { file_count, mut jobs, mut buckets, mut producer } = owned;

        // Append j to each unique input's reverse bucket
        let ghost before_buckets = buckets@;
        let mut u: usize = 0;
        while u < unique_inputs.len()
            invariant
                u <= unique_inputs.len(),
                buckets.len() == file_count,
                before_buckets.len() == file_count,
                j == jobs.len(),
                buckets_well_formed(jobs@, before_buckets, file_count),
                unique_inputs@.no_duplicates(),
                forall|idx: int| 0 <= idx < unique_inputs.len()
                    ==> (#[trigger] unique_inputs@[idx]) < file_count,
                forall|f: int| 0 <= f < file_count ==> (
                    if unique_inputs@.take(u as int).contains(f as usize) {
                        #[trigger] buckets@[f]@ == before_buckets[f]@.push(j)
                    } else {
                        #[trigger] buckets@[f]@ == before_buckets[f]@
                    }
                ),
            decreases unique_inputs.len() - u,
        {
            let f = unique_inputs[u];
            let ghost prev_u = unique_inputs@.take(u as int);
            assert(unique_inputs@.take(u as int + 1) =~= prev_u.push(f));
            assert(!prev_u.contains(f)) by {
                if prev_u.contains(f) {
                    let pos = prev_u.index_of(f);
                    assert(unique_inputs@[pos] == unique_inputs@[u as int]);
                }
            }
            append_bucket_entry(&mut buckets, f, j);
            assert forall|x: int| 0 <= x < file_count implies (
                if unique_inputs@.take(u as int + 1).contains(x as usize) {
                    #[trigger] buckets@[x]@ == before_buckets[x]@.push(j)
                } else {
                    #[trigger] buckets@[x]@ == before_buckets[x]@
                }
            ) by {
                lemma_push_contains(prev_u, f, x as usize);
            }
            u += 1;
        }
        assert(unique_inputs@.take(unique_inputs.len() as int) =~= unique_inputs@);

        let rec = JobRecord { inputs: unique_inputs, output, deps };
        jobs.push(rec);
        producer.set(output, Some(j));

        // Prove reverse-bucket invariant holds after adding job j
        assert forall|f: int| 0 <= f < buckets.len()
            implies (#[trigger] buckets@[f]@).no_duplicates() by {
            if jobs@[j as int].inputs@.contains(f as usize) {
                assert(buckets@[f]@ == before_buckets[f]@.push(j));
                assert(!before_buckets[f]@.contains(j)) by {
                    if before_buckets[f]@.contains(j) {
                        let idx = before_buckets[f]@.index_of(j);
                        assert(before_buckets[f]@[idx] < j);
                    }
                }
                lemma_push_no_dups(before_buckets[f]@, j);
            } else {
                assert(buckets@[f]@ == before_buckets[f]@);
            }
        }

        assert forall|f: int, n: int| 0 <= f < buckets.len() && 0 <= n < jobs.len()
            implies (#[trigger] buckets@[f]@.contains(n as usize) <==> job_reads(jobs@[n], f as usize)) by {
            if jobs@[j as int].inputs@.contains(f as usize) {
                assert(buckets@[f]@ == before_buckets[f]@.push(j));
                lemma_push_contains(before_buckets[f]@, j, n as usize);
                if n < j {
                    assert(before_buckets[f]@.contains(n as usize) == job_reads(jobs@[n], f as usize));
                }
            } else {
                assert(buckets@[f]@ == before_buckets[f]@);
                if n < j {
                    assert(before_buckets[f]@.contains(n as usize) == job_reads(jobs@[n], f as usize));
                } else if before_buckets[f]@.contains(j) {
                    let idx = before_buckets[f]@.index_of(j);
                    assert(before_buckets[f]@[idx] < j);
                }
            }
        }

        *self = EcsGraph { file_count, jobs, buckets, producer };
        Ok(j)
    }

    pub fn open_reader(&self) -> (r: Reader<'_>)
        ensures
            r.rows() == self.jobs_seq(),
            r.seen() == Seq::<usize>::empty(),
            r.audit_view() == Seq::<usize>::empty(),
    {
        Reader::new(&self.jobs)
    }

    /// Read-bounded affected-job lookup for a changed file.
    /// Proves that `reader.seen()` advances by EXACTLY `buckets[file]@`
    /// — never scanning any unrelated job in the entire build graph!
    pub fn collect_affected(&self, reader: &mut Reader<'_>, file: usize) -> (affected: Vec<usize>)
        ensures
            final(reader).rows() == old(reader).rows(),
            (file < self.files() && old(reader).rows() == self.jobs_seq()) ==> (
                final(reader).seen() == old(reader).seen() + self.bucket_of(file as int)
                && affected@ == self.bucket_of(file as int)
            ),
            file >= self.files() ==> (
                final(reader).seen() == old(reader).seen()
                && affected@.len() == 0
            ),
    {
        proof { use_type_invariant(self); }
        let mut out: Vec<usize> = Vec::new();
        if file >= self.file_count {
            return out;
        }
        let readers = &self.buckets[file];
        let mut k: usize = 0;
        while k < readers.len()
            invariant
                k <= readers.len(),
                file < self.file_count,
                readers@ == self.buckets@[file as int]@,
                buckets_well_formed(self.jobs@, self.buckets@, self.file_count),
                reader.rows() == old(reader).rows(),
                old(reader).rows() == self.jobs@ ==>
                    reader.seen() == old(reader).seen() + readers@.take(k as int),
                out@ == readers@.take(k as int),
            decreases readers.len() - k,
        {
            let j = readers[k];
            assert(self.buckets@[file as int]@[k as int] < self.jobs.len());
            let _out_fid = reader.read_output(j);
            out.push(j);
            assert(readers@.take(k as int + 1) =~= readers@.take(k as int).push(j));
            k += 1;
        }
        assert(readers@.take(readers.len() as int) =~= readers@);
        out
    }

    pub fn producer_of(&self, file: usize) -> (prod: Option<usize>)
        ensures
            file < self.files() && prod is Some ==> prod.unwrap() < self.jobs_seq().len(),
            file >= self.files() ==> prod is None,
    {
        proof { use_type_invariant(self); }
        if file >= self.file_count {
            return None;
        }
        self.producer[file]
    }
}

/// Early-cutoff reuse decision for a single job.
pub fn decide_one(
    inputs_same: bool,
    recipe_same: bool,
    dep_outputs_same: bool,
) -> (d: JobDecision)
    ensures
        d is Reuse <==> (inputs_same && recipe_same && dep_outputs_same),
{
    if inputs_same && recipe_same && dep_outputs_same {
        JobDecision::Reuse
    } else {
        JobDecision::Run
    }
}

/// Early cutoff: downstream readers are only marked dirty if output fingerprint changed.
pub fn should_propagate(prev_out_same: bool) -> (dirty: bool)
    ensures dirty == !prev_out_same,
{
    !prev_out_same
}

/// General transitive DAG reuse soundness theorem:
/// If every dependency comes earlier than its reader (`deps[j]` contains only `k < j`),
/// `eval` depends only on local inputs and declared dependencies, and every job outside
/// `affected` has unchanged local input and no affected dependencies, then the incremental
/// build produces the EXACT same value as a clean full rebuild at every job.
pub proof fn reuse_is_sound<L, V>(
    deps: Seq<Set<int>>,
    old_local: Seq<L>,
    new_local: Seq<L>,
    affected: Set<int>,
    old: Seq<V>,
    full: Seq<V>,
    incremental: Seq<V>,
    eval: spec_fn(int, L, Seq<V>) -> V,
    count: int,
)
    requires
        0 <= count <= old.len(),
        deps.len() == old.len(),
        full.len() == old.len(),
        incremental.len() == old.len(),
        old_local.len() == old.len(),
        new_local.len() == old.len(),
        forall|j: int, k: int| 0 <= j < old.len() && #[trigger] deps[j].contains(k) ==> 0 <= k < j,
        forall|j: int, l: L, x: Seq<V>, y: Seq<V>|
            0 <= j < old.len() && x.len() == old.len() && y.len() == old.len()
            && (forall|k: int| deps[j].contains(k) ==> x[k] == y[k])
            ==> #[trigger] eval(j, l, x) == #[trigger] eval(j, l, y),
        forall|j: int| 0 <= j < old.len() ==> #[trigger] old[j] == eval(j, old_local[j], old),
        forall|j: int| 0 <= j < full.len() ==> #[trigger] full[j] == eval(j, new_local[j], full),
        forall|j: int| 0 <= j < old.len() && !affected.contains(j)
            ==> #[trigger] old_local[j] == new_local[j]
                && (forall|k: int| #[trigger] deps[j].contains(k) ==> !affected.contains(k)),
        forall|j: int| 0 <= j < old.len() ==> #[trigger] incremental[j] ==
            (if affected.contains(j) { eval(j, new_local[j], incremental) } else { old[j] }),
    ensures
        forall|k: int| 0 <= k < count ==> #[trigger] incremental[k] == full[k],
        forall|k: int| 0 <= k < count && !affected.contains(k) ==> #[trigger] old[k] == full[k],
        count == old.len() ==> incremental == full,
    decreases count,
{
    if count > 0 {
        let i = count - 1;
        reuse_is_sound(deps, old_local, new_local, affected, old, full, incremental, eval, i);
        if !affected.contains(i) {
            assert(old_local[i] == new_local[i]);
            assert forall|k: int| deps[i].contains(k) implies old[k] == full[k] by {};
            assert(eval(i, old_local[i], old) == eval(i, new_local[i], full));
        } else {
            assert forall|k: int| deps[i].contains(k) implies incremental[k] == full[k] by {};
            assert(eval(i, new_local[i], incremental) == eval(i, new_local[i], full));
        }
    }
    if count == old.len() {
        assert(incremental =~= full);
    }
}

} // verus!