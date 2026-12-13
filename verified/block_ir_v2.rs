//! Stage 11a-1B. A total, host-only reference machine over a flat arena.
//! The caller supplies disjoint capacities. Each successful step sees the
//! current prefixes, including the empty prefix left by an earlier Compact.
#![no_std]
extern crate block_ir_v1;
pub use block_ir_v1::{RegionDesc, OpV1, BinOpV1, UnOpV1, RedOp, spec_red_identity};
use block_ir_v1::{spec_eval_red, eval_red, red_identity, spec_regions_wf, spec_arena_frame,
    spec_region_bit, region_bit, spec_idx_in_masked_region, spec_regions_disjoint_pair};
use vstd::prelude::*;

verus! {
pub const MAX_REGIONS: usize = 16;
pub const MAX_V1L_ROWS: usize = 4096;
pub const NUM_REGS: usize = 32;

pub open spec fn fits(a: RegionDesc, n: int) -> bool {
    a.len <= 4096 && a.offset + a.len <= n
}
pub open spec fn inside(a: RegionDesc, i: int) -> bool {
    a.offset <= i < a.offset + a.len
}
pub open spec fn intact(m: Seq<i64>, t: Seq<i64>, a: RegionDesc, b: RegionDesc) -> bool {
    t.len() == m.len() && forall|i: int| 0 <= i < m.len() && !inside(a,i) && !inside(b,i)
        ==> #[trigger] t[i] == m[i]
}
pub open spec fn empty() -> RegionDesc { RegionDesc { offset: 0, len: 0 } }
pub open spec fn cat(a: RegionDesc, n: usize) -> RegionDesc { RegionDesc { offset: a.offset, len: n } }
pub open spec fn hit(k: i64, d: RegionDesc) -> bool { 0 <= k < d.len }

// Scatter rows are pairs, padded *before* permutation. Keep every OOB row.
pub type Pair = (i64,i64);
pub open spec fn pairs(m: Seq<i64>, x: RegionDesc, v: RegionDesc, op: RedOp) -> Seq<Pair> {
    Seq::new(x.len as nat, |j:int| (m[x.offset+j],
        if j < v.len { m[v.offset+j] } else { spec_red_identity(op) }))
}
pub open spec fn combine_at(m: Seq<i64>, d: RegionDesc, op: RedOp, z: Pair) -> Seq<i64> {
    let k = d.offset + z.0;
    if hit(z.0,d) { m.update(k,spec_eval_red(op,m[k],z.1)) } else { m }
}
// For plain ScatterCombine p is empty. Fetch-add uses RedOp::Add only.
pub open spec fn pair_step(m: Seq<i64>, d: RegionDesc, p: RegionDesc, op: RedOp, i: int, z: Pair) -> Seq<i64> {
    let t = combine_at(m,d,op,z);
    if i < p.len {
        t.update(p.offset+i,if hit(z.0,d) { m[d.offset+z.0] } else { -1i64 })
    } else { t }
}
pub open spec fn scatter(m: Seq<i64>, d: RegionDesc, p: RegionDesc, op: RedOp, rows: Seq<Pair>) -> Seq<i64>
    decreases rows.len(),
{
    if rows.len() == 0 { m } else {
        pair_step(scatter(m,d,p,op,rows.drop_last()),d,p,op,rows.len()-1,rows.last())
    }
}
pub open spec fn fill_prev(m: Seq<i64>, p: RegionDesc, start: int) -> Seq<i64> {
    Seq::new(m.len(), |i:int| if p.offset + start <= i < p.offset + p.len { -1i64 } else { m[i] })
}
pub open spec fn scatter_result(m: Seq<i64>, d: RegionDesc, p: RegionDesc,
    x: RegionDesc, v: RegionDesc, op: RedOp) -> Seq<i64> {
    fill_prev(scatter(m,d,p,op,pairs(m,x,v,op)),p,x.len as int)
}

fn combine_value(op: RedOp, old_value: i64, v: i64) -> (a: i64)
    ensures a == spec_eval_red(op,old_value,v),
{
    eval_red(op,old_value,v)
}
fn scatter_value(m: &[i64], val: RegionDesc, i: usize, op: RedOp) -> (a: i64)
    requires fits(val,m.len() as int),
    ensures a == if i < val.len { m@[val.offset+i] } else { spec_red_identity(op) },
{
    if i < val.len { m[val.offset+i] } else { red_identity(op) }
}
fn prior(valid: bool, previous: i64) -> (out: i64)
    ensures out == if valid { previous } else { -1i64 },
{
    if valid { previous } else { -1i64 }
}
fn apply_pair(m: &mut [i64], d: RegionDesc, p: RegionDesc, op: RedOp, i: usize, z: Pair)
    requires fits(d,old(m).len() as int), fits(p,old(m).len() as int),
    ensures final(m)@ == pair_step(old(m)@,d,p,op,i as int,z),
        intact(old(m)@,final(m)@,d,p),
{
    let ok = z.0 >= 0 && z.0 < d.len as i64;
    let mut last = 0i64;
    if ok {
        let k = d.offset + z.0 as usize;
        last = m[k];
        m[k] = combine_value(op,last,z.1);
    }
    assert(m@ == combine_at(old(m)@,d,op,z));
    if i < p.len { m[p.offset+i] = prior(ok,last); }
}

fn fill_fetch_tail(m: &mut [i64], p: RegionDesc, start: usize)
    requires fits(p,old(m).len() as int),
    ensures final(m)@ == fill_prev(old(m)@,p,start as int),
{
    let mut j = start;
    while j < p.len
        invariant fits(p,m.len() as int), m.len() == old(m).len(), start <= j,
            j <= p.len || j == start,
            forall|k:int| 0 <= k < m.len() ==> #[trigger] m@[k] ==
                if p.offset + start <= k < p.offset + j { -1i64 } else { old(m)@[k] },
        decreases p.len-j,
    {
        m[p.offset+j] = -1i64;
        j += 1;
    }
    assert(m@ =~= fill_prev(old(m)@,p,start as int));
}

pub open spec fn sources(d: RegionDesc, p: RegionDesc, x: RegionDesc, v: RegionDesc) -> bool {
    &&& spec_regions_disjoint_pair(d,p)
    &&& spec_regions_disjoint_pair(d,x) && spec_regions_disjoint_pair(d,v)
    &&& spec_regions_disjoint_pair(p,x) && spec_regions_disjoint_pair(p,v)
}
fn run_scatter(m: &mut [i64], d: RegionDesc, p: RegionDesc, x: RegionDesc, v: RegionDesc, op: RedOp)
    requires fits(d,old(m).len() as int), fits(p,old(m).len() as int),
        fits(x,old(m).len() as int), fits(v,old(m).len() as int), sources(d,p,x,v),
    ensures final(m)@ == scatter_result(old(m)@,d,p,x,v,op), intact(old(m)@,final(m)@,d,p),
{
    let ghost rows = pairs(old(m)@,x,v,op);
    let mut i = 0usize;
    while i < x.len
        invariant fits(d,m.len() as int), fits(p,m.len() as int), fits(x,m.len() as int), fits(v,m.len() as int),
            sources(d,p,x,v), i <= x.len, rows == pairs(old(m)@,x,v,op),
            intact(old(m)@,m@,d,p), m@ == scatter(old(m)@,d,p,op,rows.take(i as int)),
        decreases x.len-i,
    {
        let z = (m[x.offset+i], scatter_value(m,v,i,op));
        assert(m@[x.offset+i] == old(m)@[x.offset+i]);
        if i < v.len { assert(m@[v.offset+i] == old(m)@[v.offset+i]); }
        assert(z == rows[i as int]);
        assert(rows.take(i+1).drop_last() =~= rows.take(i as int));
        let ghost prev = m@;
        apply_pair(m,d,p,op,i,z);
        assert(m@ == scatter(old(m)@,d,p,op,rows.take(i+1)));
        assert forall|k:int| 0 <= k < m.len() && !inside(d,k) && !inside(p,k)
            implies #[trigger] m@[k] == old(m)@[k] by { assert(prev[k] == m@[k]); }
        i += 1;
    }
    assert(rows.take(i as int) =~= rows);
    let ghost pre = m@;
    fill_fetch_tail(m,p,x.len);
    assert forall|k:int| 0 <= k < m.len() && !inside(d,k) && !inside(p,k)
        implies #[trigger] m@[k] == old(m)@[k] by { assert(pre[k] == m@[k]); }
}

// Permutation law. Commute two updates, then pull any chosen occurrence
// to the end. Equality of multisets keeps duplicates and all dropped rows.
proof fn commute(m: Seq<i64>, d: RegionDesc, op: RedOp, a: Pair, b: Pair)
    requires fits(d,m.len() as int),
    ensures combine_at(combine_at(m,d,op,a),d,op,b) == combine_at(combine_at(m,d,op,b),d,op,a),
{
    if hit(a.0,d) && hit(b.0,d) {
        let x = m[d.offset+a.0];
        if a.0 == b.0 {
            block_ir_v1::lemma_red_assoc(op,x,a.1,b.1);
            block_ir_v1::lemma_red_assoc(op,x,b.1,a.1);
            block_ir_v1::lemma_red_comm(op,a.1,b.1);
        }
        assert(combine_at(combine_at(m,d,op,a),d,op,b) =~= combine_at(combine_at(m,d,op,b),d,op,a));
    }
}
proof fn scatter_size(m: Seq<i64>, d: RegionDesc, p: RegionDesc, op: RedOp, rows: Seq<Pair>)
    requires fits(d,m.len() as int), fits(p,m.len() as int),
    ensures scatter(m,d,p,op,rows).len() == m.len(),
    decreases rows.len(),
{
    if rows.len() > 0 { scatter_size(m,d,p,op,rows.drop_last()); }
}
proof fn extract_row(m: Seq<i64>, d: RegionDesc, op: RedOp, rows: Seq<Pair>, i: int)
    requires fits(d,m.len() as int), 0 <= i < rows.len(),
    ensures scatter(m,d,empty(),op,rows) == combine_at(scatter(m,d,empty(),op,rows.remove(i)),d,op,rows[i]),
    decreases rows.len(),
{
    let rest = rows.remove(i);
    rows.remove_ensures(i);
    if i == rows.len()-1 {
        assert(rest =~= rows.drop_last());
    } else {
        extract_row(m,d,op,rows.drop_last(),i);
        assert(rest.drop_last() =~= rows.drop_last().remove(i));
        assert(rest.last() == rows.last());
        scatter_size(m,d,empty(),op,rest.drop_last());
        commute(scatter(m,d,empty(),op,rest.drop_last()),d,op,rows[i],rows.last());
    }
}
pub proof fn lemma_scatter_combine_perm_invariant(m: Seq<i64>, d: RegionDesc, op: RedOp,
    a: Seq<Pair>, b: Seq<Pair>)
    requires fits(d,m.len() as int), a.to_multiset() == b.to_multiset(),
    ensures scatter(m,d,empty(),op,a) == scatter(m,d,empty(),op,b),
    decreases a.len(),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    if a.len() > 0 {
        let i = a.len()-1;
        assert(a.contains(a[i]));
        assert(a.to_multiset().count(a[i]) > 0);
        assert(b.to_multiset().count(a[i]) > 0);
        assert(b.contains(a[i]));
        let j = choose|j:int| 0 <= j < b.len() && b[j] == a[i];
        extract_row(m,d,op,a,i);
        extract_row(m,d,op,b,j);
        assert(a.remove(i).to_multiset() == b.remove(j).to_multiset());
        lemma_scatter_combine_perm_invariant(m,d,op,a.remove(i),b.remove(j));
    }
}
// Operator corollary for input arenas with the same initial destination.
// Each cell depends only on its own starting value and the paired rows.
proof fn same_cell(m: Seq<i64>, t: Seq<i64>, d: RegionDesc, op: RedOp, a: Seq<Pair>, i: int)
    requires fits(d,m.len() as int), fits(d,t.len() as int), inside(d,i), m[i] == t[i],
    ensures scatter(m,d,empty(),op,a)[i] == scatter(t,d,empty(),op,a)[i],
    decreases a.len(),
{
    if a.len() > 0 {
        same_cell(m,t,d,op,a.drop_last(),i);
        scatter_size(m,d,empty(),op,a.drop_last());
        scatter_size(t,d,empty(),op,a.drop_last());
    }
}
pub proof fn lemma_scatter_arena_perm(m: Seq<i64>, t: Seq<i64>, d: RegionDesc, x: RegionDesc,
    v: RegionDesc, op: RedOp)
    requires fits(d,m.len() as int), fits(d,t.len() as int),
        fits(x,m.len() as int), fits(x,t.len() as int), fits(v,m.len() as int), fits(v,t.len() as int),
        forall|i:int| inside(d,i) ==> #[trigger] m[i] == t[i],
        pairs(m,x,v,op).to_multiset() == pairs(t,x,v,op).to_multiset(),
    ensures forall|i:int| inside(d,i) ==> #[trigger] scatter_result(m,d,empty(),x,v,op)[i]
            == scatter_result(t,d,empty(),x,v,op)[i],
{
    let a = pairs(m,x,v,op);
    let b = pairs(t,x,v,op);
    lemma_scatter_combine_perm_invariant(t,d,op,a,b);
    scatter_size(m,d,empty(),op,a);
    scatter_size(t,d,empty(),op,b);
    assert forall|i:int| inside(d,i) implies #[trigger] scatter_result(m,d,empty(),x,v,op)[i]
            == scatter_result(t,d,empty(),x,v,op)[i] by { same_cell(m,t,d,op,a,i); }
}

// Counting sort. The sentinel does not consume a slot. For a cell c the
// integer rank is the number of matching rows strictly before k.
pub open spec fn rank(a: Seq<Pair>, c: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { rank(a,c,k-1) + if a[k-1].0 == c { 1int } else { 0int } }
}
proof fn rank_monotone(a: Seq<Pair>, c: int, i: int, j: int)
    requires 0 <= i <= j <= a.len(),
    ensures 0 <= rank(a,c,i) <= rank(a,c,j),
        i < j && a[i].0 == c ==> rank(a,c,i) < rank(a,c,j),
    decreases j,
{
    if i < j { rank_monotone(a,c,i,j-1); }
    else if i > 0 { rank_monotone(a,c,i-1,i-1); }
}

pub open spec fn counting_input(m: Seq<i64>, d: RegionDesc, p: RegionDesc,
    a: Seq<Pair>, offsets: Seq<int>) -> bool {
    &&& fits(d,m.len() as int) && fits(p,m.len() as int) && spec_regions_disjoint_pair(d,p)
    &&& offsets.len() == d.len+1 && offsets[0] == 0
    &&& forall|c:int| 0 <= c < d.len ==> {
        &&& m[d.offset+c] == #[trigger] offsets[c]
        &&& offsets[c+1] == offsets[c] + rank(a,c,a.len() as int)
        &&& 0 <= offsets[c] <= offsets[c+1] <= i64::MAX
    }
    &&& forall|j:int| 0 <= j < a.len() && hit(#[trigger] a[j].0,d) ==> a[j].1 == 1
}

proof fn counter_at(m: Seq<i64>, d: RegionDesc, p: RegionDesc, a: Seq<Pair>, offsets: Seq<int>,
    c: int, k: int)
    requires counting_input(m,d,p,a,offsets), 0 <= k <= a.len(), 0 <= c < d.len,
    ensures scatter(m,d,p,RedOp::Add,a.take(k))[d.offset+c] == offsets[c]+rank(a,c,k),
    decreases k,
{
    if k > 0 {
        counter_at(m,d,p,a,offsets,c,k-1);
        let t = scatter(m,d,p,RedOp::Add,a.take(k-1));
        scatter_size(m,d,p,RedOp::Add,a.take(k-1));
        assert(a.take(k).drop_last() =~= a.take(k-1));
        assert(a.take(k).last() == a[k-1]);
        assert(k-1 < p.len ==> d.offset+c != p.offset+k-1);
        if a[k-1].0 == c {
            assert(a[k-1].1 == 1);
            rank_monotone(a,c,k-1,a.len() as int);
            assert(0 <= t[d.offset+c] < i64::MAX);
            assert(t[d.offset+c].wrapping_add(1) == t[d.offset+c] + 1);
        }
    }
}
proof fn entry_at(m: Seq<i64>, d: RegionDesc, p: RegionDesc, a: Seq<Pair>, offsets: Seq<int>,
    i: int, k: int)
    requires counting_input(m,d,p,a,offsets), 0 <= i < k <= a.len(), i < p.len,
    ensures ({
        let c = a[i].0 as int;
        let prev = scatter(m,d,p,RedOp::Add,a.take(k))[p.offset+i];
        if hit(a[i].0,d) { prev == offsets[c]+rank(a,c,i) } else { prev == -1 }
    }),
    decreases k,
{
    assert(a.take(k).drop_last() =~= a.take(k-1));
    assert(a.take(k).last() == a[k-1]);
    scatter_size(m,d,p,RedOp::Add,a.take(k-1));
    if i < k-1 {
        entry_at(m,d,p,a,offsets,i,k-1);
        assert(hit(a[k-1].0,d) ==> p.offset+i != d.offset+a[k-1].0);
    } else if hit(a[i].0,d) {
        counter_at(m,d,p,a,offsets,a[i].0 as int,i);
    }
}
proof fn ordered_cells(m: Seq<i64>, d: RegionDesc, p: RegionDesc, a: Seq<Pair>,
    offsets: Seq<int>, c: int, e: int)
    requires counting_input(m,d,p,a,offsets), 0 <= c <= e <= d.len,
    ensures offsets[c] <= offsets[e],
    decreases e-c,
{
    if c < e { ordered_cells(m,d,p,a,offsets,c+1,e); }
}

pub proof fn lemma_counting_sort_slot(m: Seq<i64>, d: RegionDesc, p: RegionDesc,
    a: Seq<Pair>, offsets: Seq<int>, i: int)
    requires counting_input(m,d,p,a,offsets), 0 <= i < p.len,
    ensures ({
        let j = fill_prev(scatter(m,d,p,RedOp::Add,a),p,a.len() as int)[p.offset+i];
        if i < a.len() && hit(a[i].0,d) {
            let c = a[i].0 as int;
            j == offsets[c]+rank(a,c,i) && offsets[c] <= j < offsets[c+1]
        } else { j == -1 }
    }),
{
    scatter_size(m,d,p,RedOp::Add,a);
    if i < a.len() {
        entry_at(m,d,p,a,offsets,i,a.len() as int);
        assert(a.take(a.len() as int) =~= a);
        if hit(a[i].0,d) { rank_monotone(a,a[i].0 as int,i,a.len() as int); }
    }
}

// Any two materialized valid rows get distinct slots. Equal keys keep
// input order, including the case where every row hits the same cell.
pub proof fn lemma_counting_sort_unique_stable(m: Seq<i64>, d: RegionDesc, p: RegionDesc,
    x: RegionDesc, v: RegionDesc, offsets: Seq<int>, i: int, j: int)
    requires fits(x,m.len() as int), fits(v,m.len() as int), sources(d,p,x,v),
        counting_input(m,d,p,pairs(m,x,v,RedOp::Add),offsets),
        0 <= i < j < x.len, j < p.len, hit(m[x.offset+i],d), hit(m[x.offset+j],d),
    ensures ({
        let out = scatter_result(m,d,p,x,v,RedOp::Add);
        let c = m[x.offset+i] as int;
        let e = m[x.offset+j] as int;
        &&& offsets[c] <= out[p.offset+i] < offsets[c+1]
        &&& offsets[e] <= out[p.offset+j] < offsets[e+1]
        &&& out[p.offset+i] != out[p.offset+j]
        &&& c <= e ==> out[p.offset+i] < out[p.offset+j]
    }),
{
    let a = pairs(m,x,v,RedOp::Add);
    let c = a[i].0 as int;
    let e = a[j].0 as int;
    lemma_counting_sort_slot(m,d,p,a,offsets,i);
    lemma_counting_sort_slot(m,d,p,a,offsets,j);
    if c == e { rank_monotone(a,c,i,j); }
    else if c < e { ordered_cells(m,d,p,a,offsets,c+1,e); }
    else { ordered_cells(m,d,p,a,offsets,e+1,c); }
}

// A replacement is always an exact prefix. In particular a zero-row
// Compact cannot store even the first word of its previous destination.
pub open spec fn col(m: Seq<i64>, a: RegionDesc) -> Seq<i64> {
    m.subrange(a.offset as int,a.offset+a.len)
}
pub open spec fn replace(m: Seq<i64>, d: RegionDesc, data: Seq<i64>) -> Seq<i64> {
    Seq::new(m.len(), |k:int| if d.offset <= k < d.offset+data.len() { data[k-d.offset] } else { m[k] })
}
pub open spec fn compacted(m: Seq<i64>, d: RegionDesc, a: RegionDesc, b: RegionDesc) -> Seq<i64> {
    let f = block_ir_v1::spec_compact_filtered(col(m,a),col(m,b));
    f.take(if f.len() < d.len { f.len() as int } else { d.len as int })
}
fn may_append(flag: i64, out_n: usize, cap: usize) -> (take: bool)
    ensures take == (flag != 0 && out_n < cap),
{
    flag != 0 && out_n < cap
}
fn compact(m: &mut [i64], d: RegionDesc, a: RegionDesc, b: RegionDesc) -> (n: usize)
    requires fits(d,old(m).len() as int), fits(a,old(m).len() as int), fits(b,old(m).len() as int),
        spec_regions_disjoint_pair(d,a), spec_regions_disjoint_pair(d,b),
    ensures n <= d.len, n == compacted(old(m)@,d,a,b).len(),
        final(m)@ == replace(old(m)@,d,compacted(old(m)@,d,a,b)),
        intact(old(m)@,final(m)@,cat(d,n),empty()),
{
    let ghost src = col(old(m)@,a);
    let ghost pred = col(old(m)@,b);
    let mut n = 0usize;
    let mut i = 0usize;
    while i < a.len
        invariant fits(d,m.len() as int), fits(a,m.len() as int), fits(b,m.len() as int),
            spec_regions_disjoint_pair(d,a), spec_regions_disjoint_pair(d,b),
            src == col(old(m)@,a), pred == col(old(m)@,b), n <= d.len, i <= a.len,
            intact(old(m)@,m@,cat(d,n),empty()),
            ({
                let f = block_ir_v1::spec_compact_filtered(src.take(i as int),pred);
                &&& n == if f.len() < d.len { f.len() } else { d.len as nat }
                &&& forall|j:int| 0 <= j < n ==> #[trigger] m@[d.offset+j] == f[j]
            }),
        decreases a.len-i,
    {
        let ghost f = block_ir_v1::spec_compact_filtered(src.take(i as int),pred);
        let ghost g = block_ir_v1::spec_compact_filtered(src.take(i+1),pred);
        let flag = if i < b.len { m[b.offset+i] } else { 0 };
        proof {
            if i < b.len { assert(m@[b.offset+i] == old(m)@[b.offset+i]); }
            assert(m@[a.offset+i] == old(m)@[a.offset+i]);
            assert(src.take(i+1).drop_last() =~= src.take(i as int));
            assert(src.take(i+1).last() == src[i as int]);
            assert(g == if flag != 0 { f.push(src[i as int]) } else { f });
        }
        let ghost pre = m@;
        if may_append(flag,n,d.len) {
            let value = m[a.offset+i];
            m[d.offset+n] = value;
            n += 1;
        }
        assert forall|j:int| 0 <= j < n implies #[trigger] m@[d.offset+j] == g[j] by {
            if j < f.len() { assert(pre[d.offset+j] == f[j]); }
        }
        i += 1;
    }
    assert(src.take(i as int) =~= src);
    let ghost result = replace(old(m)@,d,compacted(old(m)@,d,a,b));
    assert forall|k:int| 0 <= k < m.len() implies #[trigger] m@[k] == result[k] by {
        if d.offset <= k < d.offset+n {
            let j = k-d.offset;
            assert(m@[d.offset+j] == block_ir_v1::spec_compact_filtered(src.take(i as int),pred)[j]);
        }
    }
    assert(m@ =~= result);
    n
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RowOp {
    Iota, Const(i64), Immediate(BinOpV1,i64), Exclusive(RedOp),
}
pub open spec fn element(kind: RowOp, src: Seq<i64>, i: int) -> i64 {
    match kind {
        RowOp::Iota => i as i64,
        RowOp::Const(c) => c,
        RowOp::Immediate(op,k) => block_ir_v1::spec_eval_bin(op,if i < src.len() { src[i] } else { 0i64 },k),
        RowOp::Exclusive(op) => if i < src.len() { block_ir_v1::spec_fold(op,src.take(i)) }
                                else { spec_red_identity(op) },
    }
}
pub open spec fn map_result(m: Seq<i64>, d: RegionDesc, a: RegionDesc, kind: RowOp) -> Seq<i64> {
    replace(m,d,Seq::new(d.len as nat,|i:int| element(kind,col(m,a),i)))
}
fn scan_word(op: RedOp, present: bool, acc: i64) -> (out: i64)
    ensures out == if present { acc } else { spec_red_identity(op) },
{
    if present { acc } else { red_identity(op) }
}

fn map_rows(m: &mut [i64], d: RegionDesc, a: RegionDesc, kind: RowOp)
    requires fits(d,old(m).len() as int), fits(a,old(m).len() as int),
        a == d || spec_regions_disjoint_pair(d,a),
    ensures final(m)@ == map_result(old(m)@,d,a,kind), intact(old(m)@,final(m)@,d,empty()),
{
    let ghost src = col(old(m)@,a);
    let mut acc = match kind { RowOp::Exclusive(op) => red_identity(op), _ => 0 };
    let mut i = 0usize;
    while i < d.len
        invariant fits(d,m.len() as int), fits(a,m.len() as int), src == col(old(m)@,a),
            a == d || spec_regions_disjoint_pair(d,a), i <= d.len,
            intact(old(m)@,m@,cat(d,i),empty()),
            forall|j:int| 0 <= j < i ==> #[trigger] m@[d.offset+j] == element(kind,src,j),
            match kind { RowOp::Exclusive(op) => i <= a.len ==> acc == block_ir_v1::spec_fold(op,src.take(i as int)), _ => true },
        decreases d.len-i,
    {
        if i < a.len { assert(m@[a.offset+i] == old(m)@[a.offset+i]); }
        let x = if i < a.len { m[a.offset+i] } else { 0 };
        let out = match kind {
            RowOp::Iota => i as i64,
            RowOp::Const(c) => c,
            RowOp::Immediate(op,k) => block_ir_v1::eval_bin(op,x,k),
            RowOp::Exclusive(op) => {
                let result = scan_word(op,i < a.len,acc);
                if i < a.len {
                    proof {
                        assert(src.take(i+1) =~= src.take(i as int).push(x));
                        block_ir_v1::lemma_fold_push(op,src.take(i as int),x);
                    }
                    acc = eval_red(op,acc,x);
                }
                result
            }
        };
        assert(out == element(kind,src,i as int));
        m[d.offset+i] = out;
        i += 1;
    }
    let ghost result = map_result(old(m)@,d,a,kind);
    assert forall|k:int| 0 <= k < m.len() implies #[trigger] m@[k] == result[k] by {
        if d.offset <= k < d.offset+i {
            let j = k-d.offset;
            assert(m@[d.offset+j] == element(kind,src,j));
        }
    }
    assert(m@ =~= result);
}

// V1 scalar and single-element instructions are represented directly by
// Legacy. Region aliases below select the very same certified V1 operation.
// Structured control flow belongs to the later program language.
pub type BinOp = BinOpV1;
pub type UnaryOp = UnOpV1;
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CmpOp { Eq, Ne, LtS, LeS, LtU }

#[derive(Copy, Clone, PartialEq, Eq)]
#[allow(inconsistent_fields)]
pub enum OpV2 {
    Legacy { op: OpV1 },
    MapUn { dst: u8, src: u8, op: UnOpV1 },
    MapBin { dst: u8, a: u8, b: u8, op: BinOpV1 },
    MapCmp { dst: u8, a: u8, b: u8, op: CmpOp },
    Select { dst: u8, cond: u8, t: u8, f: u8 },
    Copy { dst: u8, src: u8 },
    Q16Mul { dst: u8, a: u8, b: u8 },
    Reduce { dst_reg: u8, src: u8, op: RedOp },
    Gather { dst: u8, table: u8, idx: u8 },
    MapConst { dst: u8, val: i64 },
    MapBinImm { dst: u8, src: u8, op: BinOpV1, imm: i64 },
    ShlImm { dst: u8, src: u8, shift: u8 },
    ShrImm { dst: u8, src: u8, shift: u8 },
    SarImm { dst: u8, src: u8, shift: u8 },
    Iota { dst: u8 },
    Scan { dst: u8, src: u8, op: RedOp },
    Compact { dst: u8, src: u8, pred: u8, dst_len_reg: u8 },
    ScatterCombine { dst: u8, idx: u8, val: u8, op: RedOp },
    ScatterFetchAdd { dst: u8, idx: u8, val: u8, prev_dst: u8 },
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Plan {
    Invalid, Locked(OpV1), Rows(u8,u8,RowOp), Filter(u8,u8,u8,u8), Combine(u8,u8,u8,RedOp), Fetch(u8,u8,u8,u8),
}
pub open spec fn decode(op: OpV2) -> Plan {
    match op {
        OpV2::Legacy { op } => match op {
            OpV1::Compact { dst, src, mask, dst_len_reg } => Plan::Filter(dst,src,mask,dst_len_reg),
            OpV1::Scan { dst, src, op, inclusive: false, reverse: false } => Plan::Rows(dst,src,RowOp::Exclusive(op)),
            OpV1::If { .. } | OpV1::Repeat { .. } => Plan::Invalid,
            _ => Plan::Locked(op),
        },
        OpV2::MapUn { dst, src, op } => Plan::Locked(OpV1::MapUn { dst, src, op }),
        OpV2::MapBin { dst, a, b, op } => Plan::Locked(OpV1::MapBin { dst, a, b, op }),
        OpV2::MapCmp { dst, a, b, op } => Plan::Locked(OpV1::MapBin { dst, a, b, op: match op {
            CmpOp::Eq => BinOpV1::Eq, CmpOp::Ne => BinOpV1::Ne, CmpOp::LtS => BinOpV1::LtS,
            CmpOp::LeS => BinOpV1::LeS, CmpOp::LtU => BinOpV1::LtU,
        } }),
        OpV2::Select { dst, cond, t, f } => Plan::Locked(OpV1::MapSelect { dst, cond, t, f }),
        OpV2::Copy { dst, src } => Plan::Locked(OpV1::MapUn { dst, src, op: UnOpV1::Copy }),
        OpV2::Q16Mul { dst, a, b } => Plan::Locked(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }),
        OpV2::Reduce { dst_reg, src, op } => Plan::Locked(OpV1::Reduce { dst_reg, src, op }),
        OpV2::Gather { dst, table, idx } => Plan::Locked(OpV1::Gather { dst, table, idx }),
        OpV2::MapConst { dst, val } => Plan::Rows(dst,dst,RowOp::Const(val)),
        OpV2::MapBinImm { dst, src, op, imm } => Plan::Rows(dst,src,RowOp::Immediate(op,imm)),
        OpV2::ShlImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::Shl,shift as i64))
        } else { Plan::Invalid },
        OpV2::ShrImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::ShrU,shift as i64))
        } else { Plan::Invalid },
        OpV2::SarImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::ShrS,shift as i64))
        } else { Plan::Invalid },
        OpV2::Iota { dst } => Plan::Rows(dst,dst,RowOp::Iota),
        OpV2::Scan { dst, src, op } => Plan::Rows(dst,src,RowOp::Exclusive(op)),
        OpV2::Compact { dst, src, pred, dst_len_reg } => Plan::Filter(dst,src,pred,dst_len_reg),
        OpV2::ScatterCombine { dst, idx, val, op } => Plan::Combine(dst,idx,val,op),
        OpV2::ScatterFetchAdd { dst, idx, val, prev_dst } => Plan::Fetch(dst,idx,val,prev_dst),
    }
}

fn decode_op(op: OpV2) -> (out: Plan)
    ensures out == decode(op),
{
    match op {
        OpV2::Legacy { op } => match op {
            OpV1::Compact { dst, src, mask, dst_len_reg } => Plan::Filter(dst,src,mask,dst_len_reg),
            OpV1::Scan { dst, src, op, inclusive: false, reverse: false } => Plan::Rows(dst,src,RowOp::Exclusive(op)),
            OpV1::If { .. } | OpV1::Repeat { .. } => Plan::Invalid,
            _ => Plan::Locked(op),
        },
        OpV2::MapUn { dst, src, op } => Plan::Locked(OpV1::MapUn { dst, src, op }),
        OpV2::MapBin { dst, a, b, op } => Plan::Locked(OpV1::MapBin { dst, a, b, op }),
        OpV2::MapCmp { dst, a, b, op } => Plan::Locked(OpV1::MapBin { dst, a, b, op: match op {
            CmpOp::Eq => BinOpV1::Eq, CmpOp::Ne => BinOpV1::Ne, CmpOp::LtS => BinOpV1::LtS,
            CmpOp::LeS => BinOpV1::LeS, CmpOp::LtU => BinOpV1::LtU,
        } }),
        OpV2::Select { dst, cond, t, f } => Plan::Locked(OpV1::MapSelect { dst, cond, t, f }),
        OpV2::Copy { dst, src } => Plan::Locked(OpV1::MapUn { dst, src, op: UnOpV1::Copy }),
        OpV2::Q16Mul { dst, a, b } => Plan::Locked(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }),
        OpV2::Reduce { dst_reg, src, op } => Plan::Locked(OpV1::Reduce { dst_reg, src, op }),
        OpV2::Gather { dst, table, idx } => Plan::Locked(OpV1::Gather { dst, table, idx }),
        OpV2::MapConst { dst, val } => Plan::Rows(dst,dst,RowOp::Const(val)),
        OpV2::MapBinImm { dst, src, op, imm } => Plan::Rows(dst,src,RowOp::Immediate(op,imm)),
        OpV2::ShlImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::Shl,shift as i64))
        } else { Plan::Invalid },
        OpV2::ShrImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::ShrU,shift as i64))
        } else { Plan::Invalid },
        OpV2::SarImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::ShrS,shift as i64))
        } else { Plan::Invalid },
        OpV2::Iota { dst } => Plan::Rows(dst,dst,RowOp::Iota),
        OpV2::Scan { dst, src, op } => Plan::Rows(dst,src,RowOp::Exclusive(op)),
        OpV2::Compact { dst, src, pred, dst_len_reg } => Plan::Filter(dst,src,pred,dst_len_reg),
        OpV2::ScatterCombine { dst, idx, val, op } => Plan::Combine(dst,idx,val,op),
        OpV2::ScatterFetchAdd { dst, idx, val, prev_dst } => Plan::Fetch(dst,idx,val,prev_dst),
    }
}

pub open spec fn marked(mask: u16, r: u8) -> bool {
    r < 16 && (mask & spec_region_bit(r)) != 0
}
fn visible(mask: u16, r: u8) -> (ok: bool)
    ensures ok == marked(mask,r),
{ r < 16 && (mask & region_bit(r)) != 0 }

pub open spec fn permitted(op: Plan, ro: u16, rw: u16) -> bool {
    let all = ro | rw;
    match op {
        Plan::Invalid => false,
        Plan::Locked(o) => (block_ir_v1::spec_op_writes_mask(o) & !rw) == 0
            && (block_ir_v1::spec_op_reads_mask(o) & !all) == 0
            && match o { OpV1::SetRegionLen { region, .. } => marked(all,region), _ => true },
        Plan::Rows(d,a,_) => marked(rw,d) && marked(all,a),
        Plan::Filter(d,a,b,r) => marked(rw,d) && marked(all,a) && marked(all,b)
            && d != a && d != b && r < 32,
        Plan::Combine(d,x,v,_) => marked(rw,d) && marked(all,x) && marked(all,v)
            && d != x && d != v,
        Plan::Fetch(d,x,v,p) => marked(rw,d) && marked(all,x) && marked(all,v) && marked(rw,p)
            && d != p && d != x && d != v && p != x && p != v,
    }
}
fn check_plan(op: Plan, ro: u16, rw: u16) -> (ok: bool)
    ensures ok == permitted(op,ro,rw),
{
    let all = ro | rw;
    match op {
        Plan::Invalid => false,
        Plan::Locked(o) => (block_ir_v1::op_writes_mask(o) & !rw) == 0
            && (block_ir_v1::op_reads_mask(o) & !all) == 0
            && match o { OpV1::SetRegionLen { region, .. } => visible(all,region), _ => true },
        Plan::Rows(d,a,_) => visible(rw,d) && visible(all,a),
        Plan::Filter(d,a,b,r) => visible(rw,d) && visible(all,a) && visible(all,b)
            && d != a && d != b && r < 32,
        Plan::Combine(d,x,v,_) => visible(rw,d) && visible(all,x) && visible(all,v)
            && d != x && d != v,
        Plan::Fetch(d,x,v,p) => visible(rw,d) && visible(all,x) && visible(all,v) && visible(rw,p)
            && d != p && d != x && d != v && p != x && p != v,
    }
}

// Each dynamic descriptor keeps its offset and may only shrink.
pub ghost struct StateV2 {
    pub mem: Seq<i64>,
    pub regs: Seq<i64>,
    pub rs: Seq<RegionDesc>,
}
pub open spec fn shape(s: StateV2) -> bool {
    &&& s.regs.len() == NUM_REGS
    &&& spec_regions_wf(s.rs,s.mem.len() as int)
    &&& forall|r:int| 0 <= r < MAX_REGIONS ==> #[trigger] s.rs[r].len <= MAX_V1L_ROWS
}
pub open spec fn prefix_of(a: Seq<RegionDesc>, b: Seq<RegionDesc>) -> bool {
    a.len() == 16 && b.len() == 16 && forall|r:int| 0 <= r < 16 ==>
        #[trigger] a[r].offset == b[r].offset && a[r].len <= b[r].len
}
pub open spec fn confined(s: StateV2, t: StateV2, rw: u16) -> bool {
    &&& shape(t)
    &&& prefix_of(t.rs,s.rs)
    &&& forall|r:int| 0 <= r < 16 && !marked(rw,r as u8) ==> #[trigger] t.rs[r] == s.rs[r]
    &&& spec_arena_frame(t.rs,s.mem,t.mem,rw)
}

proof fn prefix_shape(a: Seq<RegionDesc>, s: StateV2, t: StateV2)
    requires shape(s), prefix_of(a,s.rs), t.rs == a, t.mem.len() == s.mem.len(), t.regs.len() == 32,
    ensures shape(t),
{
    assert forall|r:int| 0 <= r < 16 implies
        #[trigger] a[r].len <= 4096 && a[r].offset + a[r].len <= t.mem.len() by {
        assert(a[r].offset == s.rs[r].offset && a[r].len <= s.rs[r].len);
        assert(s.rs[r].len <= 4096 && s.rs[r].offset + s.rs[r].len <= s.mem.len());
    }
    assert forall|r:int,q:int| 0 <= r < 16 && 0 <= q < 16 && r != q implies
        spec_regions_disjoint_pair(#[trigger] a[r],#[trigger] a[q]) by {
        assert(spec_regions_disjoint_pair(s.rs[r],s.rs[q]));
    }
    assert(spec_regions_wf(a,t.mem.len() as int));
}
proof fn widen_frame(a: Seq<RegionDesc>, b: Seq<RegionDesc>, m: Seq<i64>, t: Seq<i64>, x: u16, y: u16)
    requires prefix_of(a,b), spec_arena_frame(a,m,t,x), x & !y == 0,
    ensures spec_arena_frame(b,m,t,y),
{
    assert forall|i:int| 0 <= i < m.len() && !spec_idx_in_masked_region(b,y,i)
        implies #[trigger] t[i] == m[i] by {
        if spec_idx_in_masked_region(a,x,i) {
            let r = choose|r:int| 0 <= r < 16 && x & spec_region_bit(r as u8) != 0
                && #[trigger] a[r].offset <= i < a[r].offset+a[r].len;
            let z = spec_region_bit(r as u8);
            assert(y & z != 0u16) by(bit_vector) requires x & !y == 0u16, x & z != 0u16;
            assert(inside(b[r],i));
            assert(spec_idx_in_masked_region(b,y,i));
        }
    }
}
proof fn writes_frame(rs: Seq<RegionDesc>, rw: u16, m: Seq<i64>, t: Seq<i64>,
    d: u8, p: u8, q: RegionDesc)
    requires rs.len() == 16, marked(rw,d), q.len == 0 || (marked(rw,p) && q == rs[p as int]),
        intact(m,t,rs[d as int],q),
    ensures spec_arena_frame(rs,m,t,rw),
{
    assert forall|i:int| 0 <= i < m.len() && !spec_idx_in_masked_region(rs,rw,i)
        implies #[trigger] t[i] == m[i] by {
        if inside(rs[d as int],i) { assert(spec_idx_in_masked_region(rs,rw,i)); }
        if inside(q,i) { assert(spec_idx_in_masked_region(rs,rw,i)); }
    }
}
proof fn regions_at(s: StateV2, a: u8, b: u8)
    requires shape(s), a < 16, b < 16,
    ensures fits(s.rs[a as int],s.mem.len() as int), fits(s.rs[b as int],s.mem.len() as int),
        a != b ==> spec_regions_disjoint_pair(s.rs[a as int],s.rs[b as int]),
{}

// The singleton certificate is checked against dynamic descriptors, never
// against the original capacities. Invalid operands do not reach indexing.
pub open spec fn legacy_result(o: OpV1, s: StateV2) -> (bool,StateV2) {
    let code = seq![o];
    if block_ir_v1::spec_cert_reject(code,s.rs,s.mem.len() as int).is_some() {
        (false,s)
    } else {
        let v = block_ir_v1::spec_run_prog(code,s.rs,block_ir_v1::V1State { mem:s.mem, regs:s.regs, fuel_exhausted:false });
        (true,StateV2 { mem:v.mem, regs:v.regs, rs:s.rs })
    }
}

fn locked(o: OpV1, rs: &[RegionDesc;16], m: &mut [i64], regs: &mut [i64;32], rw: u16) -> (ok: bool)
    requires shape(StateV2 { rs:rs@, mem:old(m)@, regs:old(regs)@ }), block_ir_v1::spec_op_writes_mask(o) & !rw == 0,
    ensures ({
        let s = StateV2 { rs:rs@, mem:old(m)@, regs:old(regs)@ };
        let t = StateV2 { rs:rs@, mem:final(m)@, regs:final(regs)@ };
        &&& (ok,t) == legacy_result(o,s)
        &&& confined(s,t,rw)
    }),
{
    let code = [o];
    assert(code@ =~= seq![o]);
    let res = block_ir_v1::exec_prog_v1(&code,rs,m,regs);
    proof {
        if res.ok {
            reveal_with_fuel(block_ir_v1::spec_slice_writes,2);
            let w = block_ir_v1::spec_op_writes_mask(o);
            assert(code@.len() == 1 && code@[0] == o);
            assert(res.cert.writes_mask == block_ir_v1::spec_slice_writes(code@,0,1));
            assert(block_ir_v1::spec_slice_writes(code@,1,1) == 0);
            assert(w | 0u16 == w) by(bit_vector);
            assert(res.cert.writes_mask == w);
            widen_frame(rs@,rs@,old(m)@,m@,res.cert.writes_mask,rw);
        }
    }
    res.ok
}
pub open spec fn filtered(s: StateV2, d: int, a: int, b: int, r: int) -> StateV2 {
    let values = compacted(s.mem,s.rs[d],s.rs[a],s.rs[b]);
    StateV2 { mem: replace(s.mem,s.rs[d],values),
        regs: s.regs.update(r,values.len() as i64),
        rs: s.rs.update(d,cat(s.rs[d],values.len() as usize)) }
}

fn filter_step(rs: &mut [RegionDesc;16], m: &mut [i64], regs: &mut [i64;32],
    rw: u16, d: u8, a: u8, b: u8, r: u8)
    requires shape(StateV2 { rs:old(rs)@, mem:old(m)@, regs:old(regs)@ }),
        marked(rw,d), a < 16, b < 16, d != a, d != b, r < 32,
    ensures ({
        let s = StateV2 { rs:old(rs)@, mem:old(m)@, regs:old(regs)@ };
        let t = StateV2 { rs:final(rs)@, mem:final(m)@, regs:final(regs)@ };
        &&& t == filtered(s,d as int,a as int,b as int,r as int)
        &&& confined(s,t,rw)
    }),
{
    let ghost start = StateV2 { rs:rs@, mem:m@, regs:regs@ };
    proof { regions_at(start,d,a); regions_at(start,d,b); }
    let dr = rs[d as usize];
    let n = compact(m,dr,rs[a as usize],rs[b as usize]);
    regs[r as usize] = n as i64;
    rs[d as usize] = RegionDesc { offset: dr.offset, len: n };
    proof {
        let t = StateV2 { rs:rs@, mem:m@, regs:regs@ };
        assert(prefix_of(rs@,start.rs));
        prefix_shape(rs@,start,t);
        writes_frame(rs@,rw,start.mem,m@,d,d,empty());
    }
}

pub open spec fn planned(op: Plan, s: StateV2) -> (bool,StateV2) {
    let a = s.rs;
    match op {
        Plan::Invalid => (false,s),
        Plan::Locked(o) => legacy_result(o,s),
        Plan::Filter(d,x,y,r) => (true,filtered(s,d as int,x as int,y as int,r as int)),
        Plan::Rows(d,x,k) => (true,StateV2 { mem:map_result(s.mem,a[d as int],a[x as int],k), ..s }),
        Plan::Combine(d,x,v,o) => (true,StateV2 {
            mem:scatter_result(s.mem,a[d as int],empty(),a[x as int],a[v as int],o), ..s }),
        Plan::Fetch(d,x,v,p) => (true,StateV2 {
            mem:scatter_result(s.mem,a[d as int],a[p as int],a[x as int],a[v as int],RedOp::Add), ..s }),
    }
}
pub open spec fn spec_step_v2(op: OpV2, s: StateV2, ro: u16, rw: u16) -> (bool,StateV2) {
    let k = decode(op);
    if permitted(k,ro,rw) { planned(k,s) } else { (false,s) }
}

fn execute(op: OpV2, rs: &mut [RegionDesc;16], m: &mut [i64], regs: &mut [i64;32],
    ro: u16, rw: u16) -> (ok: bool)
    requires shape(StateV2 { rs:old(rs)@, mem:old(m)@, regs:old(regs)@ }),
    ensures ({
        let s = StateV2 { rs:old(rs)@, mem:old(m)@, regs:old(regs)@ };
        let t = StateV2 { rs:final(rs)@, mem:final(m)@, regs:final(regs)@ };
        &&& (ok,t) == spec_step_v2(op,s,ro,rw)
        &&& confined(s,t,rw)
        &&& !ok ==> t == s
    }),
{
    let ghost s = StateV2 { rs:rs@, mem:m@, regs:regs@ };
    let plan = decode_op(op);
    if !check_plan(plan,ro,rw) { return false; }
    match plan {
        Plan::Invalid => false,
        Plan::Locked(o) => locked(o,rs,m,regs,rw),
        Plan::Filter(d,x,y,r) => { filter_step(rs,m,regs,rw,d,x,y,r); true },
        Plan::Rows(d,x,k) => {
            proof { regions_at(s,d,x); }
            map_rows(m,rs[d as usize],rs[x as usize],k);
            proof { writes_frame(rs@,rw,s.mem,m@,d,d,empty()); }
            true
        },
        Plan::Combine(d,x,v,o) => {
            proof { regions_at(s,d,x); regions_at(s,d,v); }
            run_scatter(m,rs[d as usize],RegionDesc{offset:0,len:0},rs[x as usize],rs[v as usize],o);
            proof { writes_frame(rs@,rw,s.mem,m@,d,d,empty()); }
            true
        },
        Plan::Fetch(d,x,v,p) => {
            proof {
                regions_at(s,d,x); regions_at(s,d,v); regions_at(s,d,p);
                regions_at(s,p,x); regions_at(s,p,v);
            }
            run_scatter(m,rs[d as usize],rs[p as usize],rs[x as usize],rs[v as usize],RedOp::Add);
            proof { writes_frame(rs@,rw,s.mem,m@,d,p,rs@[p as int]); }
            true
        },
    }
}

// No unbounded work on malformed programs. Stop at the first rejected
// instruction, leaving precisely the accepted prefix. A false result must
// never be published. Invalid initial shapes perform no writes at all.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct LayoutV2 {
    pub offsets: [usize;16],
    pub region_lens: [usize;16],
    pub ro_mask: u16,
    pub rw_mask: u16,
}
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct EvalV2 {
    pub ok: bool,
    pub active_lens: [usize;16],
}
pub open spec fn initial(l: LayoutV2, m: Seq<i64>, regs: Seq<i64>) -> StateV2 {
    StateV2 { mem:m, regs, rs: Seq::new(16, |r:int| RegionDesc {
        offset:l.offsets@[r], len:l.region_lens@[r] }) }
}
pub open spec fn legal(l: LayoutV2, s: StateV2) -> bool {
    shape(s) && (l.ro_mask & l.rw_mask) == 0
}
pub open spec fn spec_prefix_v2(prog: Seq<OpV2>, l: LayoutV2, s: StateV2, n: int) -> (bool,StateV2)
    decreases n,
{
    if n <= 0 { (true,s) }
    else {
        let prev = spec_prefix_v2(prog,l,s,n-1);
        if !prev.0 { prev } else { spec_step_v2(prog[n-1],prev.1,l.ro_mask,l.rw_mask) }
    }
}
pub open spec fn spec_eval_program_v2(prog: Seq<OpV2>, l: LayoutV2, m: Seq<i64>, regs: Seq<i64>)
    -> (bool,StateV2)
{
    let s = initial(l,m,regs);
    if !legal(l,s) { (false,s) } else { spec_prefix_v2(prog,l,s,prog.len() as int) }
}

// In the original physical capacity of a column, everything from the
// post-instruction end to capacity is unchanged by THIS instruction.
// For an unmasked column the protected range starts at zero.
pub open spec fn frame_at(cap: Seq<RegionDesc>, a: StateV2, b: StateV2, rw: u16) -> bool {
    &&& spec_arena_frame(b.rs,a.mem,b.mem,rw)
    &&& forall|r:int,j:int| 0 <= r < 16 && 0 <= j < cap[r].len
        && (!marked(rw,r as u8) || b.rs[r].len <= j) ==>
            #[trigger] block_ir_v1::spec_region_elem(cap,b.mem,r,j) == block_ir_v1::spec_region_elem(cap,a.mem,r,j)
}
pub proof fn lemma_frame_isolation_v2(cap: StateV2, a: StateV2, b: StateV2, rw: u16)
    requires shape(cap), a.mem.len() == cap.mem.len(), prefix_of(b.rs,cap.rs), confined(a,b,rw),
    ensures frame_at(cap.rs,a,b,rw),
{
    assert forall|r:int,j:int| 0 <= r < 16 && 0 <= j < cap.rs[r].len
        && (!marked(rw,r as u8) || b.rs[r].len <= j) implies
            #[trigger] block_ir_v1::spec_region_elem(cap.rs,b.mem,r,j) == block_ir_v1::spec_region_elem(cap.rs,a.mem,r,j) by {
        let k = cap.rs[r].offset+j;
        if spec_idx_in_masked_region(b.rs,rw,k) {
            let q = choose|q:int| 0 <= q < 16 && rw & spec_region_bit(q as u8) != 0
                && #[trigger] b.rs[q].offset <= k < b.rs[q].offset+b.rs[q].len;
            assert(b.rs[q].offset == cap.rs[q].offset && b.rs[q].len <= cap.rs[q].len);
            assert(q != r);
            assert(spec_regions_disjoint_pair(cap.rs[r],cap.rs[q]));
            assert(false);
        }
        assert(k < cap.mem.len());
        assert(b.mem[k] == a.mem[k]);
    }
}
pub open spec fn frames(prog: Seq<OpV2>, l: LayoutV2, s: StateV2, n: int) -> bool
    decreases n,
{
    n <= 0 || (frames(prog,l,s,n-1)
        && frame_at(s.rs,spec_prefix_v2(prog,l,s,n-1).1,spec_prefix_v2(prog,l,s,n).1,l.rw_mask))
}

proof fn accumulate(start: StateV2, a: StateV2, b: StateV2, rw: u16)
    requires shape(start), prefix_of(a.rs,start.rs), confined(a,b,rw),
        spec_arena_frame(start.rs,start.mem,a.mem,rw),
        forall|r:int| 0 <= r < 16 && !marked(rw,r as u8) ==> #[trigger] a.rs[r] == start.rs[r],
    ensures prefix_of(b.rs,start.rs), frame_at(start.rs,a,b,rw),
        spec_arena_frame(start.rs,start.mem,b.mem,rw),
        forall|r:int| 0 <= r < 16 && !marked(rw,r as u8) ==> #[trigger] b.rs[r] == start.rs[r],
{
    assert forall|r:int| 0 <= r < 16 implies #[trigger] b.rs[r].offset == start.rs[r].offset
        && b.rs[r].len <= start.rs[r].len by {
        assert(b.rs[r].offset == a.rs[r].offset && b.rs[r].len <= a.rs[r].len);
        assert(a.rs[r].offset == start.rs[r].offset && a.rs[r].len <= start.rs[r].len);
    }
    lemma_frame_isolation_v2(start,a,b,rw);
    assert(rw & !rw == 0u16) by(bit_vector);
    widen_frame(b.rs,start.rs,a.mem,b.mem,rw,rw);
    assert forall|k:int| 0 <= k < start.mem.len() && !spec_idx_in_masked_region(start.rs,rw,k)
        implies #[trigger] b.mem[k] == start.mem[k] by { assert(a.mem[k] == start.mem[k]); }
}
fn descriptors(l: &LayoutV2) -> (rs: [RegionDesc;16])
    ensures forall|r:int| 0 <= r < 16 ==> #[trigger] rs@[r] == (RegionDesc {
        offset:l.offsets@[r], len:l.region_lens@[r] }),
{
    let mut rs = [RegionDesc { offset:0, len:0 };16];
    let mut i = 0usize;
    while i < 16
        invariant i <= 16, forall|r:int| 0 <= r < i ==> #[trigger] rs@[r] == (RegionDesc {
            offset:l.offsets@[r], len:l.region_lens@[r] }),
        decreases 16-i,
    {
        rs[i] = RegionDesc { offset:l.offsets[i], len:l.region_lens[i] };
        i += 1;
    }
    rs
}
fn fits_v2(rs: &[RegionDesc;16]) -> (ok: bool)
    ensures ok == (forall|r:int| 0 <= r < 16 ==> #[trigger] rs@[r].len <= 4096),
{
    let mut i = 0usize;
    while i < 16
        invariant i <= 16, forall|r:int| 0 <= r < i ==> #[trigger] rs@[r].len <= 4096,
        decreases 16-i,
    {
        if rs[i].len > 4096 { return false; }
        i += 1;
    }
    true
}
fn report(rs: &[RegionDesc;16], ok: bool) -> (out: EvalV2)
    ensures out.ok == ok, forall|r:int| 0 <= r < 16 ==> #[trigger] out.active_lens@[r] == rs@[r].len,
{
    let mut active_lens = [0usize;16];
    let mut i = 0usize;
    while i < 16
        invariant i <= 16, forall|r:int| 0 <= r < i ==> #[trigger] active_lens@[r] == rs@[r].len,
        decreases 16-i,
    {
        active_lens[i] = rs[i].len;
        i += 1;
    }
    EvalV2 { ok, active_lens }
}

pub fn eval_program_v2(prog: &[OpV2], l: &LayoutV2, m: &mut [i64], regs: &mut [i64;32]) -> (out: EvalV2)
    ensures ({
        let s = initial(*l,old(m)@,old(regs)@);
        let result = spec_eval_program_v2(prog@,*l,old(m)@,old(regs)@);
        let t = result.1;
        &&& out.ok == result.0 && final(m)@ == t.mem && final(regs)@ == t.regs
        &&& forall|r:int| 0 <= r < 16 ==> #[trigger] out.active_lens@[r] == t.rs[r].len
        &&& prefix_of(t.rs,s.rs)
        &&& spec_arena_frame(s.rs,s.mem,t.mem,l.rw_mask)
        &&& !legal(*l,s) ==> !out.ok && t == s
        &&& legal(*l,s) ==> shape(t) && frames(prog@,*l,s,prog.len() as int)
            && block_ir_v1::spec_unmasked_preserved(s.rs,s.mem,t.mem,l.rw_mask)
        &&& forall|r:int| 0 <= r < 16 && !marked(l.rw_mask,r as u8) ==> #[trigger] t.rs[r] == s.rs[r]
    }),
{
    let ghost start = initial(*l,m@,regs@);
    let mut rs = descriptors(l);
    assert(rs@ =~= start.rs);
    if l.ro_mask & l.rw_mask != 0 || !fits_v2(&rs) || !block_ir_v1::check_regions_wf(&rs,m.len()) {
        return report(&rs,false);
    }
    assert(legal(*l,start));
    let mut ok = true;
    let mut i = 0usize;
    while i < prog.len()
        invariant i <= prog.len(), start == initial(*l,old(m)@,old(regs)@), legal(*l,start),
            frames(prog@,*l,start,i as int), prefix_of(rs@,start.rs),
            spec_arena_frame(start.rs,start.mem,m@,l.rw_mask),
            forall|r:int| 0 <= r < 16 && !marked(l.rw_mask,r as u8) ==> #[trigger] rs@[r] == start.rs[r],
            ({
                let t = StateV2 { rs:rs@, mem:m@, regs:regs@ };
                shape(t) && (ok,t) == spec_prefix_v2(prog@,*l,start,i as int)
            }),
        decreases prog.len()-i,
    {
        let ghost a = StateV2 { rs:rs@, mem:m@, regs:regs@ };
        if ok { ok = execute(prog[i],&mut rs,m,regs,l.ro_mask,l.rw_mask); }
        proof {
            let b = StateV2 { rs:rs@, mem:m@, regs:regs@ };
            assert(confined(a,b,l.rw_mask));
            accumulate(start,a,b,l.rw_mask);
            assert((ok,b) == spec_prefix_v2(prog@,*l,start,i+1));
            assert(frames(prog@,*l,start,i+1));
        }
        i += 1;
    }
    proof { block_ir_v1::lemma_arena_frame_implies_unmasked_preserved(start.rs,start.mem,m@,l.rw_mask); }
    report(&rs,ok)
}

// Executable witnesses. These are unconditional theorems about concrete
// calls, with the same checks repeated by the host witness runner.
pub fn lemma_ir_v2_non_vacuous_compact() -> (ok: bool)
    ensures ok,
{
    let mut m = [71i64,72,73,74,11,12,13,1,0,-7,0,0,0];
    let d = RegionDesc { offset:0, len:4 };
    let a = RegionDesc { offset:4, len:3 };
    let mask = RegionDesc { offset:7, len:3 };
    let none = RegionDesc { offset:10, len:3 };
    let n = compact(&mut m,d,a,mask);
    proof { reveal_with_fuel(block_ir_v1::spec_compact_filtered,4); }
    assert(n == 2 && m[0] == 11 && m[1] == 13 && m[2] == 73 && m[3] == 74);
    let zero = compact(&mut m,d,a,none);
    zero == 0 && n == 2 && m[0] == 11 && m[1] == 13 && m[2] == 73 && m[3] == 74
}

pub fn lemma_ir_v2_non_vacuous_scan() -> (ok: bool)
    ensures ok,
{
    let mut m = [2i64,3,-9,-9,-9,-9];
    let src = RegionDesc { offset:0, len:2 };
    let d = RegionDesc { offset:2, len:4 };
    proof { reveal_with_fuel(block_ir_v1::spec_fold,2); }
    map_rows(&mut m,d,src,RowOp::Exclusive(RedOp::Mul));
    assert(m[2] == 1);
    assert(m[3] == 2);
    assert(m[4] == 1);
    assert(m[5] == 1);
    assert(m[0] == 2 && m[1] == 3);
    let mul = m[2] == 1 && m[3] == 2 && m[4] == 1 && m[5] == 1;
    map_rows(&mut m,d,src,RowOp::Exclusive(RedOp::MinS));
    assert(m[2] == i64::MAX);
    assert(m[3] == 2);
    assert(m[4] == i64::MAX && m[5] == i64::MAX);
    mul && m[2] == i64::MAX && m[3] == 2 && m[4] == i64::MAX && m[5] == i64::MAX
}

pub fn lemma_ir_v2_non_vacuous_short_val() -> (ok: bool)
    ensures ok,
{
    let mut m = [9i64,0,0,4];
    let d = RegionDesc { offset:0, len:1 };
    let p = RegionDesc { offset:0, len:0 };
    let x = RegionDesc { offset:1, len:2 };
    let v = RegionDesc { offset:3, len:1 };
    proof { reveal_with_fuel(scatter,3); }
    run_scatter(&mut m,d,p,x,v,RedOp::Add);
    let sum = m[0] == 13;
    run_scatter(&mut m,d,p,x,v,RedOp::MinS);
    sum && m[0] == 4
}

// Independent closed forms for two complete 4,096-row counting sorts.
// The uniform input has sixteen consecutive rows per cell. The pileup
// puts every row in cell zero. Both must yield slot i for input row i.
pub open spec fn begin(c: int, pile: bool) -> int {
    if pile { if c == 0 { 0 } else { 4096 } } else { c*16 }
}
pub open spec fn grid_rows(a: Seq<Pair>, pile: bool) -> bool {
    a.len() == 4096 && forall|i:int| 0 <= i < 4096 ==> #[trigger] a[i] ==
        ((if pile { 0int } else { i/16 }) as i64,1i64)
}
proof fn grid_rank(a: Seq<Pair>, pile: bool, c: int, k: int)
    requires grid_rows(a,pile), 0 <= c < 256, 0 <= k <= 4096,
    ensures rank(a,c,k) == if k <= begin(c,pile) { 0int }
        else if k < begin(c+1,pile) { k-begin(c,pile) } else { begin(c+1,pile)-begin(c,pile) },
    decreases k,
{
    if k > 0 {
        grid_rank(a,pile,c,k-1);
        assert(a[k-1].0 == (if pile { 0int } else { (k-1)/16 }));
        assert((a[k-1].0 == c) == (begin(c,pile) <= k-1 < begin(c+1,pile)));
    }
}

proof fn grid_input(m: Seq<i64>, d: RegionDesc, p: RegionDesc, x: RegionDesc, v: RegionDesc, pile: bool)
    requires m.len() == 12544,
        d.offset == 0, d.len == 256, p.offset == 8448, p.len == 4096,
        x.offset == 256, x.len == 4096, v.offset == 4352, v.len == 4096,
        forall|i:int| 0 <= i < 4096 ==> #[trigger] m[256+i] == (if pile { 0int } else { i/16 }) && m[4352+i] == 1,
        forall|c:int| 0 <= c < 256 ==> #[trigger] m[c] == begin(c,pile),
    ensures counting_input(m,d,p,pairs(m,x,v,RedOp::Add),Seq::new(257,|c:int| begin(c,pile))),
        grid_rows(pairs(m,x,v,RedOp::Add),pile),
{
    hide(rank);
    let a = pairs(m,x,v,RedOp::Add);
    let offsets = Seq::new(257,|c:int| begin(c,pile));
    assert forall|i:int| 0 <= i < 4096 implies #[trigger] a[i] ==
        ((if pile { 0int } else { i/16 }) as i64,1i64) by {
        assert(m[256+i] == (if pile { 0int } else { i/16 }) && m[4352+i] == 1);
    }
    assert forall|c:int| 0 <= c < d.len implies {
        &&& m[d.offset+c] == #[trigger] offsets[c]
        &&& offsets[c+1] == offsets[c] + rank(a,c,a.len() as int)
        &&& 0 <= offsets[c] <= offsets[c+1] <= i64::MAX
    } by { grid_rank(a,pile,c,4096); }
    assert(counting_input(m,d,p,a,offsets));
}

proof fn grid_slot(m: Seq<i64>, d: RegionDesc, p: RegionDesc, a: Seq<Pair>, pile: bool, j: int)
    requires grid_rows(a,pile), counting_input(m,d,p,a,Seq::new(257,|c:int| begin(c,pile))),
        d.len == 256, p.len == 4096, 0 <= j < 4096,
    ensures fill_prev(scatter(m,d,p,RedOp::Add,a),p,a.len() as int)[p.offset+j] == j,
{
    hide(rank);
    hide(scatter);
    let c = a[j].0 as int;
    assert(c == if pile { 0int } else { j/16 });
    assert(begin(c,pile) <= j < begin(c+1,pile));
    grid_rank(a,pile,c,j);
    lemma_counting_sort_slot(m,d,p,a,Seq::new(257,|c:int| begin(c,pile)),j);
}

proof fn grid_result(m: Seq<i64>, d: RegionDesc, p: RegionDesc, x: RegionDesc, v: RegionDesc, pile: bool)
    requires m.len() == 12544,
        d.offset == 0, d.len == 256, p.offset == 8448, p.len == 4096,
        x.offset == 256, x.len == 4096, v.offset == 4352, v.len == 4096,
        forall|i:int| 0 <= i < 4096 ==> #[trigger] m[256+i] == (if pile { 0int } else { i/16 }) && m[4352+i] == 1,
        forall|c:int| 0 <= c < 256 ==> #[trigger] m[c] == begin(c,pile),
    ensures
        forall|j:int| 0 <= j < 4096 ==> #[trigger] scatter_result(m,d,p,x,v,RedOp::Add)[8448+j] == j,
        forall|c:int| 0 <= c < 256 ==> #[trigger] scatter_result(m,d,p,x,v,RedOp::Add)[c] == begin(c+1,pile),
{
    hide(rank);
    hide(scatter);
    let a = pairs(m,x,v,RedOp::Add);
    let offsets = Seq::new(257,|c:int| begin(c,pile));
    grid_input(m,d,p,x,v,pile);
    scatter_size(m,d,p,RedOp::Add,a);
    assert forall|j:int| 0 <= j < 4096 implies
        #[trigger] scatter_result(m,d,p,x,v,RedOp::Add)[8448+j] == j by {
        grid_slot(m,d,p,a,pile,j);
    }
    assert forall|c:int| 0 <= c < 256 implies
        #[trigger] scatter_result(m,d,p,x,v,RedOp::Add)[c] == begin(c+1,pile) by {
        assert(a.take(4096) =~= a);
        counter_at(m,d,p,a,offsets,c,4096);
        grid_rank(a,pile,c,4096);
    }
}

fn grid_layout() -> (l: LayoutV2)
    ensures l.rw_mask == 9, l.ro_mask == 6, forall|r:int| 0 <= r < 16 ==> {
        &&& #[trigger] l.offsets@[r] == if r == 1 { 256usize } else if r == 2 { 4352 } else if r == 3 { 8448 } else { 0 }
        &&& l.region_lens@[r] == if r == 0 { 256usize } else if r < 4 { 4096 } else { 0 }
    },
{
    let mut offsets = [0usize;16];
    offsets[1] = 256;
    offsets[2] = 4352;
    offsets[3] = 8448;
    let mut region_lens = [0usize;16];
    region_lens[0] = 256;
    region_lens[1] = 4096;
    region_lens[2] = 4096;
    region_lens[3] = 4096;
    LayoutV2 { offsets, region_lens, ro_mask:6, rw_mask:9 }
}
proof fn grid_eval(l: LayoutV2, m: Seq<i64>, regs: Seq<i64>)
    requires m.len() == 12544, regs.len() == 32, l.rw_mask == 9, l.ro_mask == 6,
        forall|r:int| 0 <= r < 16 ==> {
            &&& #[trigger] l.offsets@[r] == if r == 1 { 256usize } else if r == 2 { 4352 } else if r == 3 { 8448 } else { 0 }
            &&& l.region_lens@[r] == if r == 0 { 256usize } else if r < 4 { 4096 } else { 0 }
        },
    ensures ({
        let op = OpV2::ScatterFetchAdd { dst:0, idx:1, val:2, prev_dst:3 };
        let result = spec_eval_program_v2(seq![op],l,m,regs);
        let a = initial(l,m,regs).rs;
        &&& legal(l,initial(l,m,regs))
        &&& result.0
        &&& result.1.mem == scatter_result(m,a[0],a[3],a[1],a[2],RedOp::Add)
        &&& result.1.rs == a
    }),
{
    let s = initial(l,m,regs);
    let a = s.rs;
    assert forall|r:int| 0 <= r < 16 implies
        #[trigger] a[r].len <= 4096 && a[r].offset + a[r].len <= m.len() by {
        assert(a[r].offset == l.offsets@[r]);
    }
    assert forall|r:int,q:int| 0 <= r < 16 && 0 <= q < 16 && r != q implies
        spec_regions_disjoint_pair(#[trigger] a[r],#[trigger] a[q]) by {
        assert(a[r].offset == l.offsets@[r] && a[q].offset == l.offsets@[q]);
    }
    assert(spec_regions_wf(a,m.len() as int));
    assert(shape(s));
    assert(6u16 & 9u16 == 0u16) by(bit_vector);
    assert(legal(l,s));
    reveal_with_fuel(spec_prefix_v2,2);
    assert(permitted(Plan::Fetch(0,1,2,3),6,9)) by(compute_only);
}

spec fn grid_word(m: Seq<i64>, j: int, pile: bool) -> bool {
    m[256+j] == (if pile { 0int } else { j/16 }) && m[4352+j] == 1
}
pub fn lemma_ir_v2_non_vacuous_grid(pile: bool) -> (ok: bool)
    ensures ok,
{
    let mut m = [-9i64;12544];
    let mut c = 0usize;
    while c < 256
        invariant c <= 256, forall|j:int| 0 <= j < c ==> #[trigger] m@[j] == begin(j,pile),
        decreases 256-c,
    {
        m[c] = if pile { if c == 0 { 0 } else { 4096 } } else { (c*16) as i64 };
        c += 1;
    }
    let mut i = 0usize;
    while i < 4096
        invariant i <= 4096, forall|j:int| 0 <= j < 256 ==> #[trigger] m@[j] == begin(j,pile),
            forall|j:int| 0 <= j < i ==> #[trigger] grid_word(m@,j,pile),
        decreases 4096-i,
    {
        let ghost before = m@;
        m[256+i] = if pile { 0 } else { (i/16) as i64 };
        m[4352+i] = 1;
        assert forall|j:int| 0 <= j < i+1 implies #[trigger] grid_word(m@,j,pile) by {
            if j < i { assert(grid_word(before,j,pile)); }
        }
        i += 1;
    }
    let l = grid_layout();
    let op = OpV2::ScatterFetchAdd { dst:0, idx:1, val:2, prev_dst:3 };
    let prog = [op];
    let mut regs = [0i64;32];
    let ghost pre = initial(l,m@,regs@);
    proof {
        assert(prog@ =~= seq![op]);
        grid_eval(l,m@,regs@);
        let a = pre.rs;
        assert(a[0].offset == l.offsets@[0] && a[1].offset == l.offsets@[1]
            && a[2].offset == l.offsets@[2] && a[3].offset == l.offsets@[3]);
        assert forall|j:int| 0 <= j < 4096 implies #[trigger] m@[256+j] == (if pile { 0int } else { j/16 }) && m@[4352+j] == 1 by {
            assert(grid_word(m@,j,pile));
        }
        grid_result(m@,a[0],a[3],a[1],a[2],pile);
    }
    let r = eval_program_v2(&prog,&l,&mut m,&mut regs);
    assert(r.ok);
    assert(r.active_lens@[4] == 0);
    assert forall|j:int| 0 <= j < 4096 implies #[trigger] m@[8448+j] == j by {
        let a = pre.rs;
        assert(scatter_result(pre.mem,a[0],a[3],a[1],a[2],RedOp::Add)[8448+j] == j);
    }
    let mut j = 0usize;
    while j < 4096
        invariant j <= 4096, forall|k:int| 0 <= k < 4096 ==> #[trigger] m@[8448+k] == k,
        decreases 4096-j,
    {
        if m[8448+j] != j as i64 { return false; }
        j += 1;
    }
    r.ok && r.active_lens[0] == 256 && r.active_lens[1] == 4096 && r.active_lens[4] == 0
}

proof fn dropped(m: Seq<i64>, d: RegionDesc, p: RegionDesc, a: Seq<Pair>)
    requires fits(d,m.len() as int), fits(p,m.len() as int),
        forall|j:int| 0 <= j < a.len() ==> !hit(#[trigger] a[j].0,d),
    ensures ({
        let t = scatter(m,d,p,RedOp::Add,a);
        &&& t.len() == m.len()
        &&& forall|k:int| 0 <= k < m.len() ==> #[trigger] t[k] ==
            if inside(p,k) && k < p.offset+a.len() { -1i64 } else { m[k] }
    }),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|j:int| 0 <= j < b.len() implies !hit(#[trigger] b[j].0,d) by { assert(a[j] == b[j]); }
        dropped(m,d,p,b);
        assert(!hit(a[a.len()-1].0,d));
        let t = scatter(m,d,p,RedOp::Add,a);
        assert forall|k:int| 0 <= k < m.len() implies #[trigger] t[k] ==
            if inside(p,k) && k < p.offset+a.len() { -1i64 } else { m[k] } by {
            let u = scatter(m,d,p,RedOp::Add,b);
            assert(u[k] == if inside(p,k) && k < p.offset+b.len() { -1i64 } else { m[k] });
        }
    }
}

pub fn lemma_ir_v2_non_vacuous_oob(zero_dst: bool) -> (ok: bool)
    ensures ok,
{
    let mut m = [37i64;270];
    m[256] = -1;
    m[257] = 256;
    m[258] = 4096;
    m[259] = 4608;
    m[260] = -513;
    m[261] = i64::MIN;
    let d = RegionDesc { offset:0, len:if zero_dst { 0 } else { 256 } };
    let x = RegionDesc { offset:256, len:6 };
    let v = RegionDesc { offset:0, len:0 };
    let p = RegionDesc { offset:262, len:8 };
    let ghost before = m@;
    let ghost rows = pairs(m@,x,v,RedOp::Add);
    proof {
        assert forall|i:int| 0 <= i < rows.len() implies !hit(#[trigger] rows[i].0,d) by {
            assert(rows[i].0 == m@[256+i]);
        }
        dropped(m@,d,p,rows);
    }
    run_scatter(&mut m,d,p,x,v,RedOp::Add);
    assert forall|k:int| 0 <= k < 270 && (k < 256 || k >= 262) implies
        #[trigger] m@[k] == if k < 256 { 37i64 } else { -1i64 } by {
        let t = scatter(before,d,p,RedOp::Add,rows);
        assert(t[k] == if inside(p,k) && k < p.offset+rows.len() { -1i64 } else { before[k] });
    }
    let mut k = 0usize;
    while k < 270
        invariant k <= 270, forall|i:int| 0 <= i < 270 && (i < 256 || i >= 262) ==>
            #[trigger] m@[i] == if i < 256 { 37i64 } else { -1i64 },
        decreases 270-k,
    {
        if (k < 256 && m[k] != 37) || (k >= 262 && m[k] != -1) { return false; }
        k += 1;
    }
    true
}

}
