#![no_std]
use vstd::prelude::*;
use term_grid::*;
verus! {
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq)]
pub struct DirtySpan { pub start:u16, pub end:u16 }
pub const EMPTY: DirtySpan = DirtySpan {start:0,end:0};
pub struct DirtyTracker {
    rows:u16, cols:u16, dirty_bits:[u64;4], spans:[DirtySpan;256],
}

pub open spec fn bit(x:u64, b:int) -> bool { (x & (1u64 << (b as u64))) != 0 }
proof fn lemma_set_bit_self(x:u64, b:u64)
    requires b < 64,
    ensures bit(x | (1u64 << b),b as int),
{
    assert(b < 64 ==> ((x | (1u64 << b)) & (1u64 << b)) != 0) by (bit_vector);
}
proof fn lemma_set_bit_other(x:u64, b:u64, c:u64)
    requires b < 64, c < 64, b != c,
    ensures bit(x | (1u64 << b),c as int) == bit(x,c as int),
{
    assert(b < 64 && c < 64 && b != c ==>
        ((x | (1u64 << b)) & (1u64 << c)) == (x & (1u64 << c))) by (bit_vector);
}
proof fn lemma_zero_word_no_bits(b:int)
    requires 0 <= b < 64,
    ensures !bit(0,b),
{
    let c = b as u64;
    assert(0u64 & (1u64 << c) == 0) by (bit_vector);
}
proof fn lemma_word_bit_bounds(r:int)
    requires 0 <= r < 256,
    ensures 0 <= r/64 < 4, 0 <= r%64 < 64, r == r/64*64+r%64,
{}

pub open spec fn span_len(s:DirtySpan) -> nat { (s.end-s.start) as nat }
pub open spec fn spec_dirty_sum(a:Seq<DirtySpan>, n:int) -> nat decreases n {
    if n <= 0 {0} else {spec_dirty_sum(a,n-1)+span_len(a[n-1])}
}
pub open spec fn nonzero_words(a:Seq<u64>, n:int) -> nat decreases n {
    if n <= 0 {0} else {nonzero_words(a,n-1)+if a[n-1] == 0 {0nat} else {1nat}}
}
proof fn skip(a:Seq<DirtySpan>, i:int, j:int)
    requires 0 <= i <= j <= 256, forall|p:int| i <= p < j ==> #[trigger] a[p] == EMPTY,
    ensures spec_dirty_sum(a,j) == spec_dirty_sum(a,i),
    decreases j-i,
{
    if j > i { skip(a,i,j-1); assert(a[j-1] == EMPTY); }
}

impl DirtyTracker {
    pub closed spec fn h(self) -> int { self.rows as int }
    pub closed spec fn w(self) -> int { self.cols as int }
    pub closed spec fn table(self) -> Seq<DirtySpan> { self.spans@ }
    pub closed spec fn bits(self) -> Seq<u64> { self.dirty_bits@ }
    pub open spec fn active(self,i:int) -> bool { 0 <= i && i/512 < self.h() && i%512 < self.w() }
    pub open spec fn covered(self,p:int,c:int) -> bool {
        self.table()[p].start <= c < self.table()[p].end
    }
    pub open spec fn marked(self,i:int) -> bool { self.active(i) && self.covered(i/512,i%512) }
    pub open spec fn synced(self,live:Seq<Cell>,comm:Seq<Cell>) -> bool {
        forall|i:int| self.active(i) && !self.marked(i) ==> #[trigger] live[i] == comm[i]
    }
    spec fn coupled(h:int,w:int,sp:Seq<DirtySpan>,words:Seq<u64>) -> bool {
        &&& 0 <= h <= 256 && 0 <= w <= 512
        &&& forall|p:int| 0 <= p < 256 ==> {
            let s = #[trigger] sp[p];
            let set = bit(words[p/64],p%64);
            &&& set == (s.start < s.end)
            &&& s.end <= w
            &&& !set ==> s == EMPTY
            &&& p >= h ==> !set
        }
    }
    pub closed spec fn valid(self) -> bool { Self::coupled(self.h(),self.w(),self.table(),self.bits()) }
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { self.valid() }

    pub fn new() -> (d:Self) ensures d.valid(), d.h() == 0, d.w() == 0 {
        Self::clean(0,0)
    }

    fn clean(h:u16,w:u16) -> (d:Self)
        requires h <= 256, w <= 512,
        ensures d.h() == h, d.w() == w, d.valid(),
            forall|p:int| 0 <= p < 4 ==> #[trigger] d.bits()[p] == 0,
            forall|p:int| 0 <= p < 256 ==> #[trigger] d.table()[p] == EMPTY,
    {
        proof { assert forall|b:int| 0 <= b < 64 implies !#[trigger] bit(0,b) by { lemma_zero_word_no_bits(b); } }
        Self {rows:h,cols:w,dirty_bits:[0u64;4],spans:[EMPTY;256]}
    }

    pub open spec fn grows(self,prev:Self) -> bool {
        self.h() == prev.h() && self.w() == prev.w() &&
        forall|p:int,c:int| 0 <= p < 256 && prev.covered(p,c) ==> #[trigger] self.covered(p,c)
    }

    pub fn mark_span(&mut self, row:u16, start:u16, end:u16)
        ensures final(self).grows(*old(self)), final(self).valid(),
            forall|c:int| row < old(self).h() && start <= c < end && c < old(self).w() ==>
                #[trigger] final(self).covered(row as int,c),
            forall|p:int| 0 <= p < 256 && p != row ==> #[trigger] final(self).table()[p] == old(self).table()[p],
            row >= old(self).h() || start >= end || start >= old(self).w() ==> *final(self) == *old(self),
            row < old(self).h() && start < end && start < old(self).w() ==> {
                let prev = old(self).table()[row as int];
                let now = final(self).table()[row as int];
                let stop = if end > old(self).w() {old(self).w()} else {end as int};
                &&& now.start == if prev.end != 0 && prev.start < start {prev.start} else {start}
                &&& now.end == if prev.end > stop {prev.end as int} else {stop}
            },
    {
        proof { use_type_invariant(&*self); }
        let stop = if end > self.cols { self.cols } else { end };
        if row >= self.rows || start >= stop { return; }
        let p = row as usize;
        let old_span = self.spans[p];
        let a = if old_span.end != 0 && old_span.start < start {old_span.start} else {start};
        let e = if old_span.end > stop {old_span.end} else {stop};
        Self::set(self.rows,self.cols,&mut self.dirty_bits,&mut self.spans,p,DirtySpan {start:a,end:e});
    }

    fn set(h:u16,w:u16,words:&mut [u64;4], spans:&mut [DirtySpan;256], p:usize, s:DirtySpan)
        requires p < h, s.start < s.end <= w, Self::coupled(h as int,w as int,old(spans)@,old(words)@),
        ensures Self::coupled(h as int,w as int,final(spans)@,final(words)@), final(spans)@ == old(spans)@.update(p as int,s),
            forall|j:int| 0 <= j < 256 ==> #[trigger] bit(final(words)@[j/64],j%64) ==
                (j == p || bit(old(words)@[j/64],j%64)),
        no_unwind
    {
        let w = p/64;
        let b = (p%64) as u64;
        let word = words[w];
        words[w] = word | (1u64 << b);
        spans[p] = s;
        proof {
            lemma_word_bit_bounds(p as int);
            lemma_set_bit_self(word,b);
            assert forall|j:int| 0 <= j < 256 implies #[trigger] bit(words@[j/64],j%64) ==
                (j == p || bit(old(words)@[j/64],j%64)) by {
                if j/64 == w && j != p { lemma_set_bit_other(word,b,(j%64) as u64); }
            }
        }
    }

    pub open spec fn full(self) -> bool {
        forall|i:int| self.active(i) ==> #[trigger] self.marked(i)
    }

    pub fn mark_all(&mut self)
        ensures final(self).full(), final(self).grows(*old(self)), final(self).valid(),
    {
        proof { use_type_invariant(&*self); }
        let mut r = 0u16;
        while r < self.rows
            invariant self.valid(), self.grows(*old(self)), r <= self.rows,
                forall|p:int,c:int| 0 <= p < r && 0 <= c < self.w() ==> #[trigger] self.covered(p,c),
            decreases self.rows-r,
        {
            let w = self.cols;
            self.mark_span(r,0,w);
            r += 1;
        }
    }

    fn reset(&mut self,h:u16,w:u16)
        requires h <= 256, w <= 512,
        ensures final(self).h() == h, final(self).w() == w, final(self).valid(),
            forall|p:int| 0 <= p < 4 ==> #[trigger] final(self).bits()[p] == 0,
            forall|p:int| 0 <= p < 256 ==> #[trigger] final(self).table()[p] == EMPTY,
    {
        *self = Self::clean(h,w);
    }
}

pub open spec fn marked_update(prev:DirtyTracker, next:DirtyTracker, a:Seq<Cell>, z:Seq<Cell>) -> bool {
    &&& z.len() == a.len()
    &&& forall|i:int| 0 <= i < a.len() && #[trigger] z[i] != a[i] ==> next.marked(i)
    &&& forall|i:int| next.active(i) && (!prev.active(i) || prev.marked(i)) ==> #[trigger] next.marked(i)
}

pub proof fn lemma_synced(prev:DirtyTracker, next:DirtyTracker, a:Seq<Cell>, z:Seq<Cell>, comm:Seq<Cell>)
    requires marked_update(prev,next,a,z), prev.synced(a,comm), a.len() >= GRID_CAP, next.valid(),
    ensures next.synced(z,comm),
{
    assert forall|i:int| next.active(i) && !next.marked(i) implies #[trigger] z[i] == comm[i] by {
        assert(i < GRID_CAP);
    }
}

pub fn resize_marked(m:&mut GridMeta, d:&mut DirtyTracker, a:&mut [Cell], h:u16, w:u16) -> (ok:bool)
    ensures ok == (0 < h <= 256 && 0 < w <= 512 && old(a)@.len() >= GRID_CAP),
        ok ==> final(d).h() == final(m).h() == h && final(d).w() == final(m).w() == w && final(d).full(),
        !ok ==> *final(d) == *old(d) && *final(m) == *old(m),
        marked_update(*old(d),*final(d),old(a)@,final(a)@),
{
    if !m.raw_resize(a,h,w) { return false; }
    d.reset(h,w);
    d.mark_all();
    true
}

pub fn clear_marked(m:&mut GridMeta, d:&mut DirtyTracker, a:&mut [Cell]) -> (ok:bool)
    ensures ok ==> final(d).full(),
        marked_update(*old(d),*final(d),old(a)@,final(a)@),
        final(m).h() == old(m).h(), final(m).w() == old(m).w(),
{
    let h = m.rows();
    let w = m.cols();
    resize_marked(m,d,a,h,w)
}

pub fn put_run_marked(m:&mut GridMeta, d:&mut DirtyTracker, a:&mut [Cell],
    r:u16,c:u16,v:Cell,repeat:u32) -> (s:StepStats)
    ensures *final(m) == *old(m), final(d).grows(*old(d)),
        marked_update(*old(d),*final(d),old(a)@,final(a)@),
        s.cells == s.steps <= 512,
{
    if m.rows() != d.rows || m.cols() != d.cols { return ZERO; }
    let (stats,p,start,end) = m.raw_put_run(a,r,c,v,repeat);
    d.mark_span(p,start,end);
    proof {
        assert forall|i:int| 0 <= i < old(a)@.len() && #[trigger] a@[i] != old(a)@[i]
            implies d.marked(i) by { assert(i/512 == p); }
    }
    stats
}

fn mark_region(m:&GridMeta,d:&mut DirtyTracker,t:u16,b:u16,l:u16,e:u16)
    requires m.valid(), t < b <= m.h(), l < e <= m.w(), m.h() == old(d).h(), m.w() == old(d).w(),
    ensures final(d).grows(*old(d)),
        forall|r:int,c:int| t <= r < b && l <= c < e ==> #[trigger] final(d).covered(m.map()[r] as int,c),
{
    let mut i = t;
    while i < b
        invariant m.valid(), t <= i <= b <= m.h(), l < e <= m.w(), m.h() == d.h(), m.w() == d.w(),
            d.grows(*old(d)),
            forall|r:int,c:int| t <= r < i && l <= c < e ==> #[trigger] d.covered(m.map()[r] as int,c),
        decreases b-i,
    {
        let p = m.phys_row(i);
        d.mark_span(p,l,e);
        i += 1;
    }
}

pub fn scroll_marked(m:&mut GridMeta,d:&mut DirtyTracker,a:&mut [Cell],t:u16,b:u16,l:u16,e:u16,delta:i32)
    -> (res:(bool,StepStats,bool))
    ensures marked_update(*old(d),*final(d),old(a)@,final(a)@),
        final(d).grows(*old(d)),
        !res.2 ==> *final(d) == *old(d) && final(a)@ == old(a)@,
        l == 0 && e == old(m).w() ==> !res.2 && res.1.cells == 0 && res.1.steps <= 256,
{
    if m.rows() != d.rows || m.cols() != d.cols { return (false,ZERO,false); }
    let res = m.raw_scroll_region(a,t,b,l,e,delta);
    if res.2 {
        mark_region(m,d,t,b,l,e);
        proof {
            assert forall|i:int| 0 <= i < old(a)@.len() && #[trigger] a@[i] != old(a)@[i] implies d.marked(i) by {
                let r = choose|r:int| t <= r < b && #[trigger] m.map()[r] == i/512;
                assert(d.covered(m.map()[r] as int,i%512));
            }
        }
    }
    res
}


fn copy_span(live:&[Cell], comm:&mut [Cell], p:usize, s:DirtySpan) -> (n:u32)
    requires p < 256, s.start <= s.end <= 512, live@.len() >= GRID_CAP, old(comm)@.len() >= GRID_CAP,
    ensures n == span_len(s), final(comm)@.len() == old(comm)@.len(),
        forall|i:int| 0 <= i < final(comm)@.len() ==> #[trigger] final(comm)@[i] ==
            if i/512 == p && s.start <= i%512 < s.end {live@[i]} else {old(comm)@[i]},
{
    let mut c = s.start;
    let mut count = 0u32;
    while c < s.end
        invariant p < 256, s.start <= c <= s.end <= 512, count == c-s.start,
            live@.len() >= GRID_CAP, comm@.len() == old(comm)@.len() >= GRID_CAP,
            forall|i:int| 0 <= i < comm@.len() ==> #[trigger] comm@[i] ==
                if i/512 == p && s.start <= i%512 < c {live@[i]} else {old(comm)@[i]},
        decreases s.end-c,
    {
        let i = p*512+c as usize;
        comm[i] = live[i];
        count += 1;
        c += 1;
    }
    count
}

impl DirtyTracker {
    spec fn progress(self,live:Seq<Cell>,old_comm:Seq<Cell>,comm:Seq<Cell>,r:int) -> bool {
        forall|i:int| 0 <= i < comm.len() ==> #[trigger] comm[i] ==
            if i/512 < r && self.marked(i) {live[i]} else {old_comm[i]}
    }

    fn copy_word(&self,live:&[Cell],comm:&mut [Cell],base:usize) -> (res:StepStats)
        requires self.valid(), base <= 192, live@.len() >= GRID_CAP, old(comm)@.len() >= GRID_CAP,
        ensures res.cells + spec_dirty_sum(self.table(),base as int) == spec_dirty_sum(self.table(),base+64),
            res.cells <= 64*512, res.steps == 64+res.cells,
            final(comm)@.len() == old(comm)@.len(),
            forall|i:int| 0 <= i < final(comm)@.len() ==> #[trigger] final(comm)@[i] ==
                if base <= i/512 < base+64 && self.marked(i) {live@[i]} else {old(comm)@[i]},
    {
        let mut r = base;
        let mut count = 0u32;
        let mut checks = 0u32;
        while r < base+64
            invariant self.valid(), base <= 192, base <= r <= base+64, checks == r-base,
                live@.len() >= GRID_CAP, comm@.len() == old(comm)@.len() >= GRID_CAP,
                count + spec_dirty_sum(self.table(),base as int) == spec_dirty_sum(self.table(),r as int),
                count <= (r-base)*512,
                forall|i:int| 0 <= i < comm@.len() ==> #[trigger] comm@[i] ==
                    if base <= i/512 < r && self.marked(i) {live@[i]} else {old(comm)@[i]},
            decreases base+64-r,
        {
            let span = self.spans[r];
            checks += 1;
            if span.end > 0 {
                count += copy_span(live,comm,r,span);
            }
            assert(spec_dirty_sum(self.table(),r+1) == spec_dirty_sum(self.table(),r as int)+span_len(span));
            r += 1;
        }
        StepStats {steps:checks+count,cells:count}
    }

    pub fn pack_dirty(&mut self,live:&[Cell],comm:&mut [Cell],out_spans:&mut [DirtySpan;256]) -> (res:StepStats)
        ensures final(comm)@.len() == old(comm)@.len(),
            final(self).h() == old(self).h(), final(self).w() == old(self).w(),
            live@.len() < GRID_CAP || old(comm)@.len() < GRID_CAP ==>
                res == ZERO && *final(self) == *old(self) && final(comm)@ == old(comm)@ && final(out_spans)@ == old(out_spans)@,
            live@.len() >= GRID_CAP && old(comm)@.len() >= GRID_CAP ==> {
                &&& res.cells == spec_dirty_sum(old(self).table(),old(self).h())
                &&& res.steps <= 4+64*nonzero_words(old(self).bits(),4)+res.cells
                &&& final(out_spans)@ == old(self).table()
                &&& forall|w:int| 0 <= w < 4 ==> #[trigger] final(self).bits()[w] == 0
                &&& forall|p:int| 0 <= p < 256 ==> #[trigger] final(self).table()[p] == EMPTY
                &&& old(self).synced(live@,old(comm)@) ==> forall|i:int| old(self).active(i) ==>
                    #[trigger] final(comm)@[i] == live@[i]
            },
    {
        if comm.len() < GRID_CAP || live.len() < GRID_CAP { return ZERO; }
        proof { use_type_invariant(&*self); }
        // Two fixed table operations (publish and reset). Steps count word tests,
        // nonempty-word row tests and cell copies, not machine instructions.
        *out_spans = self.spans;
        let mut w = 0usize;
        let mut cells = 0u32;
        let mut steps = 0u32;
        while w < 4
            invariant self.valid(), w <= 4, *self == *old(self),
                live@.len() >= GRID_CAP, comm@.len() == old(comm)@.len() >= GRID_CAP,
                cells == spec_dirty_sum(self.table(),w*64), cells <= w*64*512,
                steps == w+64*nonzero_words(self.bits(),w as int)+cells, steps <= w*32833,
                self.progress(live@,old(comm)@,comm@,w*64),
            decreases 4-w,
        {
            let ghost before = comm@;
            steps += 1;
            if self.dirty_bits[w] != 0 {
                let n = self.copy_word(live,comm,w*64);
                cells += n.cells;
                steps += n.steps;
            } else {
                proof {
                    assert forall|p:int| w*64 <= p < w*64+64 implies #[trigger] self.spans@[p] == EMPTY by {
                        lemma_zero_word_no_bits(p%64);
                        assert(p/64 == w);
                    }
                    skip(self.table(),w*64,w*64+64);
                }
            }
            proof {
                assert forall|i:int| 0 <= i < comm@.len() implies #[trigger] comm@[i] ==
                    if i/512 < w*64+64 && self.marked(i) {live@[i]} else {old(comm)@[i]} by {
                    assert(before[i] == if i/512 < w*64 && self.marked(i) {live@[i]} else {old(comm)@[i]});
                }
                assert(nonzero_words(self.bits(),w+1) == nonzero_words(self.bits(),w as int)
                    + if self.bits()[w as int] == 0 {0nat} else {1nat});
            }
            w += 1;
        }
        proof {
            skip(self.table(),self.h(),256);
            assert forall|i:int| self.active(i) && self.synced(live@,old(comm)@) implies
                #[trigger] comm@[i] == live@[i] by { assert(i < GRID_CAP); }
        }
        let h = self.rows;
        let cols = self.cols;
        self.reset(h,cols);
        StepStats {steps,cells}
    }
}
pub closed spec fn example() -> bool {
    let z = Seq::new(256,|_:int| EMPTY);
    let words = Seq::new(4,|_:int| 0u64);
    let s = z.update(0,DirtySpan {start:1,end:2});
    &&& DirtyTracker::coupled(4,8,z,words)
    &&& DirtyTracker::coupled(4,8,s,words.update(0,1))
    &&& spec_dirty_sum(z,4) == 0 && spec_dirty_sum(s,4) == 1
    &&& s[0].start <= 1 < s[0].end
}
pub proof fn lemma_term_dirty_non_vacuous() ensures example() {
    term_grid::lemma_term_grid_non_vacuous();
    let z = Seq::new(256,|_:int| EMPTY);
    let words = Seq::new(4,|_:int| 0u64);
    assert forall|b:int| 0 <= b < 64 implies !#[trigger] bit(0,b) by { lemma_zero_word_no_bits(b); }
    assert(DirtyTracker::coupled(4,8,z,words));
    let s = z.update(0,DirtySpan {start:1,end:2});
    let bits = words.update(0,1);
    lemma_set_bit_self(0,0);
    assert(0u64 | (1u64 << 0u64) == 1) by (bit_vector);
    assert forall|j:int| 1 <= j < 64 implies !#[trigger] bit(1,j) by { lemma_set_bit_other(0,0,j as u64); }
    assert(DirtyTracker::coupled(4,8,s,bits));
    skip(z,0,4);
    skip(s,1,4);
    assert(spec_dirty_sum(s,1) == spec_dirty_sum(s,0)+1);
    assert(spec_dirty_sum(s,4) == 1);
}

}
