#![no_std]
use vstd::prelude::*;
verus! {
pub const MAX_COLS: usize = 512;
pub const MAX_ROWS: usize = 256;
pub const GRID_CAP: usize = 131_072;
pub const CELL_WIDE_HEAD: u16 = 1;
pub const CELL_WIDE_TAIL: u16 = 2;
pub const CELL_LOSSY: u16 = 4;
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq)]
pub struct Cell { pub glyph: u32, pub hl_id: u16, pub flags: u16 }
pub const BLANK: Cell = Cell { glyph: 32, hl_id: 0, flags: 0 };
#[derive(Copy, Clone, Eq, PartialEq)]
pub struct StepStats { pub steps: u32, pub cells: u32 }
pub const ZERO: StepStats = StepStats { steps: 0, cells: 0 };
#[repr(C)]
pub struct GridMeta { rows: u16, cols: u16, row_map: [u16; 256] }

pub open spec fn perm(a: Seq<u16>, n: int) -> bool {
    &&& a.len() == 256 && 0 <= n <= 256
    &&& forall|i:int| 0 <= i < n ==> #[trigger] a[i] < n
    &&& forall|i:int,j:int| 0 <= i < n && 0 <= j < n && i != j ==> #[trigger] a[i] != #[trigger] a[j]
    &&& forall|i:int| n <= i < 256 ==> #[trigger] a[i] == i
}

fn identity() -> (a: [u16; 256])
    ensures forall|i:int| 0 <= i < 256 ==> #[trigger] a@[i] == i,
{
    let mut a = [0u16; 256];
    let mut i = 0usize;
    while i < 256
        invariant i <= 256, forall|j:int| 0 <= j < i ==> #[trigger] a@[j] == j,
        decreases 256-i,
    { a[i] = i as u16; i += 1; }
    a
}

spec fn mirror(i:int, lo:int, hi:int) -> int {
    if lo <= i < hi { lo + hi - 1 - i } else { i }
}

fn reverse_slice(a: &mut [u16; 256], lo:usize, hi:usize, n:usize) -> (swaps:u32)
    requires perm(old(a)@, n as int), lo <= hi <= n,
    ensures perm(final(a)@, n as int), swaps == (hi-lo)/2,
        forall|i:int| 0 <= i < 256 ==> #[trigger] final(a)@[i] == old(a)@[mirror(i,lo as int,hi as int)],
    no_unwind
{
    let mut k = 0usize;
    while k < (hi-lo)/2
        invariant lo <= hi <= n <= 256, k <= (hi-lo)/2,
            forall|i:int| 0 <= i < 256 ==> #[trigger] a@[i] ==
                old(a)@[if lo <= i < lo+k || hi-k <= i < hi {lo+hi-1-i} else {i}],
        decreases hi-lo-2*k,
    {
        let l = lo+k;
        let h = hi-1-k;
        let t = a[l];
        a[l] = a[h];
        a[h] = t;
        k += 1;
    }
    proof {
        assert forall|i:int| 0 <= i < 256 implies #[trigger] a@[i] == old(a)@[mirror(i,lo as int,hi as int)] by {}
        assert forall|i:int,j:int| 0 <= i < n && 0 <= j < n && i != j implies #[trigger] a@[i] != #[trigger] a@[j] by {
            assert(mirror(i,lo as int,hi as int) != mirror(j,lo as int,hi as int));
        }
    }
    k as u32
}

pub open spec fn source(i:int,t:int,b:int,d:int) -> int {
    if i < t || i >= b || d >= b-t || -d >= b-t { i }
    else if i+d >= b { i+d-(b-t) } else if i+d < t { i+d+(b-t) } else { i+d }
}

fn rotate(a:&mut [u16;256], t:usize, b:usize, d:i32, n:usize) -> (steps:u32)
    requires perm(old(a)@, n as int), t < b <= n, t-b < d < b-t,
    ensures perm(final(a)@, n as int), steps <= b-t,
        forall|i:int| 0 <= i < 256 ==> #[trigger] final(a)@[i] ==
            old(a)@[source(i,t as int,b as int,d as int)],
    no_unwind
{
    let mid = if d >= 0 { t + d as usize } else { b - (-d) as usize };
    let x = reverse_slice(a,t,mid,n);
    let ghost a1 = a@;
    let y = reverse_slice(a,mid,b,n);
    let ghost a2 = a@;
    let z = reverse_slice(a,t,b,n);
    proof {
        assert forall|i:int| 0 <= i < 256 implies #[trigger] a@[i] ==
            old(a)@[source(i,t as int,b as int,d as int)] by {
            let j = mirror(i,t as int,b as int);
            let k = mirror(j,mid as int,b as int);
            assert(a@[i] == a2[j]);
            assert(a2[j] == a1[k]);
            assert(a1[k] == old(a)@[mirror(k,t as int,mid as int)]);
        }
    }
    x+y+z
}

fn fill(cells: &mut [Cell], base:usize, end:usize, v:Cell) -> (count:u32)
    requires base <= end <= old(cells)@.len(), end <= GRID_CAP,
    ensures final(cells)@.len() == old(cells)@.len(), count == end-base,
        forall|i:int| 0 <= i < old(cells)@.len() ==> #[trigger] final(cells)@[i] ==
            if base <= i < end {v} else {old(cells)@[i]},
{
    let mut i = base;
    while i < end
        invariant base <= i <= end <= cells@.len(), end <= GRID_CAP,
            cells@.len() == old(cells)@.len(),
            forall|j:int| 0 <= j < cells@.len() ==> #[trigger] cells@[j] ==
                if base <= j < i {v} else {old(cells)@[j]},
        decreases end-i,
    { cells[i] = v; i += 1; }
    (i-base) as u32
}

impl GridMeta {
    pub closed spec fn h(self) -> int { self.rows as int }
    pub closed spec fn w(self) -> int { self.cols as int }
    pub closed spec fn map(self) -> Seq<u16> { self.row_map@ }
    pub open spec fn valid(self) -> bool { layout(self.map(),self.h(),self.w()) }
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { self.valid() }

    pub fn new() -> (m:Self) ensures m.h() == 0, m.w() == 0, m.valid() {
        Self { rows:0, cols:0, row_map:identity() }
    }
    pub fn rows(&self) -> (h:u16) ensures h == self.h(), self.valid() {
        proof { use_type_invariant(self); }
        self.rows
    }
    pub fn cols(&self) -> (w:u16) ensures w == self.w(), self.valid() {
        proof { use_type_invariant(self); }
        self.cols
    }
    pub fn row_map(&self) -> (a:&[u16;256]) ensures a@ == self.map() { &self.row_map }
    pub fn phys_row(&self, r:u16) -> (p:u16)
        ensures self.valid(), p == if r < self.h() {self.map()[r as int]} else {0},
    {
        proof { use_type_invariant(self); }
        if r < self.rows { self.row_map[r as usize] } else { 0 }
    }

    pub fn raw_resize(&mut self, cells:&mut [Cell], h:u16, w:u16) -> (ok:bool)
        ensures ok == (0 < h <= 256 && 0 < w <= 512 && old(cells)@.len() >= GRID_CAP),
            final(cells)@.len() == old(cells)@.len(),
            !ok ==> *final(self) == *old(self) && final(cells)@ == old(cells)@,
            ok ==> final(self).h() == h && final(self).w() == w && final(self).valid(),
            ok ==> forall|r:int| 0 <= r < 256 ==> #[trigger] final(self).map()[r] == r,
            ok ==> forall|i:int| 0 <= i < final(cells)@.len() ==> #[trigger] final(cells)@[i] ==
                if i/512 < h && i%512 < w { BLANK } else {old(cells)@[i]},
    {
        if h == 0 || h > 256 || w == 0 || w > 512 || cells.len() < GRID_CAP { return false; }
        *self = Self { rows:h, cols:w, row_map:identity() };
        let mut r = 0usize;
        let mut work = 0u32;
        while r < h as usize
            invariant r <= h <= 256, w <= 512, cells@.len() == old(cells)@.len() >= GRID_CAP,
                work == r*w, work <= r*512,
                forall|i:int| 0 <= i < cells@.len() ==> #[trigger] cells@[i] ==
                    if i/512 < r && i%512 < w {BLANK} else {old(cells)@[i]},
            decreases h-r,
        {
            work += fill(cells,r*512,r*512+w as usize,BLANK);
            assert((r+1)*w == r*w+w) by (nonlinear_arith);
            r += 1;
        }
        assert(work == h*w);
        true
    }

    pub fn raw_put_run(&self, cells:&mut [Cell], row:u16, col:u16, cell:Cell, repeat:u32)
        -> (res:(StepStats,u16,u16,u16))
        ensures self.valid(), final(cells)@.len() == old(cells)@.len(),
            res.0.cells == res.0.steps == res.3-res.2, res.0.cells <= 512,
            res.0.cells == if row < self.h() && col < self.w() && old(cells)@.len() >= GRID_CAP {
                if repeat < self.w()-col {repeat as int} else {self.w()-col}
            } else {0},
            res.0.cells > 0 ==> res.1 == self.map()[row as int] && res.2 == col &&
                res.1 < self.h() && res.3 <= self.w(),
            forall|i:int| 0 <= i < final(cells)@.len() ==> #[trigger] final(cells)@[i] ==
                if res.1*512+res.2 <= i < res.1*512+res.3 {cell} else {old(cells)@[i]},
    {
        proof { use_type_invariant(self); }
        if row >= self.rows || col >= self.cols || cells.len() < GRID_CAP { return (ZERO,0,0,0); }
        let p = self.row_map[row as usize];
        let end = if repeat < (self.cols-col) as u32 { col + repeat as u16 } else { self.cols };
        let n = fill(cells,p as usize*512+col as usize,p as usize*512+end as usize,cell);
        (StepStats {steps:n,cells:n},p,col,end)
    }
}

pub open spec fn in_rect(a:Seq<u16>, t:int, b:int, l:int, e:int, i:int) -> bool {
    l <= i%512 < e && exists|r:int| t <= r < b && #[trigger] a[r] == i/512
}

pub open spec fn spec_cell(m:GridMeta, cells:Seq<Cell>, r:int, c:int) -> Cell {
    cells[m.map()[r] * 512 + c]
}

fn copy_row(cells:&mut [Cell], dst:usize, src:usize, l:usize, e:usize) -> (count:u32)
    requires dst < 256, src < 256, dst != src, l < e <= 512, old(cells)@.len() >= GRID_CAP,
    ensures count == e-l, final(cells)@.len() == old(cells)@.len(),
        forall|i:int| 0 <= i < final(cells)@.len() ==> #[trigger] final(cells)@[i] ==
            if dst*512+l <= i < dst*512+e {old(cells)@[src*512+(i-dst*512)]} else {old(cells)@[i]},
{
    let mut c = l;
    while c < e
        invariant dst < 256, src < 256, dst != src, l <= c <= e <= 512,
            cells@.len() == old(cells)@.len() >= GRID_CAP,
            forall|i:int| 0 <= i < cells@.len() ==> #[trigger] cells@[i] ==
                if dst*512+l <= i < dst*512+c {old(cells)@[src*512+(i-dst*512)]} else {old(cells)@[i]},
        decreases e-c,
    {
        cells[dst*512+c] = cells[src*512+c];
        c += 1;
    }
    (c-l) as u32
}

spec fn moved(r:int, t:int, b:int, d:int, k:int) -> bool {
    if d > 0 { t <= r < t+k } else { b-k <= r < b }
}

fn partial(a:&[u16;256], cells:&mut [Cell], t:usize, b:usize, l:usize, e:usize, d:i32, n:usize) -> (count:u32)
    requires perm(a@,n as int), t < b <= n, l < e <= 512, t-b < d < b-t, d != 0,
        old(cells)@.len() >= GRID_CAP,
    ensures count <= (b-t)*(e-l), final(cells)@.len() == old(cells)@.len(),
        forall|i:int| 0 <= i < final(cells)@.len() && #[trigger] final(cells)@[i] != old(cells)@[i] ==>
            in_rect(a@,t as int,b as int,l as int,e as int,i),
        forall|r:int,c:int| t <= r < b && l <= c < e ==>
            #[trigger] final(cells)@[a@[r]*512+c] ==
            old(cells)@[a@[if t <= r+d < b {r+d} else {r}]*512+c],
{
    let amount = if d > 0 {d as usize} else {(-d) as usize};
    let mut k = 0usize;
    let mut work = 0u32;
    while k < b-t-amount
        invariant perm(a@,n as int), t < b <= n, l < e <= 512, d != 0,
            amount == if d > 0 {d as int} else {-d}, k+amount <= b-t,
            work == k*(e-l), work <= k*512,
            cells@.len() == old(cells)@.len() >= GRID_CAP,
            forall|i:int| 0 <= i < cells@.len() && #[trigger] cells@[i] != old(cells)@[i] ==>
                in_rect(a@,t as int,b as int,l as int,e as int,i),
            forall|r:int,c:int| t <= r < b && l <= c < e ==>
                #[trigger] cells@[a@[r]*512+c] ==
                old(cells)@[a@[if moved(r,t as int,b as int,d as int,k as int) {r+d} else {r}]*512+c],
        decreases b-t-amount-k,
    {
        let r = if d > 0 { t+k } else { b-1-k };
        let s = if d > 0 { r+amount } else { r-amount };
        let dst = a[r] as usize;
        let src = a[s] as usize;
        let ghost before = cells@;
        work += copy_row(cells,dst,src,l,e);
        proof {
            assert forall|i:int| 0 <= i < cells@.len() && #[trigger] cells@[i] != old(cells)@[i] implies
                in_rect(a@,t as int,b as int,l as int,e as int,i) by {
                if before[i] != cells@[i] { assert(a@[r as int] == i/512); }
            }
            assert forall|j:int,c:int| t <= j < b && l <= c < e implies
                #[trigger] cells@[a@[j]*512+c] ==
                old(cells)@[a@[if moved(j,t as int,b as int,d as int,k+1) {j+d} else {j}]*512+c] by {
                if j == r {
                    assert(before[src*512+c] == old(cells)@[src*512+c]);
                } else {
                    assert(a@[j] != dst);
                    assert(cells@[a@[j]*512+c] == before[a@[j]*512+c]);
                }
            }
            assert((k+1)*(e-l) == k*(e-l)+(e-l)) by (nonlinear_arith);
        }
        k += 1;
    }
    assert(k*(e-l) <= (b-t)*(e-l)) by (nonlinear_arith) requires k <= b-t, e >= l;
    work
}

impl GridMeta {
    pub open spec fn accepts(self, len:nat, t:u16, b:u16, l:u16, e:u16) -> bool {
        t < b <= self.h() && l < e <= self.w() && len >= GRID_CAP
    }

    pub fn raw_scroll_region(&mut self,cells:&mut [Cell],t:u16,b:u16,l:u16,e:u16,d:i32)
        -> (res:(bool,StepStats,bool))
        ensures old(self).valid(), final(self).valid(), final(self).h() == old(self).h(),
            final(self).w() == old(self).w(), final(cells)@.len() == old(cells)@.len(),
            res.0 == old(self).accepts(old(cells)@.len(),t,b,l,e),
            res.2 == (res.0 && (l != 0 || e != old(self).w()) && d != 0 && t-b < d < b-t),
            !res.0 ==> res.1 == ZERO && *final(self) == *old(self),
            res.0 ==> res.2 || (res.1.cells == 0 && res.1.steps <= b-t <= 256),
            !res.2 ==> final(cells)@ == old(cells)@,
            res.0 && !res.2 ==> forall|r:int| 0 <= r < 256 ==> #[trigger] final(self).map()[r] ==
                old(self).map()[source(r,t as int,b as int,d as int)],
            res.2 ==> *final(self) == *old(self) && res.1.steps == res.1.cells <= (b-t)*(e-l),
            res.2 ==> forall|i:int| 0 <= i < final(cells)@.len() && #[trigger] final(cells)@[i] != old(cells)@[i] ==>
                in_rect(old(self).map(),t as int,b as int,l as int,e as int,i),
            res.0 ==> forall|r:int,c:int| t <= r < b && l <= c < e && t <= r+d < b ==>
                #[trigger] spec_cell(*final(self),final(cells)@,r,c) == spec_cell(*old(self),old(cells)@,r+d,c),
    {
        proof { use_type_invariant(&*self); }
        if t >= b || b > self.rows || l >= e || e > self.cols || cells.len() < GRID_CAP {
            return (false,ZERO,false);
        }
        let len = (b-t) as i32;
        if d == 0 || d <= -len || d >= len { return (true,ZERO,false); }
        let n = self.rows as usize;
        if l == 0 && e == self.cols {
            let steps = rotate(&mut self.row_map,t as usize,b as usize,d,n);
            (true,StepStats {steps,cells:0},false)
        } else {
            let count = partial(&self.row_map,cells,t as usize,b as usize,l as usize,e as usize,d,n);
            (true,StepStats {steps:count,cells:count},true)
        }
    }
}

pub open spec fn layout(a:Seq<u16>,h:int,w:int) -> bool { 0 <= w <= 512 && perm(a,h) }
pub open spec fn sample(d:int) -> Seq<u16> {
    Seq::new(256,|i:int| source(i,0,4,d) as u16)
}
pub proof fn lemma_term_grid_non_vacuous()
    ensures layout(sample(0),4,8), layout(sample(1),4,8), layout(sample(-1),4,8),
        sample(1)[0] == 1, sample(1)[3] == 0, sample(-1)[0] == 3,
{
    let a = Seq::new(256,|i:int| i as u16);
    assert(perm(a,4));
    assert(sample(0) =~= a);
    assert forall|i:int,j:int| 0 <= i < 4 && 0 <= j < 4 && i != j implies
        #[trigger] sample(1)[i] != #[trigger] sample(1)[j] by {}
    assert forall|i:int,j:int| 0 <= i < 4 && 0 <= j < 4 && i != j implies
        #[trigger] sample(-1)[i] != #[trigger] sample(-1)[j] by {}
    assert(0 < 8 <= 512);
    assert(source(0,0,4,1) == 1 && source(3,0,4,1) == 0);
}
}
