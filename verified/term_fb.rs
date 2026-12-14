#![no_std]
use vstd::prelude::*;
use term_grid::*;
use term_dirty::*;

verus! {
// rows/cols are fitted capacity. last_h/last_w are the painted extent,
// initially empty so even a clean first frame forces a full repaint.
pub struct FbSync {
    fb_w: u32, fb_h: u32, ppsl: u32, cw: u32, ch: u32, y_off: u32,
    rows: u16, cols: u16, last_h: u16, last_w: u16,
    fb_map: [u16; 256],
}
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct FbPlanStats {
    pub ok: bool, pub resized: bool, pub dirty_rows: u32, pub dirty_cells: u32, pub wc_pixels: u32,
}

// One multiplication lemma covers fitting, pixel coordinates, bands,
// stride padding, transfer accounting and distinct coordinates.
proof fn axis(i:int, n:int, unit:int, sub:int) by (nonlinear_arith)
    requires 0 <= i < n, 0 <= sub < unit,
    ensures 0 <= i*unit <= i*unit+sub < (i+1)*unit <= n*unit,
        (i+1)*unit == i*unit+unit,
        n <= 8192 && unit <= 8192 ==> n*unit <= 67108864,
        n <= 256 && unit <= 262144 ==> n*unit <= 67108864,
{}

fn fit(span:u32, unit:u32, cap:u16) -> (n:u16)
    requires 0 < unit <= 64, span <= 4096,
    ensures n == if span/unit < cap { (span/unit) as int } else { cap as int }, n*unit <= span, unit <= span && cap > 0 ==> n > 0,
{
    let q = span/unit;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(span as int,unit as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(span as int,unit as int);
        vstd::arithmetic::mul::lemma_mul_is_commutative(q as int, unit as int);
        assert(q*unit <= span);
        if q == 0 {
            vstd::arithmetic::mul::lemma_mul_basics(unit as int);
            assert(span < unit);
        }
        if cap < q { axis(cap as int,q as int,unit as int,0); }
    }
    if q < cap as u32 { q as u16 } else { cap }
}
proof fn extend_perm(a:Seq<u16>, h:int, n:int)
    requires perm(a,h), h <= n <= 256,
    ensures perm(a,n),
{
    assert forall|i:int,j:int| 0 <= i < n && 0 <= j < n && i != j implies
        #[trigger] a[i] != #[trigger] a[j] by {}
}
impl FbSync {
    pub closed spec fn h(self) -> int { self.last_h as int }
    pub closed spec fn w(self) -> int { self.last_w as int }
    pub closed spec fn height(self) -> int { self.rows as int }
    pub closed spec fn width(self) -> int { self.cols as int }
    pub closed spec fn map(self) -> Seq<u16> { self.fb_map@ }
    pub closed spec fn xres(self) -> int { self.fb_w as int }
    pub closed spec fn yres(self) -> int { self.fb_h as int }
    pub closed spec fn pitch(self) -> int { self.ppsl as int }
    pub closed spec fn top(self) -> int { self.y_off as int }
    pub closed spec fn dx(self) -> int { self.cw as int }
    pub closed spec fn dy(self) -> int { self.ch as int }
    pub open spec fn valid(self) -> bool {
        &&& 0 < self.height() <= 256 && 0 < self.width() <= 512
        &&& 0 <= self.h() <= self.height() && 0 <= self.w() <= self.width()
        &&& perm(self.map(),self.h()) && perm(self.map(),self.height())
        &&& 0 < self.dx() <= 32 && 0 < self.dy() <= 64
        &&& 0 < self.xres() <= 4096 && self.xres() <= self.pitch() <= 8192
        &&& 0 <= self.top() < self.yres() <= 4096
        &&& self.top()+self.height()*self.dy() <= self.yres()
        &&& self.width()*self.dx() <= self.xres()
        &&& 0 < self.yres()*self.pitch() <= 67108864
    }
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { self.valid() }

    pub fn init(fb_w:u32, fb_h:u32, ppsl:u32, cw:u32, ch:u32, y_off:u32,
        max_rows:u16, max_cols:u16) -> (res:Option<Self>)
        ensures res.is_some() == (0 < cw <= 32 && 0 < ch <= 64 &&
                cw <= fb_w <= 4096 && fb_w <= ppsl <= 8192 && y_off+ch <= fb_h <= 4096 &&
                0 < max_rows <= 256 && 0 < max_cols <= 512),
            res matches Some(f) ==> {
                let a = (fb_h-y_off)/(ch as int);
                let b = (fb_w/cw) as int;
                &&& f.valid() && f.h() == 0 && f.w() == 0
                &&& f.height() == if a < max_rows { a } else { max_rows as int }
                &&& f.width() == if b < max_cols { b } else { max_cols as int }
                &&& f.top() == y_off && f.pitch() == ppsl && f.xres() == fb_w && f.yres() == fb_h
                &&& f.dx() == cw && f.dy() == ch
            },
    {
        if cw == 0 || cw > 32 || ch == 0 || ch > 64 || fb_w < cw || fb_w > 4096 ||
            ppsl < fb_w || ppsl > 8192 || y_off >= fb_h || fb_h > 4096 || fb_h-y_off < ch ||
            max_rows == 0 || max_rows > 256 || max_cols == 0 || max_cols > 512 { return None; }
        let rows = fit(fb_h-y_off,ch,max_rows);
        let cols = fit(fb_w,cw,max_cols);
        let m = GridMeta::new();
        let a = *m.row_map();
        proof {
            extend_perm(a@,0,rows as int);
            axis(0,fb_h as int,ppsl as int,0);
        }
        Some(Self {fb_w,fb_h,ppsl,cw,ch,y_off,rows,cols,last_h:0,last_w:0,fb_map:a})
    }
    pub fn rows(&self) -> (n:u16) ensures n == self.height() { self.rows }
    pub fn cols(&self) -> (n:u16) ensures n == self.width() { self.cols }

    pub open spec fn inside(self,r:int,c:int,gx:int,gy:int) -> bool {
        0 <= r < self.height() && 0 <= c < self.width() && 0 <= gx < self.dx() && 0 <= gy < self.dy()
    }
    pub open spec fn index(self,r:int,c:int,gx:int,gy:int) -> int {
        (self.top()+r*self.dy()+gy)*self.pitch()+c*self.dx()+gx
    }
    pub fn pixel_offset(&self, r:u16, c:u16, gx:u32, gy:u32, fb_len:usize) -> (res:Option<usize>)
        ensures res.is_some() == (self.inside(r as int,c as int,gx as int,gy as int) &&
                self.yres()*self.pitch() <= fb_len),
            res matches Some(i) ==> self.top()*self.pitch() <= i < self.yres()*self.pitch() <= fb_len &&
                i == self.index(r as int,c as int,gx as int,gy as int),
    {
        proof { use_type_invariant(self); }
        if r >= self.rows || c >= self.cols || gx >= self.cw || gy >= self.ch ||
            (self.fb_h*self.ppsl) as usize > fb_len { return None; }
        proof {
            axis(c as int,self.width(),self.dx(),gx as int);
            axis(r as int,self.height(),self.dy(),gy as int);
        }
        let x = c as u32*self.cw + gx;
        let y = self.y_off + r as u32*self.ch + gy;
        proof {
            axis(y as int,self.yres(),self.pitch(),x as int);
            if self.top() < y { axis(self.top(),y as int,self.pitch(),0); }
        }
        Some((y*self.ppsl+x) as usize)
    }

    pub fn hud_offset(&self,x:u32,y:u32,fb_len:usize) -> (res:Option<usize>)
        ensures res.is_some() == (x < self.xres() && y < self.top() && self.top()*self.pitch() <= fb_len),
            res matches Some(i) ==> y < self.top() && i == y*self.pitch()+x &&
                i < self.top()*self.pitch() <= fb_len,
    {
        proof { use_type_invariant(self); }
        if x >= self.fb_w || y >= self.y_off { return None; }
        proof { axis(y as int,self.top(),self.pitch(),x as int); }
        if (self.y_off*self.ppsl) as usize > fb_len { return None; }
        Some((y*self.ppsl+x) as usize)
    }

    pub fn row_band_range(&self,r:u16,fb_len:usize) -> (res:Option<(usize,usize)>)
        ensures res.is_some() == (r < self.height() && self.yres()*self.pitch() <= fb_len),
            res matches Some(pair) ==> {
                &&& pair.0 == (self.top()+r*self.dy())*self.pitch()
                &&& pair.1 - pair.0 == self.dy()*self.pitch() && pair.0 < pair.1 <= fb_len
            },
    {
        proof { use_type_invariant(self); }
        if r >= self.rows || (self.fb_h*self.ppsl) as usize > fb_len { return None; }
        proof { axis(r as int,self.height(),self.dy(),0); }
        let y = self.y_off + r as u32*self.ch;
        proof {
            axis(y as int,self.yres(),self.pitch(),0);
            axis(self.dy()-1,self.yres()-y,self.pitch(),0);
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(self.pitch(),y as int,self.dy());
            assert((y+self.dy())*self.pitch() == y*self.pitch()+self.dy()*self.pitch());
            axis(0,self.dy(),self.pitch(),0);
            if y+self.dy() < self.yres() { axis(y+self.dy(),self.yres(),self.pitch(),0); }
        }
        Some(((y*self.ppsl) as usize,((y+self.ch)*self.ppsl) as usize))
    }
}

pub proof fn lemma_disjoint(f:FbSync,r:int,c:int,gx:int,gy:int,x:int,y:int)
    requires f.valid(), f.inside(r,c,gx,gy), 0 <= x < f.xres(), 0 <= y < f.top(),
    ensures y*f.pitch()+x < f.top()*f.pitch() <= f.index(r,c,gx,gy),
        y*f.pitch()+x != f.index(r,c,gx,gy),
{
    axis(y,f.top(),f.pitch(),x);
    axis(c,f.width(),f.dx(),gx);
    axis(r,f.height(),f.dy(),gy);
    let row = f.top()+r*f.dy()+gy;
    if f.top() < row { axis(f.top(),row,f.pitch(),0); }
}

// Disjointness inside the grid, including across scan lines with padding.
proof fn unique(i:int,j:int,x:int,y:int,u:int)
    requires 0 <= i, 0 <= j, 0 <= x < u, 0 <= y < u, i*u+x == j*u+y,
    ensures i == j, x == y,
{
    if i < j { axis(i,j,u,x); }
    if j < i { axis(j,i,u,y); }
}
pub proof fn lemma_distinct_pixels(f:FbSync,r:int,c:int,x:int,y:int,s:int,d:int,a:int,b:int)
    requires f.valid(), f.inside(r,c,x,y), f.inside(s,d,a,b),
        f.index(r,c,x,y) == f.index(s,d,a,b),
    ensures r == s, c == d, x == a, y == b,
{
    axis(c,f.width(),f.dx(),x);
    axis(d,f.width(),f.dx(),a);
    axis(r,f.height(),f.dy(),y);
    axis(s,f.height(),f.dy(),b);
    unique(f.top()+r*f.dy()+y,f.top()+s*f.dy()+b,c*f.dx()+x,d*f.dx()+a,f.pitch());
    unique(r,s,y,b,f.dy());
    unique(c,d,x,a,f.dx());
}

pub open spec fn clip(s:DirtySpan, w:u16) -> DirtySpan {
    if s.start > s.end || s.start > w { EMPTY }
    else { DirtySpan {start:s.start, end:if s.end > w { w } else { s.end }} }
}
pub open spec fn selected(moved:bool, s:DirtySpan, w:u16) -> DirtySpan {
    if moved { DirtySpan {start:0,end:w} } else { clip(s,w) }
}

// Repaint moved rows even if their physical backing stores are clean.
fn plan_row(prev:u16,p:u16,resized:bool,s:DirtySpan,w:u16) -> (span:DirtySpan)
    ensures span == selected(resized || prev != p,s,w), span.start <= span.end <= w,
        resized || prev != p ==> span.start == 0 && span.end == w,
        !resized && prev == p && s.start <= s.end <= w ==> span == s,
{
    if resized || prev != p { return DirtySpan {start:0,end:w}; }
    if s.start > s.end || s.start > w { return EMPTY; }
    DirtySpan {start:s.start,end:if s.end > w { w } else { s.end }}
}

pub open spec fn row_count(plan:Seq<DirtySpan>, n:int) -> nat decreases n {
    if n <= 0 { 0 } else { row_count(plan,n-1) +
        if plan[n-1].start < plan[n-1].end { 1nat } else { 0nat } }
}

pub open spec fn changed(f:FbSync,h:int,w:int) -> bool { h != f.h() || w != f.w() }

pub open spec fn planned(f:FbSync, map:Seq<u16>, h:int, w:int,
    spans:Seq<DirtySpan>, plan:Seq<DirtySpan>, n:int) -> bool {
    forall|r:int| 0 <= r < n ==> {
        let p = map[r];
        let s = spans[p as int];
        let moved = changed(f,h,w) || f.map()[r] != p;
        let a = #[trigger] plan[r];
        &&& a.start <= a.end <= w
        &&& a == selected(moved,s,w as u16)
        &&& !moved && s.start <= s.end <= w ==> a == s
    }
}

impl FbSync {
    pub fn plan_frame(&mut self, meta:&GridMeta, out_spans:&[DirtySpan;256],
        plan:&mut [DirtySpan;256]) -> (stats:FbPlanStats)
        ensures stats.ok == (0 < meta.h() <= old(self).height() && 0 < meta.w() <= old(self).width()),
            !stats.ok ==> *final(self) == *old(self) && final(plan)@ == old(plan)@,
            stats.ok ==> {
                &&& final(self).valid() && meta.valid()
                &&& final(self).h() == meta.h() && final(self).w() == meta.w()
                &&& final(self).map() == meta.map()
                &&& stats.resized == changed(*old(self),meta.h(),meta.w())
                &&& planned(*old(self),meta.map(),meta.h(),meta.w(),out_spans@,final(plan)@,meta.h())
                &&& stats.dirty_rows == row_count(final(plan)@,meta.h()) <= meta.h()
                &&& stats.dirty_cells == spec_dirty_sum(final(plan)@,meta.h())
                &&& stats.wc_pixels == stats.dirty_rows * old(self).dy() * old(self).xres()
                &&& !stats.resized && meta.map() == old(self).map() ==>
                    forall|r:int| 0 <= r < meta.h() ==> {
                        let s = out_spans@[meta.map()[r] as int];
                        s.start <= s.end <= meta.w() ==> #[trigger] final(plan)@[r] == s
                    }
            },
    {
        proof { use_type_invariant(&*self); }
        let h = meta.rows();
        let w = meta.cols();
        if h == 0 || w == 0 || h > self.rows || w > self.cols {
            return FbPlanStats {ok:false,resized:false,dirty_rows:0,dirty_cells:0,wc_pixels:0};
        }
        let resized = self.last_h != h || self.last_w != w;
        let mut r = 0usize;
        let mut rows = 0u32;
        let mut cells = 0u32;
        while r < h as usize
            invariant *self == *old(self), self.valid(), meta.valid(),
                0 < h == meta.h() <= self.height(), 0 < w == meta.w() <= self.width(),
                resized == changed(*self,h as int,w as int),
                r <= h, rows == row_count(plan@,r as int) <= r,
                cells == spec_dirty_sum(plan@,r as int) <= r*512,
                planned(*self,meta.map(),h as int,w as int,out_spans@,plan@,r as int),
            decreases h-r,
        {
            let p = meta.phys_row(r as u16);
            let span = plan_row(self.fb_map[r],p,resized,out_spans[p as usize],w);
            let ghost before = plan@;
            plan[r] = span;
            proof {
                same_prefix(before,plan@,r as int);
                assert(row_count(plan@,r+1) == row_count(before,r as int) +
                    if span.start < span.end { 1int } else { 0int });
                assert(spec_dirty_sum(plan@,r+1) == spec_dirty_sum(before,r as int)+span_len(span));
            }
            if span.start < span.end { rows += 1; }
            cells += (span.end-span.start) as u32;
            r += 1;
        }
        proof {
            extend_perm(meta.map(),h as int,self.height());
            axis(0,self.dy(),self.xres(),0);
            axis(self.dy()-1,64,self.xres(),0);
            axis(self.xres()-1,4096,64,0);
            vstd::arithmetic::mul::lemma_mul_is_commutative(self.xres(),64);
            if rows > 0 { axis(rows-1,rows as int,self.dy()*self.xres(),0); }
            else { vstd::arithmetic::mul::lemma_mul_basics(self.dy()*self.xres()); }
            vstd::arithmetic::mul::lemma_mul_is_associative(rows as int,self.dy(),self.xres());
        }
        let pixels = rows * (self.ch*self.fb_w);
        *self = Self { last_h:h,last_w:w,fb_map:*meta.row_map(), ..*self };
        FbPlanStats {ok:true,resized,dirty_rows:rows,dirty_cells:cells,wc_pixels:pixels}
    }
}

// Updating one slot leaves both counts over the already emitted prefix intact.
proof fn same_prefix(a:Seq<DirtySpan>, b:Seq<DirtySpan>, n:int)
    requires 0 <= n <= 256, forall|i:int| 0 <= i < n ==> #[trigger] a[i] == b[i],
    ensures row_count(a,n) == row_count(b,n), spec_dirty_sum(a,n) == spec_dirty_sum(b,n),
    decreases n,
{
    if n > 0 {
        assert(a[n-1] == b[n-1]);
        same_prefix(a,b,n-1);
    }
}

// Model one successful pack_dirty call. For active cells, its published
// table is the old tracker, and its committed buffer equals live. For a cell
// outside that table, pre-pack synchronization also gives old == live.
pub open spec fn covered(s:DirtySpan,c:int) -> bool { s.start <= c < s.end }
pub open spec fn packed(h:int,w:int,sp:Seq<DirtySpan>,old_comm:Seq<Cell>,
    live:Seq<Cell>,comm:Seq<Cell>) -> bool {
    forall|p:int,c:int| 0 <= p < h && 0 <= c < w ==> {
        &&& #[trigger] comm[p*512+c] == live[p*512+c]
        &&& !covered(sp[p],c) ==> old_comm[p*512+c] == live[p*512+c]
    }
}
pub open spec fn fb_synced(f:FbSync,comm:Seq<Cell>,fb_cells:Seq<Cell>) -> bool {
    forall|r:int,c:int| 0 <= r < f.h() && 0 <= c < f.w() ==>
        #[trigger] fb_cells[r*512+c] == comm[f.map()[r]*512+c]
}
pub open spec fn repaint(map:Seq<u16>,plan:Seq<DirtySpan>,comm:Seq<Cell>,screen:Seq<Cell>) -> Seq<Cell> {
    Seq::new(GRID_CAP as nat,|i:int|
        if covered(plan[i/512],i%512) { comm[map[i/512]*512+i%512] } else { screen[i] })
}

proof fn scroll_sound(f:FbSync,z:FbSync,sp:Seq<DirtySpan>,plan:Seq<DirtySpan>,
    before:Seq<Cell>,live:Seq<Cell>,comm:Seq<Cell>,screen:Seq<Cell>)
    requires f.valid(), z.valid(), sp.len() == 256, plan.len() == 256,
        before.len() >= GRID_CAP, comm.len() >= GRID_CAP, live.len() >= GRID_CAP, screen.len() >= GRID_CAP,
        fb_synced(f,before,screen), packed(z.h(),z.w(),sp,before,live,comm),
        planned(f,z.map(),z.h(),z.w(),sp,plan,z.h()),
    ensures fb_synced(z,comm,repaint(z.map(),plan,comm,screen)),
        fb_synced(z,live,repaint(z.map(),plan,comm,screen)),
{
    let after = repaint(z.map(),plan,comm,screen);
    assert forall|r:int,c:int| 0 <= r < z.h() && 0 <= c < z.w() implies {
        let i = r*512+c;
        let j = z.map()[r]*512+c;
        &&& #[trigger] after[r*512+c] == comm[j]
        &&& after[i] == live[j]
    } by {
        let i = r*512+c;
        let p = z.map()[r] as int;
        let j = p*512+c;
        assert(i/512 == r && i%512 == c);
        assert(comm[j] == live[j]);
        if !covered(plan[r],c) {
            assert(!changed(f,z.h(),z.w()) && f.map()[r] == p);
            assert(!covered(sp[p],c));
            assert(screen[i] == before[j]);
        }
    }
}

// Theorem A. The tracker is the one immediately before the pack. These
// are the sync premise and postconditions of term_dirty::pack_dirty.
pub proof fn lemma_scroll_soundness(f:FbSync,z:FbSync,m:GridMeta,d:DirtyTracker,
    sp:Seq<DirtySpan>,plan:Seq<DirtySpan>,before:Seq<Cell>,live:Seq<Cell>,comm:Seq<Cell>,screen:Seq<Cell>)
    requires f.valid(), z.valid(), z.h() == m.h(), z.w() == m.w(), z.map() == m.map(),
        d.h() == m.h(), d.w() == m.w(), d.synced(live,before),
        sp == d.table(), sp.len() == 256, plan.len() == 256,
        before.len() >= GRID_CAP, comm.len() >= GRID_CAP, live.len() >= GRID_CAP, screen.len() >= GRID_CAP,
        forall|i:int| d.active(i) ==> #[trigger] comm[i] == live[i],
        fb_synced(f,before,screen), planned(f,m.map(),m.h(),m.w(),sp,plan,m.h()),
    ensures fb_synced(z,comm,repaint(m.map(),plan,comm,screen)),
        forall|r:int,c:int| 0 <= r < m.h() && 0 <= c < m.w() ==>
            #[trigger] repaint(m.map(),plan,comm,screen)[r*512+c] == spec_cell(m,live,r,c),
{
    assert forall|p:int,c:int| 0 <= p < m.h() && 0 <= c < m.w() implies {
        &&& #[trigger] comm[p*512+c] == live[p*512+c]
        &&& !covered(sp[p],c) ==> before[p*512+c] == live[p*512+c]
    } by {
        let i = p*512+c;
        assert(i/512 == p && i%512 == c && d.active(i));
        assert(d.marked(i) == covered(sp[p],c));
    }
    scroll_sound(f,z,sp,plan,before,live,comm,screen);
}

// Theorem B. At most one physical row has a nonempty span. Use -1 for
// an entirely clean frame. Permutation prevents a second copy of that row.
proof fn count_one(a:Seq<u16>,plan:Seq<DirtySpan>,h:int,p:int,n:int)
    requires perm(a,h), 0 <= n <= h,
        forall|r:int| 0 <= r < h && a[r] != p ==> #[trigger] plan[r] == EMPTY,
    ensures row_count(plan,n) <= 1,
        row_count(plan,n) > 0 ==> exists|i:int| 0 <= i < n && #[trigger] a[i] == p,
    decreases n,
{
    if n > 0 {
        count_one(a,plan,h,p,n-1);
        if plan[n-1].start < plan[n-1].end {
            assert(a[n-1] == p);
            if row_count(plan,n-1) > 0 {
                let i = choose|i:int| 0 <= i < n-1 && #[trigger] a[i] == p;
                assert(a[i] != a[n-1]);
            }
        }
    }
}
pub proof fn lemma_dirty_row_bound(f:FbSync,sp:Seq<DirtySpan>,plan:Seq<DirtySpan>,p:int,stats:FbPlanStats)
    requires f.valid(), planned(f,f.map(),f.h(),f.w(),sp,plan,f.h()),
        forall|j:int| 0 <= j < f.h() ==> {
            let s = #[trigger] sp[j];
            &&& s.start <= s.end <= f.w()
            &&& j != p ==> s == EMPTY
        },
        stats.dirty_rows == row_count(plan,f.h()),
        stats.wc_pixels == stats.dirty_rows*f.dy()*f.xres(),
    ensures forall|r:int| 0 <= r < f.h() ==> #[trigger] plan[r] == sp[f.map()[r] as int],
        stats.dirty_rows <= 1, stats.wc_pixels <= f.dy()*f.xres(),
        p < 0 ==> stats.dirty_rows == 0 && stats.wc_pixels == 0,
{
    assert forall|r:int| 0 <= r < f.h() implies #[trigger] plan[r] == sp[f.map()[r] as int] by {}
    count_one(f.map(),plan,f.h(),p,f.h());
    axis(0,f.dy(),f.xres(),0);
    vstd::arithmetic::mul::lemma_mul_basics(f.dy());
    vstd::arithmetic::mul::lemma_mul_basics(f.xres());
    if stats.dirty_rows == 1 { assert(stats.wc_pixels == f.dy()*f.xres()); }
}

// Build a concrete identity array without assuming a GridMeta constructor
// in proof mode. cycle(h,k) is the map after k full-width upward scrolls.
spec fn identity_array(n:int) -> [u16;256] decreases n {
    if n <= 0 { vstd::array::spec_array_fill_for_copy_type(0u16) }
    else { vstd::array::spec_array_update(identity_array(n-1),n-1,(n-1) as u16) }
}
proof fn identity_prefix(n:int)
    requires 0 <= n <= 256,
    ensures forall|i:int| 0 <= i < n ==> #[trigger] identity_array(n)@[i] == i,
    decreases n,
{
    if n > 0 {
        identity_prefix(n-1);
        assert(identity_array(n)@ == identity_array(n-1)@.update(n-1,(n-1) as u16));
    }
}
spec fn cycle(h:int,k:int) -> Seq<u16> {
    Seq::new(256,|i:int| if i >= h { i as u16 }
        else if i+k < h { (i+k) as u16 } else { (i+k-h) as u16 })
}
spec fn ink() -> Cell { Cell {glyph:65,hl_id:1,flags:0} }
spec fn lines(k:int) -> Seq<Cell> {
    Seq::new(GRID_CAP as nat,|i:int| if i/512 < k && i%512 < 8 { ink() } else { BLANK })
}
spec fn marks(k:int) -> Seq<DirtySpan> {
    Seq::new(256,|p:int| if p < k { DirtySpan {start:0,end:8} } else { EMPTY })
}
// Each scroll follows raw_scroll_region's source function. The new bottom
// row receives a full-width write. The physical table accumulates until pack.
proof fn rotation_step(h:int,k:int)
    requires 2 <= h <= 256, 0 <= k < h,
    ensures cycle(h,k+1)[h-1] == k,
        forall|r:int| 0 <= r < 256 ==> #[trigger] cycle(h,k+1)[r] == cycle(h,k)[source(r,0,h,1)],
        marks(k+1) =~= marks(k).update(cycle(h,k+1)[h-1] as int,DirtySpan {start:0,end:8}),
        forall|i:int| 0 <= i < GRID_CAP ==> #[trigger] lines(k+1)[i] ==
            if i/512 == cycle(h,k+1)[h-1] && i%512 < 8 { ink() } else { lines(k)[i] },
{
    assert forall|r:int| 0 <= r < 256 implies
        #[trigger] cycle(h,k+1)[r] == cycle(h,k)[source(r,0,h,1)] by {}
    assert(marks(k+1) =~= marks(k).update(k,DirtySpan {start:0,end:8}));
}
proof fn full_rotation(h:u16)
    requires 2 <= h <= 256,
    ensures cycle(h as int,h as int) == cycle(h as int,0),
        forall|r:int,c:int| 0 <= r < h && 0 <= c < 8 ==>
            #[trigger] repaint(cycle(h as int,h as int),marks(h as int),lines(h as int),lines(0))[r*512+c]
                == ink() && ink() != lines(0)[r*512+c],
{
    identity_prefix(256);
    let a = identity_array(256);
    let n = h as int;
    assert(perm(a@,n));
    let f = FbSync { fb_w:80,fb_h:4096,ppsl:80,cw:10,ch:10,y_off:40,
        rows:h,cols:8,last_h:h,last_w:8,fb_map:a };
    assert(cycle(n,0) =~= f.map());
    assert(cycle(n,n) =~= f.map());
    assert forall|k:int| 0 <= k < n implies {
        &&& #[trigger] cycle(n,k+1)[n-1] == k
        &&& forall|r:int| 0 <= r < 256 ==> #[trigger] cycle(n,k+1)[r] == cycle(n,k)[source(r,0,n,1)]
        &&& marks(k+1) =~= marks(k).update(k,DirtySpan {start:0,end:8})
        &&& forall|i:int| 0 <= i < GRID_CAP ==> #[trigger] lines(k+1)[i] ==
            if i/512 == k && i%512 < 8 { ink() } else { lines(k)[i] }
    } by { rotation_step(n,k); }
    assert(fb_synced(f,lines(0),lines(0)));
    assert(packed(n,8,marks(n),lines(0),lines(n),lines(n)));
    assert(planned(f,cycle(n,n),n,8,marks(n),marks(n),n));
    scroll_sound(f,f,marks(n),marks(n),lines(0),lines(n),lines(n),lines(0));
    assert forall|r:int,c:int| 0 <= r < n && 0 <= c < 8 implies
        #[trigger] repaint(cycle(n,n),marks(n),lines(n),lines(0))[r*512+c] == ink() &&
        ink() != lines(0)[r*512+c] by {
        assert((r*512+c)/512 == r && (r*512+c)%512 == c);
    }
}
pub closed spec fn rotation_witness(n:int) -> bool {
    &&& cycle(n,n) == cycle(n,0)
    &&& forall|r:int,c:int| 0 <= r < n && 0 <= c < 8 ==>
        #[trigger] repaint(cycle(n,n),marks(n),lines(n),lines(0))[r*512+c] == ink() &&
        ink() != lines(0)[r*512+c]
}
pub proof fn lemma_term_fb_non_vacuous()
    ensures rotation_witness(38), rotation_witness(58),
        forall|n:u16| 2 <= n <= 256 ==> #[trigger] rotation_witness(n as int),
{
    assert forall|n:u16| 2 <= n <= 256 implies #[trigger] rotation_witness(n as int) by {
        full_rotation(n);
    }
    term_dirty::lemma_term_dirty_non_vacuous();
    full_rotation(38);
    full_rotation(58);
}
}
