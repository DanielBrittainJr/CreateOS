//! Isolated graphics benchmark routines (no_std, no heap, core only).
//!
//! Timing rules: the only timer is the caller's `Timer::now` (DSB SY; ISB;
//! mrs cntpct_el0; ISB, acting as a compiler barrier). Nothing is logged or
//! read back between the two timestamps of a timed region. Correctness is
//! checked only outside the timed regions.

pub const FB: usize = 0xfd617000;
pub const MOCK: usize = 0x44000000;
pub const BYTES: usize = 8294400;

pub const WIDTH: usize = 1920;
pub const HEIGHT: usize = 1080;
pub const PIXELS: usize = WIDTH * HEIGHT; // 2,073,600
pub const BOX: usize = 64;
pub const ITERATIONS: usize = 60;
pub const DIRTY_BG: u32 = 0xff10_2030;
pub const DIRTY_FG: u32 = 0xffff_c000;

const UNROLL: usize = 8;

// Compile-time geometry and overflow checks.
const _: () = assert!(PIXELS == 2_073_600);
const _: () = assert!(PIXELS * 4 == BYTES);
const _: () = assert!(PIXELS % UNROLL == 0);
const _: () = assert!(FB % 4096 == 0 && MOCK % 4096 == 0);
const _: () = assert!(FB.checked_add(BYTES).is_some());
const _: () = assert!(MOCK.checked_add(BYTES).is_some());
// Ranges FB..FB+BYTES and MOCK..MOCK+BYTES do not overlap.
const _: () = assert!(MOCK + BYTES <= FB);
const _: () = assert!(ITERATIONS > 0);

pub trait Timer {
    fn now(&mut self) -> u64;
}

pub struct Dirty {
    pub min: u64,
    pub max: u64,
    pub total: u64,
}

/// Pixel sink. Production uses `Raw` (one volatile 32-bit store per `put`);
/// host tests may substitute a counting sink. Index is in pixels.
pub(crate) trait Px {
    unsafe fn put(&mut self, idx: usize, v: u32);
    unsafe fn get(&mut self, idx: usize) -> u32;
}

pub(crate) struct Raw(pub(crate) *mut u32);

impl Px for Raw {
    #[inline(always)]
    unsafe fn put(&mut self, idx: usize, v: u32) {
        core::ptr::write_volatile(self.0.wrapping_add(idx), v)
    }
    #[inline(always)]
    unsafe fn get(&mut self, idx: usize) -> u32 {
        core::ptr::read_volatile(self.0.wrapping_add(idx))
    }
}

#[inline(always)]
fn valid(addr: usize) -> bool {
    addr == FB || addr == MOCK
}

/// Full-screen constant fill, timed. `addr` must be exactly FB or MOCK;
/// anything else returns None without touching memory.
pub unsafe fn fill(addr: usize, color: u32, clock: &mut impl Timer) -> Option<u64> {
    if !valid(addr) {
        return None;
    }
    fill_with(&mut Raw(addr as *mut u32), color, clock)
}

/// Dirty-rectangle benchmark, 60 timed iterations. `addr` must be exactly
/// FB or MOCK; anything else returns None without touching memory.
pub unsafe fn dirty(addr: usize, clock: &mut impl Timer) -> Option<Dirty> {
    if !valid(addr) {
        return None;
    }
    dirty_with(&mut Raw(addr as *mut u32), clock)
}

/// The single fill procedure: exactly PIXELS volatile stores of a
/// loop-invariant value, unrolled by 8, no barriers, no SIMD.
#[inline(never)]
pub(crate) unsafe fn fill_pixels<S: Px>(s: &mut S, color: u32) {
    let mut i = 0usize;
    while i < PIXELS {
        s.put(i, color);
        s.put(i + 1, color);
        s.put(i + 2, color);
        s.put(i + 3, color);
        s.put(i + 4, color);
        s.put(i + 5, color);
        s.put(i + 6, color);
        s.put(i + 7, color);
        i += UNROLL;
    }
}

pub(crate) unsafe fn fill_with<S: Px>(
    s: &mut S,
    color: u32,
    clock: &mut impl Timer,
) -> Option<u64> {
    let t0 = clock.now();
    fill_pixels(s, color);
    let t1 = clock.now();
    t1.checked_sub(t0)
}

/// Top-left corner of box number k (k = 0..=ITERATIONS). Consecutive boxes
/// are disjoint and every box is fully in bounds (checked by tests and by
/// `box_ok` at run time before any store).
#[inline(always)]
pub(crate) const fn pos(k: usize) -> (usize, usize) {
    let cols = WIDTH / BOX; // 30
    ((k % cols) * BOX, 256 + (k / cols) * BOX)
}

#[inline(always)]
pub(crate) const fn box_ok(x: usize, y: usize) -> bool {
    x <= WIDTH - BOX && y <= HEIGHT - BOX
}

#[inline(always)]
pub(crate) const fn disjoint(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 + BOX <= b.0 || b.0 + BOX <= a.0 || a.1 + BOX <= b.1 || b.1 + BOX <= a.1
}

/// Exactly BOX*BOX volatile stores of `v`. Caller guarantees `box_ok`.
#[inline(always)]
pub(crate) unsafe fn draw_box<S: Px>(s: &mut S, x: usize, y: usize, v: u32) {
    let mut row = 0usize;
    while row < BOX {
        let base = (y + row) * WIDTH + x;
        let mut c = 0usize;
        while c < BOX {
            s.put(base + c, v);
            c += 1;
        }
        row += 1;
    }
}

unsafe fn box_is<S: Px>(s: &mut S, x: usize, y: usize, v: u32) -> bool {
    let mut row = 0usize;
    while row < BOX {
        let base = (y + row) * WIDTH + x;
        let mut c = 0usize;
        while c < BOX {
            if s.get(base + c) != v {
                return false;
            }
            c += 1;
        }
        row += 1;
    }
    true
}

pub(crate) unsafe fn dirty_with<S: Px>(s: &mut S, clock: &mut impl Timer) -> Option<Dirty> {
    // Geometry check before any store.
    let mut k = 0usize;
    while k <= ITERATIONS {
        let (x, y) = pos(k);
        if !box_ok(x, y) || (k > 0 && !disjoint(pos(k - 1), (x, y))) {
            return None;
        }
        k += 1;
    }
    // Untimed setup: known background plus the first box.
    fill_pixels(s, DIRTY_BG);
    let (x0, y0) = pos(0);
    draw_box(s, x0, y0, DIRTY_FG);
    if !box_is(s, x0, y0, DIRTY_FG) {
        return None;
    }

    let mut min = u64::MAX;
    let mut max = 0u64;
    let mut total = 0u64;
    let mut i = 1usize;
    while i <= ITERATIONS {
        let (ox, oy) = pos(i - 1);
        let (nx, ny) = pos(i);
        let t0 = clock.now();
        draw_box(s, ox, oy, DIRTY_BG);
        draw_box(s, nx, ny, DIRTY_FG);
        let t1 = clock.now();
        // Untimed verification.
        let d = t1.checked_sub(t0)?;
        if !box_is(s, ox, oy, DIRTY_BG) || !box_is(s, nx, ny, DIRTY_FG) {
            return None;
        }
        if d < min {
            min = d;
        }
        if d > max {
            max = d;
        }
        total = total.checked_add(d)?;
        i += 1;
    }
    // Final untimed full check: only the last box is foreground.
    let (lx, ly) = pos(ITERATIONS);
    let mut p = 0usize;
    while p < PIXELS {
        let (x, y) = (p % WIDTH, p / WIDTH);
        let inside = x >= lx && x < lx + BOX && y >= ly && y < ly + BOX;
        if s.get(p) != if inside { DIRTY_FG } else { DIRTY_BG } {
            return None;
        }
        p += 1;
    }
    Some(Dirty { min, max, total })
}
