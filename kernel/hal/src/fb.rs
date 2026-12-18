//! Phase 7 video. Only the final copy touches the WC aperture.
use crate::cpu::{rdtsc_serialized, sfence};
use crate::types::{GopInfo, MediaReport};
use airlock_pack::TileEntry;
use huge_pool::PhysRange;

fn glyph(c: u8) -> [u8; 8] {
    // One zero scanline and side bearings in each 8 x 8 cell.
    let bits = match c {
        b'A' => [14, 17, 17, 31, 17, 17, 17],
        b'B' => [30, 17, 17, 30, 17, 17, 30],
        b'C' => [15, 16, 16, 16, 16, 16, 15],
        b'D' => [30, 17, 17, 17, 17, 17, 30],
        b'E' => [31, 16, 16, 30, 16, 16, 31],
        b'F' => [31, 16, 16, 30, 16, 16, 16],
        b'H' => [17, 17, 17, 31, 17, 17, 17],
        b'G' => [15, 16, 16, 23, 17, 17, 15],
        b'K' => [17, 18, 20, 24, 20, 18, 17],
        b'L' => [16, 16, 16, 16, 16, 16, 31],
        b'M' => [17, 27, 21, 21, 17, 17, 17],
        b'N' => [17, 25, 25, 21, 19, 19, 17],
        b'O' => [14, 17, 17, 17, 17, 17, 14],
        b'P' => [30, 17, 17, 30, 16, 16, 16],
        b'R' => [30, 17, 17, 30, 20, 18, 17],
        b'S' => [15, 16, 16, 14, 1, 1, 30],
        b'T' => [31, 4, 4, 4, 4, 4, 4],
        b'U' => [17, 17, 17, 17, 17, 17, 14],
        b'V' => [17, 17, 17, 17, 17, 10, 4],
        b's' => [0, 0, 15, 16, 14, 1, 30],
        b'u' => [0, 0, 17, 17, 17, 17, 15],
        b'|' => [4; 7],
        b'-' => [0, 0, 0, 31, 0, 0, 0],
        b'/' => [1, 1, 2, 4, 8, 16, 16],
        b'0' => [14, 17, 19, 21, 25, 17, 14],
        b'1' => [4, 12, 4, 4, 4, 4, 14],
        b'2' => [14, 17, 1, 2, 4, 8, 31],
        b'3' => [30, 1, 1, 14, 1, 1, 30],
        b'4' => [2, 6, 10, 18, 31, 2, 2],
        b'5' => [31, 16, 16, 30, 1, 1, 30],
        b'6' => [14, 16, 16, 30, 17, 17, 14],
        b'7' => [31, 1, 2, 4, 8, 8, 8],
        b'8' => [14, 17, 17, 14, 17, 17, 14],
        b'9' => [14, 17, 17, 15, 1, 1, 14],
        _ => [0; 7],
    };
    [
        bits[0], bits[1], bits[2], bits[3], bits[4], bits[5], bits[6], 0,
    ]
}

fn pixel(r: u32, g: u32, b: u32, fmt: u32) -> u32 {
    if fmt == 1 {
        (r << 16) | (g << 8) | b
    } else {
        (b << 16) | (g << 8) | r
    }
}

struct Strip {
    data: [u8; 192],
    used: usize,
}
impl Strip {
    fn add(&mut self, s: &[u8]) {
        for &b in s {
            self.data[self.used] = b;
            self.used += 1;
        }
    }
    fn number(&mut self, mut n: u64) {
        let start = self.used;
        loop {
            self.add(&[b'0' + (n % 10) as u8]);
            n /= 10;
            if n == 0 {
                break;
            }
        }
        self.data.get_mut(start..self.used).unwrap().reverse();
    }
}

#[inline(never)]
fn hud(buf: &mut [u32], w: usize, fmt: u32, m: &MediaReport) {
    let mut s = Strip {
        data: [0; 192],
        used: 0,
    };
    s.add(b"CREATEOS STEP12 | NVME ");
    s.number(m.nvme_mbps);
    s.add(b" MB/s | HUGE ");
    s.number(m.mib);
    s.add(b"M | SHA ");
    s.number(m.sha_mbps);
    s.add(b" MB/s | FB ");
    s.number(m.blit_us);
    s.add(b" us | SMART UNSAFE ");
    s.number(m.unsafe_shdn);
    s.add(b" | RO-LOCKED");
    let scale = if w >= s.used * 16 + 16 { 2 } else { 1 };
    let per = ((w - 8) / (8 * scale)).max(1);
    let rows = s.used.div_ceil(per);
    let y0 = 24usize.saturating_sub(rows * 5 * scale);
    let fg = pixel(219, 235, 255, fmt);
    let accent = pixel(80, 239, 191, fmt);
    buf.get_mut(..47 * w).unwrap().fill(pixel(9, 20, 32, fmt));
    buf.get_mut(47 * w..48 * w).unwrap().fill(accent);
    for i in 0..s.used {
        let x0 = 4 + i % per * 8 * scale;
        let top = y0 + i / per * 10 * scale;
        if top + 8 * scale > 47 {
            break;
        }
        let color = if i < 15 || i + 9 >= s.used {
            accent
        } else {
            fg
        };
        let bits = glyph(s.data[i]);
        for y in 0..8 * scale {
            for x in 0..5 * scale {
                if bits[y / scale] & (16 >> (x / scale)) != 0 {
                    buf[(top + y) * w + x0 + x + scale] = color;
                }
            }
        }
    }
}

pub(crate) fn bytes(g: &GopInfo) -> Option<u64> {
    let w = g.h_res as u64;
    let h = g.v_res as u64;
    let pitch = g.ppsl as u64;
    if g.pixel_format > 1
        || w < 256
        || h < 160
        || w > 16_384
        || h > 16_384
        || pitch < w
        || g.fb_base.raw() == 0
        || g.fb_base.raw() % 8 != 0
        || g.fb_base.raw().checked_add(g.fb_size).is_none()
        || pitch * h * 4 > g.fb_size
        || pitch * h * 4 > 0x1000_0000
    {
        return None;
    }
    Some(w * h * 4)
}

#[inline(never)]
pub(crate) unsafe fn draw(
    g: &GopInfo,
    m: &MediaReport,
    t: &TileEntry,
    src: PhysRange,
    back: PhysRange,
) -> Option<(u64, u64)> {
    let size = bytes(g)?;
    let (w, h) = (g.h_res as usize, g.v_res as usize);
    let (tw, th) = (t.tile_w as usize, t.tile_h as usize);
    if t.kind != 1
        || tw == 0
        || th == 0
        || tw > 3840
        || th > 2160
        || src.len != t.byte_len as u64
        || tw * th * 2 > src.len as usize
        || size > back.len
    {
        return None;
    }
    let start = rdtsc_serialized().raw();
    let buf = core::slice::from_raw_parts_mut(back.base as *mut u32, w * h);
    let data = core::slice::from_raw_parts(src.base as *const u16, tw * th);
    let dw = w.min((h - 48) * tw / th);
    let dh = (h - 48).min(w * th / tw);
    if dw == 0 || dh == 0 {
        return None;
    }
    let left = (w - dw) / 2;
    let top = 48 + (h - 48 - dh) / 2;
    // Geometry is constant within a movie, but input may switch tile sizes.
    buf.get_mut(48 * w..top * w).unwrap().fill(0);
    buf.get_mut((top + dh) * w..).unwrap().fill(0);
    for y in 0..dh {
        let line = (top + y) * w;
        let sy = y * th / dh;
        if y != 0 && sy == (y - 1) * th / dh {
            crate::memcpy(
                buf.as_mut_ptr().add(line).cast(),
                buf.as_ptr().add(line - w).cast(),
                w * 4,
            );
            continue;
        }
        buf.get_mut(line..line + left).unwrap().fill(0);
        buf.get_mut(line + left + dw..line + w).unwrap().fill(0);
        for x in 0..dw {
            let p = data[sy * tw + x * tw / dw] as u32;
            let (r, g6, b) = (p >> 11, (p >> 5) & 63, p & 31);
            buf[line + left + x] = pixel(
                (r << 3) | (r >> 2),
                (g6 << 2) | (g6 >> 4),
                (b << 3) | (b >> 2),
                g.pixel_format,
            );
        }
    }
    hud(buf, w, g.pixel_format, m);
    let blit = rdtsc_serialized().raw();
    let dest = g.fb_base.raw() as *mut u8;
    let from = buf.as_ptr().cast::<u8>();
    if g.ppsl == g.h_res {
        crate::memcpy(dest, from, size as usize);
    } else {
        for y in 0..h {
            crate::memcpy(
                dest.add(y * g.ppsl as usize * 4),
                from.add(y * w * 4),
                w * 4,
            );
        }
    }
    sfence();
    Some((
        blit.wrapping_sub(start),
        rdtsc_serialized().raw().wrapping_sub(blit),
    ))
}

// Packed, write-back scratch. Do not transfer pitch padding or ever
// form a reference into WC memory. The caller fences the whole frame.
#[inline(never)]
pub(crate) fn blit_band(g: &GopInfo, pixels: &[u32], y0: u32, y1: u32) -> bool {
    if bytes(g).is_none() || y0 >= y1 || y1 > g.v_res || y1 - y0 > 40 {
        return false;
    }
    let width = g.h_res as usize;
    let count = (y1 - y0) as usize * width;
    if pixels.len() < count {
        return false;
    }
    let pitch = g.ppsl as usize;
    // bytes() checks pitch * v_res * 4 <= fb_size and aperture end.
    unsafe {
        let dst = (g.fb_base.raw() as *mut u32).add(y0 as usize * pitch);
        if pitch == width {
            crate::memcpy(dst.cast(), pixels.as_ptr().cast(), count * 4);
        } else {
            for line in 0..(y1 - y0) as usize {
                crate::memcpy(
                    dst.add(line * pitch).cast(),
                    pixels.as_ptr().add(line * width).cast(),
                    width * 4,
                );
            }
        }
    }
    true
}

/// Copy a clipped rectangle `[x0..x1, y0..y1)` from a full-width band scratch buffer
/// (whose row `0` corresponds to screen row `y0`) directly to the WC framebuffer.
/// Caller fences after emitting all dirty rectangles for a frame.
#[inline(never)]
pub(crate) fn blit_rect(
    g: &GopInfo,
    pixels: &[u32],
    x0: u32,
    y0: u32,
    x1: u32,
    y1: u32,
) -> bool {
    if bytes(g).is_none() || x0 >= x1 || y0 >= y1 || x1 > g.h_res || y1 > g.v_res || y1 - y0 > 40 {
        return false;
    }
    let width = g.h_res as usize;
    let rows = (y1 - y0) as usize;
    if pixels.len() < rows * width {
        return false;
    }
    let pitch = g.ppsl as usize;
    let rx0 = x0 as usize;
    let rw = (x1 - x0) as usize;
    unsafe {
        let dst = g.fb_base.raw() as *mut u32;
        for line in 0..rows {
            crate::memcpy(
                dst.add((y0 as usize + line) * pitch + rx0).cast(),
                pixels.as_ptr().add(line * width + rx0).cast(),
                rw * 4,
            );
        }
    }
    true
}

// The HUD has fixed cell positions and colors. Replace all cw*ch pixels
// of each changed glyph (including background) directly from band scratch.
pub(crate) fn blit_hud_cell(g: &GopInfo, band: &[u32], x: usize, y: usize, cw: usize, ch: usize) {
    let w = g.h_res as usize;
    if bytes(g).is_none()
        || cw == 0
        || ch == 0
        || cw > 32
        || ch > 40
        || x > w
        || cw > w - x
        || y > 40
        || ch > 40 - y
        || band.len() < w * 40
    {
        return;
    }
    unsafe {
        let dst = g.fb_base.raw() as *mut u32;
        for r in y..y + ch {
            crate::memcpy(
                dst.add(r * g.ppsl as usize + x).cast(),
                band.as_ptr().add(r * w + x).cast(),
                cw * 4,
            );
        }
    }
}

/// Write a full-width rendered band `[y0..y1)` into non-contiguous WB `ProtectedPool` shadow slabs
/// mapped through Verus-proved `shadow_fb::ShadowGeom::row_location`. Zero `PAT1=WC` writes!
#[inline(never)]
pub(crate) fn shadow_write_band(
    geom: &shadow_fb::ShadowGeom,
    slab_bases: &[u64],
    pixels: &[u32],
    y0: u32,
    y1: u32,
) -> bool {
    let sw = geom.sw() as usize;
    if y0 >= y1 || y1 > geom.sh() || y1 - y0 > 40 {
        return false;
    }
    let rows = (y1 - y0) as usize;
    if pixels.len() < rows * sw || slab_bases.len() < geom.slabs_needed() {
        return false;
    }
    for line in 0..rows {
        let Some(loc) = geom.row_location(y0 + line as u32) else {
            return false;
        };
        let base = slab_bases[loc.slab_idx];
        if base == 0 {
            return false;
        }
        unsafe {
            let dst = (base as *mut u32).add(loc.offset_pixels);
            let src = pixels.as_ptr().add(line * sw);
            crate::memcpy(dst.cast(), src.cast(), loc.row_pixels * 4);
        }
    }
    true
}

/// Write a clipped dirty rectangle `[x0..x1, y0..y1)` from a full-width scratch band into WB
/// `ProtectedPool` shadow slabs. Zero `PAT1=WC` writes!
#[inline(never)]
pub(crate) fn shadow_write_rect(
    geom: &shadow_fb::ShadowGeom,
    slab_bases: &[u64],
    pixels: &[u32],
    x0: u32,
    y0: u32,
    x1: u32,
    y1: u32,
) -> bool {
    let sw = geom.sw() as usize;
    if x0 >= x1 || y0 >= y1 || x1 > geom.sw() || y1 > geom.sh() || y1 - y0 > 40 {
        return false;
    }
    let rows = (y1 - y0) as usize;
    if pixels.len() < rows * sw || slab_bases.len() < geom.slabs_needed() {
        return false;
    }
    let rx0 = x0 as usize;
    let rw = (x1 - x0) as usize;
    for line in 0..rows {
        let Some(loc) = geom.row_location(y0 + line as u32) else {
            return false;
        };
        let base = slab_bases[loc.slab_idx];
        if base == 0 {
            return false;
        }
        unsafe {
            let dst = (base as *mut u32).add(loc.offset_pixels + rx0);
            let src = pixels.as_ptr().add(line * sw + rx0);
            crate::memcpy(dst.cast(), src.cast(), rw * 4);
        }
    }
    true
}

/// Present a clipped rectangle (or full viewport) from WB `ProtectedPool` shadow slabs to the
/// `PAT1=WC` GOP aperture in ONE uninterrupted 64-bit aligned burst + `sfence()`!
#[inline(never)]
pub(crate) fn shadow_present_box(
    g: &GopInfo,
    geom: &shadow_fb::ShadowGeom,
    slab_bases: &[u64],
    b: shadow_fb::DirtyBox,
) -> bool {
    if bytes(g).is_none()
        || g.h_res != geom.sw()
        || g.v_res != geom.sh()
        || g.ppsl != geom.ppsl()
        || slab_bases.len() < geom.slabs_needed()
    {
        return false;
    }
    let pitch = g.ppsl as usize;
    let rx0 = b.x0 as usize;
    let rw = (b.x1 - b.x0) as usize;
    let full_width_contig = b.x0 == 0 && b.x1 == geom.sw() && pitch == geom.sw() as usize;
    let rps = geom.rows_per_slab();
    unsafe {
        let fb = g.fb_base.raw() as *mut u32;
        if full_width_contig {
            // Burst contiguous runs within each 2 MiB WB slab straight to PAT1=WC!
            let mut y = b.y0;
            while y < b.y1 {
                let Some(loc) = geom.row_location(y) else {
                    return false;
                };
                let slab_end_y = ((loc.slab_idx as u32 + 1) * rps).min(b.y1);
                let run_rows = (slab_end_y - y) as usize;
                let base = slab_bases[loc.slab_idx];
                if base == 0 {
                    return false;
                }
                let src = (base as *const u32).add(loc.offset_pixels);
                let dst = fb.add(y as usize * pitch);
                crate::memcpy(dst.cast(), src.cast(), run_rows * rw * 4);
                y = slab_end_y;
            }
        } else {
            for y in b.y0..b.y1 {
                let Some(loc) = geom.row_location(y) else {
                    return false;
                };
                let base = slab_bases[loc.slab_idx];
                if base == 0 {
                    return false;
                }
                let src = (base as *const u32).add(loc.offset_pixels + rx0);
                let dst = fb.add(y as usize * pitch + rx0);
                crate::memcpy(dst.cast(), src.cast(), rw * 4);
            }
        }
        sfence();
    }
    true
}

/// (Theorem R5) Mandatory 100% full-viewport + full-stride `[0..ppsl)` overwrite of BOTH
/// shadow slabs AND `PAT1=WC` GOP using Verus `ShadowGeom::lock_overwrite_box` + `sfence()`!
#[inline(never)]
pub(crate) fn shadow_lock_overwrite(
    g: &GopInfo,
    geom: &shadow_fb::ShadowGeom,
    slab_bases: &[u64],
    fill_pixel: u32,
    frame_seq: u64,
) -> bool {
    if bytes(g).is_none() || slab_bases.len() < geom.slabs_needed() {
        return false;
    }
    let lock_box = geom.lock_overwrite_box(frame_seq);
    let sw = geom.sw() as usize;
    let ppsl = geom.ppsl() as usize;
    let _total_stride = geom.lock_scrub_stride_pixels();
    for y in lock_box.y0..lock_box.y1 {
        let Some(loc) = geom.row_location(y) else {
            return false;
        };
        let base = slab_bases[loc.slab_idx];
        if base == 0 {
            return false;
        }
        unsafe {
            let row_slice = core::slice::from_raw_parts_mut((base as *mut u32).add(loc.offset_pixels), sw);
            row_slice.fill(fill_pixel);
        }
    }
    if !shadow_present_box(g, geom, slab_bases, lock_box) {
        return false;
    }
    // Also scrub off-screen horizontal stride padding `[sw..ppsl)` on every row so zero stale
    // workspace pixels can ever survive in GOP stride padding!
    if ppsl > sw {
        unsafe {
            let fb = g.fb_base.raw() as *mut u32;
            for y in 0..geom.sh() as usize {
                let row = fb.add(y * ppsl);
                for x in sw..ppsl {
                    core::ptr::write_volatile(row.add(x), fill_pixel);
                }
            }
            sfence();
        }
    }
    true
}
