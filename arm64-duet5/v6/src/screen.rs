// Register layout: coreboot 29f90de5f72, sc7180 GPIO and display headers.
// Panel timing: ChromiumOS a904fa39a73f panel-samsung-atna33xc20.c.
// This experiment reuses the menu's already-configured PS8640 bridge.
pub const ENABLE: usize = 0x03d0_c000; // TLMM south 12, EL_ON3
pub const SUPPLY: usize = 0x0394_3000; // TLMM north 67, PP3300_DX_EDP
pub const BRIDGE_PWR: usize = 0x0392_0000; // north 32
pub const BRIDGE_PD_N: usize = 0x0356_8000; // west 104
pub const BRIDGE_RST_N: usize = 0x0390_b000; // north 11
pub const PIPE: usize = 0x0ae0_5000;
pub const SOURCE: usize = PIPE + 0x14;
pub const TIMING: usize = 0x0ae6_b800;
pub const COUNT_EN: usize = TIMING + 0xa8;
pub const FRAME: usize = TIMING + 0xac;
pub const LINE: usize = TIMING + 0xb0;
pub const DSI: usize = 0x0ae9_4004;
pub const INTF_FLUSH: usize = 0x0ae0_2110;
pub const FLUSH: usize = 0x0ae0_2018;
pub const FB: usize = 0xfd61_7000;
pub const WIDTH: usize = 1920;
pub const HEIGHT: usize = 1080;
pub const SIZE: u32 = (1080 << 16) | 1920;
pub const STRIDE: usize = 7680;
const _: () = assert!(WIDTH * 4 == STRIDE && FB + STRIDE * HEIGHT == 0xfde0_0000);

pub trait Io {
    fn read(&mut self, addr: usize) -> u32;
    fn write(&mut self, addr: usize, value: u32);
    fn wait_ms(&mut self, ms: u64);
    fn mark(&mut self, label: &[u8], val: u32);
    fn checkpoint(&mut self);
    fn paint(&mut self) -> bool;
    fn draw(&mut self, frame: u32) -> bool;
    fn interrupts(&mut self) -> u64;
    fn irq_lost(&mut self);
    fn relax(&mut self);
    fn arm_cleanup(&mut self, _count: u32) {}
    fn retire(&mut self) {}
    fn disarm_cleanup(&mut self) {}
    fn stamp(&mut self) -> u64;
    fn metric(&mut self, label: &[u8], value: u64);
}
pub fn suitable_buffer(x: u32, y: u32, pitch: u32, bpp: u8, table: u64) -> bool {
    x == 1920 && y == 1080 && pitch == 7680 && bpp == 32 && (table == 0 || table == FB as u64)
}
fn capture(io: &mut impl Io, label: &[u8], addr: usize) -> u32 {
    let value = io.read(addr);
    io.mark(label, value);
    value
}
fn output(v: u32) -> bool {
    v & ((15 << 2) | (1 << 9)) == (1 << 9)
}
fn asserted(value: u32) -> bool {
    value & 2 != 0
}
fn counts(io: &mut impl Io) -> (u32, u64) {
    let stamp = io.stamp();
    let frame = capture(io, b"frame", FRAME);
    capture(io, b"line", LINE);
    (frame, stamp)
}
// The panel is deliberately never reconfigured during animation. Treat
// the edge as a START cue, not a guarantee of when the panel scans pixels.
// Admit only early lines, re-sample after completion, and count lateness.
const MS: u64 = 19_200;
fn motion(io: &mut impl Io, start: u64, first: u32) -> bool {
    let (mut last, mut edge_time) = (first, start);
    let mut min = u64::MAX;
    let (mut max, mut total, mut n) = (0u64, 0u64, 0u32);
    let (mut missed, mut late, mut timeout) = (0u64, 0u64, false);
    let initial = io.interrupts();
    let mut irq = initial;
    let mut last_irq = start;
    let mut irq_timeout = false;
    let mut line_max = 0;
    let mut span = 0;
    while n < 360 {
        let now = io.stamp();
        let irqs = io.interrupts();
        if irq != irqs {
            irq = irqs;
            last_irq = now;
        }
        if now.wrapping_sub(last_irq) > 60 * MS {
            irq_timeout = true;
            break;
        }
        if now.wrapping_sub(edge_time) > 80 * MS || now.wrapping_sub(start) >= 6750 * MS {
            timeout = true;
            break;
        }
        let next = io.read(FRAME);
        let diff = next.wrapping_sub(last);
        if diff == 0 {
            io.relax();
            continue;
        }
        last = next;
        edge_time = now;
        if diff > 8 {
            timeout = true;
            missed += diff as u64;
            break;
        }
        missed += diff as u64 - 1;
        // Reject a late sample rather than chasing scanout. Every moving
        // rectangle is below this margin. No logging inside these timings.
        if io.read(LINE) > 200 || io.read(FRAME) != next {
            missed += 1;
            continue;
        }
        let before = io.stamp();
        if !io.draw(n + 1) {
            timeout = true;
            break;
        }
        let after = io.stamp();
        let elapsed = after.wrapping_sub(before);
        let line = io.read(LINE);
        line_max = line_max.max(line);
        if io.read(FRAME) != next || line > 400 || elapsed >= 5 * MS {
            late += 1
        }
        n += 1;
        min = min.min(elapsed);
        max = max.max(elapsed);
        total = total.saturating_add(elapsed);
        span = after.wrapping_sub(start);
    }
    let delivered = io.interrupts().wrapping_sub(initial);
    io.metric(b"anim_frames", n as u64);
    io.metric(b"anim_missed_vblanks", missed);
    io.metric(b"anim_late_draws", late);
    io.metric(b"anim_end_line_max", line_max as u64);
    io.metric(b"anim_draw_min_ticks", if n == 0 { 0 } else { min });
    io.metric(b"anim_draw_max_ticks", max);
    io.metric(b"anim_draw_total_ticks", total);
    io.metric(b"anim_irq_count", delivered);
    io.metric(b"anim_ticks", span);
    io.mark(b"anim_timeout", timeout as u32);
    if irq_timeout {
        io.irq_lost()
    }
    let ok = n == 360
        && missed == 0
        && late == 0
        && !irq_timeout
        && !timeout
        && min > 0
        && (5800 * MS..=6250 * MS).contains(&span)
        && delivered >= span / (10 * MS) - 2
        && delivered <= span / (10 * MS) + 2;
    io.mark(b"anim_ok", ok as u32);
    ok
}

pub fn run(io: &mut impl Io) -> &'static [u8] {
    let hw = capture(io, b"source", SOURCE);
    let stride = capture(io, b"stride", PIPE + 0x24);
    let size = capture(io, b"size", PIPE);
    let t = capture(io, b"timing.in", TIMING);
    let d = capture(io, b"dsi.in", DSI);
    io.checkpoint();
    if hw as usize != FB || size != SIZE || stride & 0xffff != STRIDE as u32 {
        return b"skip_buffer";
    }
    if t & 1 != 0 || d & 1 != 0 {
        return b"skip_running";
    }
    let pin12 = capture(io, b"el.cfg", ENABLE);
    let pin67 = capture(io, b"vcc.cfg", SUPPLY);
    let el = capture(io, b"el.in", ENABLE + 4);
    let vcc = capture(io, b"vcc.in", SUPPLY + 4);
    let bp = capture(io, b"bridge.vdd", BRIDGE_PWR + 4);
    let awake = capture(io, b"bridge.pdn", BRIDGE_PD_N + 4);
    let reset = capture(io, b"bridge.resetn", BRIDGE_RST_N + 4);
    io.checkpoint();
    if !output(pin12) || !output(pin67) || asserted(el) || !asserted(vcc) {
        return b"skip_pin_state";
    }
    if !asserted(bp) || !asserted(awake) || !asserted(reset) {
        return b"skip_bridge_state";
    }
    if !io.paint() {
        return b"skip_readback";
    }
    io.mark(b"pixels_read_back", 1);
    io.checkpoint();

    // The firmware already lowered EL_ON3. Observe the full minimum wait again.
    io.wait_ms(180);
    io.write(SUPPLY + 4, 0);
    io.wait_ms(550);
    let off = capture(io, b"vcc.off", SUPPLY + 4);
    io.write(SUPPLY + 4, 2);
    io.wait_ms(550);
    let on = capture(io, b"vcc.on", SUPPLY + 4);
    io.checkpoint();
    if asserted(off) || !asserted(on) {
        io.retire();
        io.write(SUPPLY + 4, 0);
        io.wait_ms(550);
        return b"skip_supply_readback";
    }
    // Use the existing framebuffer and clock/PHY setup. No PLL changes.
    let counting = capture(io, b"count.in", COUNT_EN);
    io.arm_cleanup(counting);
    io.write(COUNT_EN, counting | 3);
    io.write(DSI, 0x1f3);
    io.write(INTF_FLUSH, 2);
    io.write(FLUSH, 0x8002_0041);
    io.write(TIMING, 1);
    io.wait_ms(120);
    capture(io, b"dsi.out", DSI);
    capture(io, b"timing.out", TIMING);
    capture(io, b"count.out", COUNT_EN);
    capture(io, b"flush.out", FLUSH);
    counts(io);
    io.checkpoint();
    io.write(ENABLE + 4, 2);
    io.wait_ms(200);
    capture(io, b"el.on", ENABLE + 4);
    let (first, start) = counts(io);
    io.checkpoint();
    let anim_ok = motion(io, start, first);
    // Hold the last frame for the remainder of the V4 measurement window.
    // Even a stopped frame counter cannot block this deadline.
    while io.stamp().wrapping_sub(start) < 6800 * MS {
        io.relax();
    }

    let (last, finish) = counts(io);
    let frames = last.wrapping_sub(first) as u64;
    let elapsed = finish.wrapping_sub(start);
    io.metric(b"hold_frames", frames);
    io.metric(b"hold_ticks", elapsed);
    // No early return while the panel is enabled, including on a stalled count.
    let hz_ok = elapsed >= 6800 * 19200
        && elapsed < 8 * 19_200_000
        && frames * 19_200_000 >= 58 * elapsed
        && frames * 19_200_000 <= 62 * elapsed;
    io.mark(b"hold_58_to_62hz", hz_ok as u32);
    io.checkpoint();

    io.retire();
    // Respect the same timing constraints when returning to the boot menu.
    io.write(ENABLE + 4, 0);
    io.wait_ms(25);
    io.write(TIMING, 0);
    io.wait_ms(25);
    io.write(DSI, 0);
    io.write(COUNT_EN, counting);
    io.wait_ms(130);
    io.write(SUPPLY + 4, 0);
    io.wait_ms(550);
    io.disarm_cleanup();
    if hz_ok && anim_ok {
        b"sequence_complete"
    } else if hz_ok {
        b"animation_unconfirmed"
    } else {
        b"hold_rate_unconfirmed"
    }
}
