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
const _: () = assert!(FB + STRIDE * HEIGHT == 0xfde0_0000);

pub trait Io {
    fn read(&mut self, addr: usize) -> u32;
    fn write(&mut self, addr: usize, value: u32);
    fn wait_ms(&mut self, ms: u64);
    fn mark(&mut self, label: &[u8], val: u32);
    fn checkpoint(&mut self);
    fn paint(&mut self) -> bool;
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
        return b"skip_supply_readback";
    }
    // Use the existing framebuffer and clock/PHY setup. No PLL changes.
    let counting = capture(io, b"count.in", COUNT_EN);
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
    io.wait_ms(6800);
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
    if hz_ok {
        b"sequence_complete"
    } else {
        b"hold_rate_unconfirmed"
    }
}

pub const GREEN: u32 = 0x0018_e060;
pub const WHITE: u32 = 0x00ff_ffff;
pub const INK: u32 = 0x000a_211d;
// A wide stripe and a high-contrast build label. No font or heap required.
const WORD: [[u8; 7]; 11] = [
    [15, 16, 16, 16, 16, 16, 15],
    [30, 17, 17, 30, 20, 18, 17],
    [31, 16, 16, 30, 16, 16, 31],
    [14, 17, 17, 31, 17, 17, 17],
    [31, 4, 4, 4, 4, 4, 4],
    [31, 16, 16, 30, 16, 16, 31],
    [14, 17, 17, 17, 17, 17, 14],
    [15, 16, 16, 14, 1, 1, 30],
    [0, 0, 0, 0, 0, 0, 0],
    [17, 17, 17, 17, 17, 10, 4],
    [2, 6, 10, 18, 31, 2, 2],
];
#[inline(always)]
pub fn pixel(x: usize, y: usize) -> u32 {
    if !(360..720).contains(&y) {
        return GREEN;
    }
    if (180..1740).contains(&x) && (456..624).contains(&y) {
        let col = (x - 180) / 24;
        let row = (y - 456) / 24;
        let sub = col % 6;
        if sub < 5 && WORD[col / 6][row] & (16 >> sub) != 0 {
            return INK;
        }
    }
    WHITE
}
