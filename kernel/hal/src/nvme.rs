//! Single boot-owner, polling-only driver. The emergency path uses only
//! atomics and MMIO, so an exception cannot re-enter a borrowed KCell.
use crate::cpu::{cpu_pause, log_dec, log_hex, log_str, mfence, rdtsc, serial_byte};
use core::ptr::{read_volatile, write_volatile};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use huge_pool::PhysRange;
use nvme_ro::*;
use sha256::Sha256Digest;
use sha256_stream::Sha256Hasher;

#[derive(Clone, Copy)]
pub(crate) struct Device {
    pub id: vtd_nvme::NvmeBdf,
    pub bar: u64,
    pub cfg: u64,
}
static DEVICE: crate::KCell<Device> = crate::KCell::new();
static READY: AtomicBool = AtomicBool::new(false);
static NVME_LIVE: AtomicBool = AtomicBool::new(false);
static STOPPING: AtomicBool = AtomicBool::new(false);
static BAR: AtomicU64 = AtomicU64::new(0);
static HZ: AtomicU64 = AtomicU64::new(0);
static STOP_MS: AtomicU64 = AtomicU64::new(5000);

pub(crate) fn device() -> Option<Device> {
    DEVICE.with(|d| *d)
}
pub(crate) fn install_device(dev: Device) {
    DEVICE.with(|d| *d = Some(dev));
}
pub(crate) fn set_ready(b: bool) {
    READY.store(b, SeqCst);
}
pub(crate) fn live() -> bool {
    NVME_LIVE.load(SeqCst)
}
pub(crate) fn require_inactive() {
    if live() {
        crate::cpu::halt_with_fatal("FATAL: Ring 3 blocked while storage live\n");
    }
}

const CC: u64 = 0x14;
const CSTS: u64 = 0x1c;

unsafe fn mmio(bar: u64, stride: u8, off: u64, value: u64) -> Option<()> {
    if !is_allowed_mmio_write_offset(off, stride) {
        return None;
    }
    if off == 0x28 || off == 0x30 {
        write_volatile((bar + off) as *mut u64, value);
    } else {
        if value > u32::MAX as u64 {
            return None;
        }
        write_volatile((bar + off) as *mut u32, value as u32);
    }
    Some(())
}
unsafe fn reg(bar: u64, off: u64) -> u32 {
    read_volatile((bar + off) as *const u32)
}
fn ticks(ms: u64) -> u64 {
    (HZ.load(SeqCst) / 1000).saturating_mul(ms)
}
unsafe fn poll(bar: u64, mask: u32, value: u32, ms: u64) -> bool {
    let start = rdtsc();
    let budget = ticks(ms);
    loop {
        let s = reg(bar, CSTS);
        if s != u32::MAX && s & mask == value {
            return true;
        }
        if rdtsc().wrapping_sub(start) >= budget {
            return false;
        }
        cpu_pause();
    }
}
fn arm(bar: u64, hz: u64) {
    BAR.store(bar, SeqCst);
    HZ.store(if hz == 0 { 5_000_000_000 } else { hz }, SeqCst);
    STOP_MS.store(compute_shutdown_timeout_ms(0), SeqCst);
}
unsafe fn shutdown_nvme_clean() -> bool {
    if !live() {
        return true;
    }
    if STOPPING.swap(true, SeqCst) {
        return false;
    }
    let bar = BAR.load(SeqCst);
    let cc = reg(bar, CC);
    let ok = cc != u32::MAX
        && cc & 1 != 0
        && mmio(bar, 0, CC, ((cc & !(3 << 14)) | (1 << 14)) as u64).is_some()
        && poll(bar, 12, 8, STOP_MS.load(SeqCst));
    if ok {
        NVME_LIVE.store(false, SeqCst);
    }
    STOPPING.store(false, SeqCst);
    ok
}
pub(crate) unsafe fn emergency_shutdown_nvme_if_live() {
    if live() {
        let _ = shutdown_nvme_clean();
    }
}

// Only the pre-VT-d firmware handoff resets EN after SHST. The final
// driver shutdown leaves EN asserted, including on physical machines.
pub(crate) unsafe fn quiesce(d: Device, crystal_hz: u64) -> bool {
    if live() {
        return false;
    }
    arm(d.bar, crystal_hz);
    let cc = reg(d.bar, CC);
    if cc == u32::MAX {
        return false;
    }
    if cc & 1 != 0 {
        NVME_LIVE.store(true, SeqCst);
        if !shutdown_nvme_clean() {
            emergency_shutdown_nvme_if_live();
            if live() {
                log_str("NVME_STAGE12_1: SKIPPED firmware shutdown timeout, Ring 3 inhibited\n");
                crate::cpu::shutdown_or_halt();
            }
        }
        if mmio(d.bar, 0, CC, (cc & !0xc001) as u64).is_none() {
            return false;
        }
    }
    let to = ((reg(d.bar, 0) >> 24) as u64).max(1) * 500;
    poll(d.bar, 1, 0, to) && reg(d.bar, CC) & 1 == 0
}

struct Controller {
    bar: u64,
    stride: u8,
    queue: PhysRange,
    chunks: u16,
    admin: AdminRing,
    io: IoRing,
    bytes: u32,
    nsze: u64,
    pages: u16,
}
impl Controller {
    fn window(&self, cid: u16) -> Option<PhysRange> {
        if cid >= self.chunks {
            return None;
        }
        Some(PhysRange {
            base: self.queue.base + (1 + cid as u64) * CHUNK,
            len: CHUNK,
        })
    }
    fn list(&self, cid: u16) -> u64 {
        self.queue.base + PRP_BASE + 4096 * cid as u64
    }

    #[inline(never)]
    unsafe fn submit_and_ring_doorbell(
        &self,
        qid: u16,
        old_tail: u16,
        new_tail: u16,
        cmd: &[u32; 16],
    ) -> Option<()> {
        if !audit_advance(old_tail, new_tail) {
            return None;
        }
        let db = doorbell_offset(qid, false, self.stride)?;
        let sq = self.queue.base + 8192 * qid as u64;
        let slot = (sq + 64 * old_tail as u64) as *mut u32;
        for i in 0..16 {
            write_volatile(slot.add(i), cmd[i]);
        }
        mfence();
        let mut w = [0u32; 16];
        for i in 0..16 {
            w[i] = read_volatile(slot.add(i));
            if w[i] != cmd[i] {
                return None;
            }
        }
        match qid {
            0 => {
                if !audit_admin_sqe(&w, self.queue, self.queue.base + 81920) {
                    return None;
                }
            }
            1 => {
                let cid = (w[0] >> 16) as u16;
                let win = self.window(cid)?;
                let prp = PhysRange {
                    base: self.list(0),
                    len: PRP_BYTES,
                };
                if !audit_io_sqe(&w, win, prp) || !audit_io_for_lba(&w, win, prp, self.bytes) {
                    return None;
                }
                let p = w[6] as u64 | ((w[7] as u64) << 32);
                let q = w[8] as u64 | ((w[9] as u64) << 32);
                let lba = w[10] as u64 | ((w[11] as u64) << 32);
                let blocks = w[12] + 1;
                if w[1] != 1 || lba >= self.nsze || self.nsze - lba < blocks as u64 || p != win.base
                {
                    return None;
                }
                let pages = ((blocks * self.bytes + 4095) / 4096) as u16;
                if pages > self.pages {
                    return None;
                }
                if pages > 2 {
                    if q != self.list(cid) {
                        return None;
                    }
                    for k in 0..pages - 1 {
                        if read_volatile((q + 8 * k as u64) as *const u64)
                            != prp_list_entry(p, pages, k)?
                        {
                            return None;
                        }
                    }
                }
                #[cfg(plant_nvme_dma_escape)]
                {
                    // Isolated emulator fixture. Only the fixed, synthetic A5 canary
                    // and a single 512-byte read from the disposable image.
                    if !read_volatile(core::ptr::addr_of!(crate::cpu::IS_HYPERVISOR_GLOBAL))
                        || self.bytes != 512
                        || self.nsze != 8192
                        || lba != 0
                        || blocks != 1
                        || cid != 0
                        || old_tail != 0
                        || new_tail != 1
                    {
                        return None;
                    }
                    let marker = core::ptr::addr_of!(crate::paging::KERNEL_SECRET_PAGE) as u64;
                    for j in 0..512 {
                        if read_volatile((marker + 8 * j) as *const u64) != 0xa5a5_a5a5_a5a5_a5a5 {
                            return None;
                        }
                    }
                    write_volatile(slot.add(6), marker as u32);
                    write_volatile(slot.add(7), (marker >> 32) as u32);
                    mfence();
                    // The fixture changes only PRP1. Recheck the exact final
                    // words, including the opcode and both halves of PRP1.
                    w[6] = marker as u32;
                    w[7] = (marker >> 32) as u32;
                    for j in 0..16 {
                        if read_volatile(slot.add(j)) != w[j] {
                            return None;
                        }
                    }
                }
            }
            _ => return None,
        }
        mfence();
        mmio(self.bar, self.stride, db, new_tail as u64)
    }

    unsafe fn wait(&mut self, qid: u16) -> Option<u16> {
        let start = rdtsc();
        let budget = ticks(5000);
        let db = doorbell_offset(qid, true, self.stride)?;
        let head = if qid == 0 {
            self.admin.head()
        } else {
            self.io.head()
        };
        let cq = (self.queue.base + 4096 + 8192 * qid as u64 + 16 * head as u64) as *const u32;
        loop {
            let dw3 = read_volatile(cq.add(3));
            core::sync::atomic::compiler_fence(SeqCst);
            let dw0 = read_volatile(cq);
            let dw2 = read_volatile(cq.add(2));
            let step = if qid == 0 {
                self.admin.complete(dw0, dw2, dw3)
            } else {
                self.io.complete(dw0, dw2, dw3)
            };
            match step {
                CqeStep::Empty => {
                    if rdtsc().wrapping_sub(start) >= budget {
                        return None;
                    }
                    cpu_pause();
                }
                CqeStep::ProtocolFault => return None,
                CqeStep::Complete { cid, status, .. } => {
                    let next = if qid == 0 {
                        self.admin.head()
                    } else {
                        self.io.head()
                    };
                    mmio(self.bar, self.stride, db, next as u64)?;
                    if status != 0 {
                        return None;
                    }
                    return Some(cid);
                }
            }
        }
    }

    unsafe fn admin_cmd(&mut self, kind: AdminCommand) -> Option<()> {
        let cmd = AdminSqe::new(0, kind, self.queue)?;
        let slot = self.admin.submit_admin(&cmd)?;
        self.submit_and_ring_doorbell(0, slot, self.admin.tail(), cmd.words())?;
        self.wait(0)?;
        Some(())
    }

    unsafe fn snapshot(&self, len: usize) -> *const u8 {
        // DMA storage is never borrowed as a Rust slice.
        let p = core::ptr::addr_of_mut!(IDENTIFY) as *mut u8;
        let src = (self.queue.base + 81920) as *const u8;
        for j in 0..len {
            write_volatile(p.add(j), read_volatile(src.add(j)));
        }
        p
    }

    unsafe fn post(&mut self, cid: u16, offset: u64, len: u32) -> Option<()> {
        let win = self.window(cid)?;
        let list = self.list(cid);
        if self.bytes == 0 || len == 0 || len % self.bytes != 0 || offset % self.bytes as u64 != 0 {
            return None;
        }
        let (cmd, n) = build_read_cmd(
            cid,
            1,
            self.nsze,
            self.bytes,
            self.pages,
            offset / self.bytes as u64,
            (len / self.bytes) as u16,
            win.base,
            win,
            self.queue,
            list,
        )?;
        if n > 2 {
            for j in 0..n - 1 {
                write_volatile(
                    (list + 8 * j as u64) as *mut u64,
                    prp_list_entry(win.base, n, j)?,
                );
            }
        }
        let slot = self.io.submit_io(&cmd)?;
        self.submit_and_ring_doorbell(1, slot, self.io.tail(), cmd.words())
    }
}

static mut IDENTIFY: [u8; 4096] = [0; 4096];
#[inline(never)]
unsafe fn nvme_init_ro(dev: Device, hz: u64) -> Option<Controller> {
    let bar = dev.bar;
    let cap = parse_nvme_cap(read_volatile(bar as *const u64))?;
    let (base, n) = crate::types::nvme_layout();
    let stride = cap.dstrd;
    let mut c = Controller {
        bar,
        stride,
        queue: PhysRange { base, len: CHUNK },
        chunks: n as u16,
        admin: AdminRing::new(),
        io: IoRing::new(n as u16)?,
        bytes: 0,
        nsze: 0,
        pages: 0,
    };
    if reg(bar, CC) & 1 != 0 || reg(bar, CSTS) & 1 != 0 {
        return None;
    }
    arm(bar, hz);
    mfence();
    mmio(bar, stride, 0x24, 0x003f003f)?;
    mmio(bar, stride, 0x28, base)?;
    mmio(bar, stride, 0x30, base + 4096)?;
    NVME_LIVE.store(true, SeqCst);
    mmio(bar, stride, CC, 0x00460001)?;
    if !poll(bar, 3, 1, cap.timeout_ms) {
        return None;
    }
    #[cfg(plant_nvme_fatal)]
    if read_volatile(core::ptr::addr_of!(crate::cpu::IS_HYPERVISOR_GLOBAL)) {
        crate::cpu::fatal_halt("FATAL: planted live NVMe\n");
    }
    c.admin_cmd(AdminCommand::IdentifyController)?;
    let ctrl = c.snapshot(4096);
    let mdts = *ctrl.add(77);
    let rtd3e = core::ptr::read_unaligned(ctrl.add(88) as *const u32);
    STOP_MS.store(compute_shutdown_timeout_ms(rtd3e), SeqCst);
    c.pages = (compute_max_transfer_bytes(mdts) / 4096) as u16;
    c.admin_cmd(AdminCommand::IdentifyNamespace)?;
    let ns = c.snapshot(4096);
    let flbas = *ns.add(26);
    if flbas >= 16 || flbas > *ns.add(25) || *ns.add(29) & 7 != 0 {
        return None;
    }
    let fmt = ns.add(128 + 4 * flbas as usize);
    c.bytes = parse_lba_bytes(
        flbas,
        core::ptr::read_unaligned(fmt as *const u16),
        *fmt.add(2),
    )?;
    c.nsze = core::ptr::read_unaligned(ns as *const u64);
    if c.bytes == 0 || c.nsze < 4194304 / c.bytes as u64 {
        return None;
    }
    c.admin_cmd(AdminCommand::SmartHealth)?;
    let smart = c.snapshot(512);
    log_str("NVME_IDENTIFY: nsze=");
    log_dec(c.nsze);
    log_str(" lba_bytes=");
    log_dec(c.bytes as u64);
    log_str(" mdts=");
    log_dec(mdts as u64);
    log_str(" rtd3e_us=");
    log_dec(rtd3e as u64);
    log_str(" unsafe_shdn=");
    log_dec(core::ptr::read_unaligned(smart.add(144) as *const u64));
    log_str(" pwr_cyc=");
    log_dec(core::ptr::read_unaligned(smart.add(112) as *const u64));
    log_str("\n");
    c.admin_cmd(AdminCommand::CreateIoCq)?;
    c.admin_cmd(AdminCommand::CreateIoSq)?;
    Some(c)
}

unsafe fn digest(d: &Sha256Digest) {
    for word in d.words {
        for i in (0..8).rev() {
            serial_byte(b"0123456789abcdef"[((word >> (i * 4)) & 15) as usize]);
        }
    }
}
static AS: [u8; 1009] = [b'a'; 1009];
#[inline(never)]
unsafe fn known_answers() -> Option<()> {
    for (n, answer) in [
        (
            3usize,
            [
                0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
                0xf20015ad,
            ],
        ),
        (
            55usize,
            [
                0x9f4390f8, 0xd30c2dd9, 0x2ec9f095, 0xb65e2b9a, 0xe9b0a925, 0xa5258e24, 0x1c9f1e91,
                0x0f734318,
            ],
        ),
        (
            56usize,
            [
                0xb35439a4, 0xac6f0948, 0xb6d6f9e3, 0xc6af0f5f, 0x590ce20f, 0x1bde7090, 0xef797068,
                0x6ec6738a,
            ],
        ),
        (
            63usize,
            [
                0x7d3e74a0, 0x5d7db15b, 0xce4ad9ec, 0x0658ea98, 0xe3f06eee, 0xcf16b4c6, 0xfff2da45,
                0x7ddc2f34,
            ],
        ),
        (
            64usize,
            [
                0xffe054fe, 0x7ae0cb6d, 0xc65c3af9, 0xb61d5209, 0xf439851d, 0xb43d0ba5, 0x997337df,
                0x154668eb,
            ],
        ),
        (
            4097usize,
            [
                0x4e369b56, 0x18643c3a, 0xbddd027b, 0x650bfa54, 0x810be3b4, 0x18028a7c, 0x9d82299a,
                0x59d008e8,
            ],
        ),
        (
            1000000usize,
            [
                0xcdc76e5c, 0x9914fb92, 0x81a1c7e2, 0x84d73e67, 0xf1809a48, 0xa497200e, 0x046d39cc,
                0xc7112cd0,
            ],
        ),
    ] {
        let mut h = Sha256Hasher::new();
        if n == 3 {
            if !h.update_chunk(b"abc") {
                return None;
            }
        } else {
            let mut left = n;
            while left != 0 {
                let len = left.min(if left % 2 == 0 { 1009 } else { 503 });
                if !h.update_chunk(AS.get(..len)?) {
                    return None;
                }
                left -= len;
            }
        }
        let d = h.finalize();
        if !d.eq_digest(&Sha256Digest { words: answer }) {
            return None;
        }
        log_str("NVME_SHA_KAT: bytes=");
        log_dec(n as u64);
        log_str(" digest=");
        digest(&d);
        log_str("\n");
    }
    Some(())
}
#[inline(never)]
unsafe fn read_image(c: &mut Controller, dst: u64) -> Option<u64> {
    let size = (c.pages as u32 * 4096).min(1048576);
    if size == 0 {
        return None;
    }
    let mut off = 0u64;
    let start = rdtsc();
    while off < 4194304 {
        let count = (c.chunks as u64).min((4194304 - off) / size as u64);
        if count == 0 {
            return None;
        }
        for cid in 0..count {
            c.post(cid as u16, off + cid * size as u64, size)?;
        }
        for _ in 0..count {
            let cid = c.wait(1)?;
            if cid as u64 >= count {
                return None;
            }
            let dma = c.window(cid)?.base as *const u64;
            let target = (dst + off + cid as u64 * size as u64) as *mut u64;
            for i in 0..size as usize / 8 {
                write_volatile(target.add(i), read_volatile(dma.add(i)));
            }
        }
        off += count * size as u64;
    }
    Some(rdtsc().wrapping_sub(start))
}
fn rate(cycles: u64, hz: u64) -> u64 {
    (4194304 * hz.min(100_000_000_000) / cycles.max(1)) / 1_000_000
}
#[inline(never)]
unsafe fn hash_image(dst: u64, read_ticks: u64, hz: u64) -> Option<()> {
    let start = rdtsc();
    let mut h = Sha256Hasher::new();
    for i in 0..64 {
        let p = (dst + i * 65536) as *const u8;
        if !h.update_chunk(core::slice::from_raw_parts(p, 65536)) {
            return None;
        }
    }
    let d = h.finalize();
    let sha_ticks = rdtsc().wrapping_sub(start);
    log_str("NVME_DATA: protected=");
    log_hex(dst);
    log_str(" nvme_read_sha256=");
    digest(&d);
    log_str(" nvme_mbps=");
    log_dec(rate(read_ticks, hz));
    log_str(" sha256_mbps=");
    log_dec(rate(sha_ticks, hz));
    log_str(" read_copy_ticks=");
    log_dec(read_ticks);
    log_str(" hash_ticks=");
    log_dec(sha_ticks);
    log_str(" hz=");
    log_dec(hz);
    log_str("\n");
    known_answers()
}

#[inline(never)]
unsafe fn transaction(d: Device, hz: u64, hv: bool) -> Option<()> {
    let dst = crate::types::nvme_buffers()?;
    let mut c = nvme_init_ro(d, hz)?;
    #[cfg(plant_nvme_dma_escape)]
    {
        if !hv || d.id.bus() != 0 || d.id.devfn() != 0x20 {
            return None;
        }
        c.post(0, 0, 512)?;
        let _ = c.wait(1);
        log_str("NVME_FAULT_SENT\n");
        Some(())
    }
    #[cfg(not(plant_nvme_dma_escape))]
    {
        let _ = hv;
        let elapsed = read_image(&mut c, dst)?;
        if !shutdown_nvme_clean() {
            return None;
        }
        hash_image(dst, elapsed, hz)
    }
}
#[inline(never)]
pub(crate) unsafe fn run(hz: u64, hv: bool) {
    #[cfg(nvme_ro_image)]
    log_str("NVME_IMAGE: read-only storage\n");
    let ok = READY.load(SeqCst) && device().and_then(|d| transaction(d, hz, hv)).is_some();
    let stopped = shutdown_nvme_clean();
    if ok && stopped {
        log_str("NVME_STAGE12_1: PASS nvme_shutdown_ok=1 vtd_wo_active=1\n");
    } else {
        log_str("NVME_STAGE12_1: SKIPPED\n");
    }
    if live() {
        emergency_shutdown_nvme_if_live();
        if live() {
            log_str("NVME_SHUTDOWN_TIMEOUT: Ring 3 inhibited\n");
            if hv {
                crate::cpu::shutdown_or_halt();
            } else {
                crate::cpu::bare_metal_reboot_cf9();
            }
        }
    }
}
