//! Single boot-owner, polling-only driver. The emergency path uses only
//! atomics and MMIO, so an exception cannot re-enter a borrowed KCell.
use crate::cpu::{cpu_pause, log_dec, log_hex, log_str, mfence, rdtsc, serial_byte};
use crate::types::{BootInfo, MediaReport};
use airlock_pack::{
    read_address, validate_cfg_lba, validate_tile_entry, AirlockSession, PackHeader, Step12Cfg,
    TileEntry,
};
use core::ptr::{read_volatile, write_volatile};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use huge_pool::{ChunkState, HugePool, PhysRange, PoolZone};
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
pub(crate) fn is_ready() -> bool {
    READY.load(SeqCst)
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
    // Also bound emergency shutdown if the timestamp counter stops advancing.
    for _ in 0..=budget {
        let s = reg(bar, CSTS);
        if s != u32::MAX && s & mask == value {
            return true;
        }
        if rdtsc().wrapping_sub(start) >= budget {
            return false;
        }
        cpu_pause();
    }
    false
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

// Leave a firmware-enabled controller in shutdown complete until the
// driver is ready to take over. An aborted boot must not reset it here.
pub(crate) unsafe fn quiesce(d: Device, crystal_hz: u64, is_hypervisor: bool) -> bool {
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
                if is_hypervisor {
                    crate::cpu::shutdown_or_halt();
                }
                crate::cpu::bare_metal_reboot_cf9();
            }
        }
        return true;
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
unsafe fn nvme_init_ro(dev: Device, hz: u64, m: &mut MediaReport) -> Option<Controller> {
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
    arm(bar, hz);
    let cc = reg(bar, CC);
    if cc & 1 != 0 {
        // Reset only the shutdown-complete controller handed off by quiesce.
        if cc == u32::MAX || reg(bar, CSTS) & 12 != 8 {
            return None;
        }
        mmio(bar, stride, CC, (cc & !0xc001) as u64)?;
    }
    if !poll(bar, 1, 0, cap.timeout_ms) || reg(bar, CC) & 1 != 0 {
        return None;
    }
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
    if c.bytes == 0 || c.nsze < 4096 / c.bytes as u64 {
        return None;
    }
    c.admin_cmd(AdminCommand::SmartHealth)?;
    let smart = c.snapshot(512);
    m.bdf = ((dev.id.bus() as u16) << 8) | dev.id.devfn() as u16;
    m.lba = c.bytes;
    m.mdts_kib = c.pages as u32 * 4;
    m.unsafe_shdn = core::ptr::read_unaligned(smart.add(144) as *const u64);
    m.pwr_cyc = core::ptr::read_unaligned(smart.add(112) as *const u64);
    m.identified = true;
    log_str("NVME_IDENTIFY: nsze=");
    log_dec(c.nsze);
    log_str(" lba_bytes=");
    log_dec(c.bytes as u64);
    log_str(" mdts=");
    log_dec(mdts as u64);
    log_str(" rtd3e_us=");
    log_dec(rtd3e as u64);
    log_str(" unsafe_shdn=");
    log_dec(m.unsafe_shdn);
    log_str(" pwr_cyc=");
    log_dec(m.pwr_cyc);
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

static METRICS: crate::KCell<MediaReport> = crate::KCell::new();
pub(crate) fn report() -> MediaReport {
    METRICS.with(|r| (*r).unwrap_or_default())
}

fn now() -> u64 {
    crate::cpu::rdtsc_serialized().raw()
}
fn us(cycles: u64, hz: u64) -> u64 {
    cycles.saturating_mul(1_000_000) / hz.max(1)
}

#[derive(Clone, Copy)]
struct Pack {
    start: u64,
    size: u64,
}
impl Pack {
    // Every normal I/O passes this bounds check, including rounded tail reads.
    // The only other post is the separately built DMA fault plant.
    #[inline(never)]
    unsafe fn copy(
        &self,
        c: &mut Controller,
        offset: u64,
        dst: PhysRange,
        bytes: u64,
    ) -> Option<()> {
        let size = (c.pages as u64 * 4096).min(1048576);
        if size == 0 || bytes == 0 || bytes > dst.len || bytes % 4096 != 0 {
            return None;
        }
        let mut off = 0;
        while off < bytes {
            let count = (bytes - off).div_ceil(size).min(c.chunks as u64);
            for cid in 0..count {
                let pos = off + cid * size;
                let len = size.min(bytes - pos) as u32;
                let addr = read_address(self.start, self.size, offset.checked_add(pos)?, len)?;
                c.post(cid as u16, addr, len)?;
            }
            for _ in 0..count {
                let cid = c.wait(1)?;
                if cid as u64 >= count {
                    return None;
                }
                let pos = off + cid as u64 * size;
                let len = size.min(bytes - pos);
                let win = c.window(cid)?;
                let mut j = 0;
                while j < len {
                    let step = (len - j).min(65536);
                    crate::memcpy(
                        (dst.base + pos + j) as *mut u8,
                        (win.base + j) as *const u8,
                        step as usize,
                    );
                    j += step;
                }
            }
            off += (count * size).min(bytes - off);
        }
        Some(())
    }
}

unsafe fn hash(base: u64, len: u64) -> Option<Sha256Digest> {
    let mut h = Sha256Hasher::new();
    let mut j = 0;
    while j < len {
        let step = (len - j).min(65536);
        if !h.update_chunk(core::slice::from_raw_parts(
            (base + j) as *const u8,
            step as usize,
        )) {
            return None;
        }
        j += step;
    }
    Some(h.finalize())
}

fn reserve(pool: &mut HugePool, i: usize, n: usize) -> Option<PhysRange> {
    let mut first = 0;
    for j in 0..n {
        let (base, PoolZone::ProtectedPool, ChunkState::Free) = pool.inspect(i + j)? else {
            return None;
        };
        if j == 0 {
            first = base;
        }
        if base != first + j as u64 * CHUNK || !pool.begin_check(i + j) {
            return None;
        }
    }
    Some(PhysRange {
        base: first,
        len: n as u64 * CHUNK,
    })
}

unsafe fn scrub(pool: &mut HugePool, i: usize) -> Option<()> {
    let (base, PoolZone::ProtectedPool, ChunkState::Scrubbing { done_4k: 0 }) = pool.inspect(i)?
    else {
        return None;
    };
    let mut total = 0;
    while let Some((pa, n)) = pool.step_scrub(i, 16) {
        if n == 0 || n > 16 || pa != base + total {
            return None;
        }
        crate::memset(pa as *mut u8, 0, n as usize * 4096);
        total += n as u64 * 4096;
    }
    if total == CHUNK && matches!(pool.inspect(i)?.2, ChunkState::Free) {
        Some(())
    } else {
        None
    }
}

// Check all records before acting on the first one. Later reads of the manifest
// use the same private, DMA-inaccessible copy, never a second device snapshot.
#[inline(never)]
unsafe fn manifest(
    c: &mut Controller,
    info: &BootInfo,
    meta: PhysRange,
) -> Option<(Pack, PackHeader)> {
    let cfg = match &crate::uefi::step12_cfg() {
        Some(b) => {
            log_str("STEP12_CFG: loaded_image present\n");
            let cfg = Step12Cfg::parse(b)?;
            let _lbas = validate_cfg_lba(&cfg, c.bytes as u64, c.nsze)?;
            Some(cfg)
        }
        None if info.features.is_hypervisor => {
            log_str("STEP12_CFG: missing virtual LBA0\n");
            None
        }
        None => {
            log_str("STEP12_CFG: missing pack skipped\n");
            return None;
        }
    };
    let mut pack = match cfg {
        Some(h) => Pack {
            start: h.byte_offset,
            size: h.pack_bytes,
        },
        None => Pack {
            start: 0,
            size: 4096,
        },
    };
    pack.copy(c, 0, meta, 4096)?;
    let head = PackHeader::parse(&*(meta.base as *const [u8; 64]))?;
    let digest = hash(meta.base, 64)?;
    if let Some(cfg) = cfg {
        if pack.size != head.total_pack_bytes || !digest.eq_digest(&cfg.expected_header_sha256) {
            return None;
        }
    } else {
        if head.total_pack_bytes.checked_div(c.bytes as u64)? > c.nsze {
            return None;
        }
        pack.size = head.total_pack_bytes;
    }
    let len = head.tile_count as u64 * 64;
    let end = (64 + len).div_ceil(4096) * 4096;
    if end > 4096 {
        pack.copy(
            c,
            4096,
            PhysRange {
                base: meta.base + 4096,
                len: meta.len - 4096,
            },
            end - 4096,
        )?;
    }
    if !hash(meta.base + 64, len)?.eq_digest(&head.manifest_sha256) {
        return None;
    }
    let mut prev = end;
    for i in 0..head.tile_count {
        let t = entry(&head, meta, i, prev)?;
        prev = t.byte_offset + t.byte_len as u64;
    }
    log_str("AIRLOCK_MANIFEST: CREATEOS12 sha256=1 tiles=");
    log_dec(head.tile_count as u64);
    log_str(" start=");
    log_dec(pack.start);
    log_str(" bytes=");
    log_dec(pack.size);
    log_str("\n");
    Some((pack, head))
}

unsafe fn entry(head: &PackHeader, meta: PhysRange, i: u32, prev: u64) -> Option<TileEntry> {
    if i >= head.tile_count || (i as u64 + 2) * 64 > meta.len {
        return None;
    }
    validate_tile_entry(
        head,
        &*((meta.base + 64 + i as u64 * 64) as *const [u8; 64]),
        prev,
    )
}

#[inline(never)]
unsafe fn benchmark(
    c: &mut Controller,
    pack: Pack,
    dst: PhysRange,
    hz: u64,
    m: &mut MediaReport,
) -> Option<()> {
    let bytes = pack.size.min(dst.len);
    let start = now();
    pack.copy(c, 0, dst, bytes)?;
    let middle = now();
    let d = hash(dst.base, bytes)?;
    let sha = now().wrapping_sub(middle);
    let read = middle.wrapping_sub(start);
    let rate = |ticks: u64| bytes.saturating_mul(hz) / ticks.max(1) / 1_000_000;
    m.nvme_mbps = rate(read);
    m.sha_mbps = rate(sha);
    log_str("NVME_DATA: protected=");
    log_hex(dst.base);
    log_str(" nvme_read_sha256=");
    digest(&d);
    log_str(" nvme_mbps=");
    log_dec(m.nvme_mbps);
    log_str(" sha256_mbps=");
    log_dec(m.sha_mbps);
    log_str(" read_copy_ticks=");
    log_dec(read);
    log_str(" hash_ticks=");
    log_dec(sha);
    log_str(" hz=");
    log_dec(hz);
    log_str(" bytes=");
    log_dec(bytes);
    log_str("\n");
    known_answers()?;
    m.kat = true;
    Some(())
}

#[inline(never)]
unsafe fn verify(pool: &mut HugePool, idx: usize, t: TileEntry, dst: PhysRange) -> Option<bool> {
    let mut session = AirlockSession::new(t, idx)?;
    let mut j = 0;
    while j < t.byte_len {
        let len = (t.byte_len - j).min(65536);
        let slice = core::slice::from_raw_parts((dst.base + j as u64) as *const u8, len as usize);
        if !session.feed_step(slice) {
            return None;
        }
        j += len;
    }
    session.finish_and_publish(pool)
}

fn median(a: &mut [u64]) -> u64 {
    if a.is_empty() {
        return 0;
    }
    for i in 1..a.len() {
        let x = a[i];
        let mut j = i;
        while j > 0 && a[j - 1] > x {
            a[j] = a[j - 1];
            j -= 1;
        }
        a[j] = x;
    }
    let lo = a[(a.len() - 1) / 2];
    lo + (a[a.len() / 2] - lo) / 2
}

#[inline(never)]
unsafe fn playback(
    c: &mut Controller,
    pool: &mut HugePool,
    info: &BootInfo,
    hz: u64,
    pack: Pack,
    head: PackHeader,
    meta: PhysRange,
    m: &mut MediaReport,
) -> Option<()> {
    let g = &info.gop;
    let n = c.chunks as usize;
    let back = match crate::fb::bytes(g) {
        Some(bytes) => Some(reserve(pool, n + 5, bytes.div_ceil(CHUNK) as usize)?),
        None => None,
    };
    // Disjoint from the largest possible manifest (64 + 1024*64).
    let samples = (meta.base + 131072) as *mut u64;
    // The complete manifest was checked in order above. Defer the table
    // until playback has finished. Keep it pinned across shutdown.
    let first = entry(&head, meta, 0, 0)?;
    let skip = u32::from(first.kind == 3);
    let mut prev = if skip == 1 {
        first.byte_offset + first.byte_len as u64
    } else {
        0
    };
    let mut table = false;
    for i in (skip..head.tile_count).chain(0..skip) {
        let t = entry(&head, meta, i, if i == 0 { 0 } else { prev })?;
        prev = t.byte_offset + t.byte_len as u64;
        let input = t.kind == 3 && i == 0;
        if !input && t.kind != 1 {
            continue;
        }
        let idx = if input { n + 4 } else { n + 3 };
        let start = now();
        let dst = reserve(pool, idx, 1)?;
        let rounded = (t.byte_len as u64).div_ceil(4096) * 4096;
        pack.copy(c, t.byte_offset, dst, rounded)?;
        let before = now();
        let ok = verify(pool, idx, t, dst)?;
        let sha = now().wrapping_sub(before);
        if !ok {
            scrub(pool, idx)?;
            for j in 0..CHUNK / 8 {
                if read_volatile((dst.base + 8 * j) as *const u64) != 0 {
                    return None;
                }
            }
            m.rejected += 1;
            log_str("AIRLOCK_TILE_REJECT: tile=");
            log_dec(i as u64);
            log_str(" scrubbed=2097152 published=0 painted=0\n");
            continue;
        }
        let pin = pool.pin(idx)?;
        let src = pool.pinned_range(&pin)?;
        if src.base != dst.base || src.len != t.byte_len as u64 {
            return None;
        }
        log_str("AIRLOCK_PUBLISHED: tile=");
        log_dec(i as u64);
        log_str(" PublishedRO bytes=");
        log_dec(src.len);
        log_str("\n");
        if input {
            crate::types::save_input(idx, pin);
            table = true;
            continue;
        }
        let draw = back.and_then(|buffer| crate::fb::draw(g, m, &t, src, buffer));
        if pool.unpin(pin).is_err() || !pool.begin_reclaim(idx) {
            return None;
        }
        scrub(pool, idx)?;
        let elapsed = now().wrapping_sub(start);
        if let Some((decode, blit)) = draw {
            *samples.add(m.frames) = decode;
            *samples.add(1024 + m.frames) = sha;
            *samples.add(2048 + m.frames) = blit;
            m.frames += 1;
            m.blit_us = us(blit, hz);
            m.frame_max_us = m.frame_max_us.max(us(elapsed, hz));
            log_str("AIRLOCK_PAINT: tile=");
            log_dec(i as u64);
            log_str(" rgb565 wc=1\n");
            if !info.features.is_hypervisor {
                while now().wrapping_sub(start) < hz / 30 {
                    cpu_pause();
                }
            }
        }
    }
    m.complete = table && m.rejected == 0 && m.frames + 1 == head.tile_count as usize;
    Some(())
}

// Keep sorting and summary work outside the controller-live interval.
unsafe fn summarize(m: &mut MediaReport, hz: u64) {
    if m.frames == 0 {
        return;
    }
    let (_, n) = crate::types::nvme_layout();
    let Some(meta) = crate::types::with_media(|p| {
        let (base, PoolZone::ProtectedPool, ChunkState::AirlockChecking { .. }) =
            p.inspect(n + 2)?
        else {
            return None;
        };
        Some(base)
    }) else {
        return;
    };
    let samples = (meta + 131072) as *mut u64;
    let med = |j| {
        us(
            median(core::slice::from_raw_parts_mut(samples.add(j), m.frames)),
            hz,
        )
    };
    m.decode_us = med(0);
    m.sha_us = med(1024);
    m.blit_us = med(2048);
}

#[inline(never)]
unsafe fn transaction(
    d: Device,
    hz: u64,
    info: &BootInfo,
    pool: &mut HugePool,
    m: &mut MediaReport,
) -> Option<()> {
    let mut c = nvme_init_ro(d, hz, m)?;
    let n = c.chunks as usize;
    for i in 0..n {
        let (base, PoolZone::DmaStaging, _) = pool.inspect(i)? else {
            return None;
        };
        if base != c.window(i as u16)?.base || !pool.grant(i, i as u8) {
            return None;
        }
    }
    #[cfg(plant_nvme_dma_escape)]
    {
        if !info.features.is_hypervisor || d.id.bus() != 0 || d.id.devfn() != 0x20 {
            return None;
        }
        c.post(0, 0, 512)?;
        let _ = c.wait(1);
        log_str("NVME_FAULT_SENT\n");
        Some(())
    }
    #[cfg(not(plant_nvme_dma_escape))]
    {
        let meta = reserve(pool, n + 2, 1)?;
        let (pack, head) = manifest(&mut c, info, meta)?;
        m.manifest_ok = true;
        // Keep the protected benchmark prefix available for the QMP witness.
        let prefix = reserve(pool, n, 2)?;
        benchmark(&mut c, pack, prefix, hz, m)?;
        playback(&mut c, pool, info, hz, pack, head, meta, m)
    }
}

#[inline(never)]
pub(crate) unsafe fn run(hz: u64, info: &BootInfo) {
    #[cfg(nvme_ro_image)]
    log_str("NVME_IMAGE: read-only storage\n");
    let mut m = MediaReport::default();
    (m.base, m.mib, m.zero_us) = crate::types::pool_metrics(hz);
    let ok = READY.load(SeqCst)
        && device()
            .and_then(|d| crate::types::with_media(|pool| transaction(d, hz, info, pool, &mut m)))
            .is_some();
    let active = live();
    let stopped = shutdown_nvme_clean();
    set_ready(false);
    m.shutdown_ok = active && stopped;
    if live() {
        emergency_shutdown_nvme_if_live();
        if live() {
            log_str("NVME_SHUTDOWN_TIMEOUT: Ring 3 inhibited\n");
            if info.features.is_hypervisor {
                crate::cpu::shutdown_or_halt();
            } else {
                crate::cpu::bare_metal_reboot_cf9();
            }
        }
    }
    summarize(&mut m, hz);
    if ok && m.shutdown_ok {
        log_str("NVME_STAGE12_1: PASS nvme_shutdown_ok=1 vtd_wo_active=1\n");
    } else {
        log_str("NVME_STAGE12_1: SKIPPED\n");
    }
    if active {
        log_str("NVME_VIDEO: frames=");
        log_dec(m.frames as u64);
        log_str(" rejected=");
        log_dec(m.rejected as u64);
        log_str(" decode_med_us=");
        log_dec(m.decode_us);
        log_str(" sha_med_us=");
        log_dec(m.sha_us);
        log_str(" blit_med_us=");
        log_dec(m.blit_us);
        log_str(" frame_max_us=");
        log_dec(m.frame_max_us);
        log_str(" pixel_format=");
        log_dec(info.gop.pixel_format as u64);
        log_str(" fb=");
        log_hex(info.gop.fb_base.raw());
        log_str(" width=");
        log_dec(info.gop.h_res as u64);
        log_str(" height=");
        log_dec(info.gop.v_res as u64);
        log_str(" stride=");
        log_dec(info.gop.ppsl as u64);
        log_str(" nvme_shutdown_ok=");
        log_dec(m.shutdown_ok as u64);
        log_str("\n");
        let (_, n) = crate::types::nvme_layout();
        // Never recycle DMA buffers while the controller is live. The two
        // benchmark slabs are intentionally retained for the stopped guest.
        let cleaned = crate::types::with_media(|pool| {
            for i in n + 2..huge_pool::MAX_POOL_CHUNKS {
                let Some((_, _, state)) = pool.inspect(i) else {
                    break;
                };
                if matches!(state, ChunkState::AirlockChecking { .. }) {
                    if !pool.retire(i) {
                        return None;
                    }
                    scrub(pool, i)?;
                }
            }
            Some(())
        });
        if cleaned.is_none() {
            m.complete = false;
            log_str("NVME_CLEANUP: incomplete\n");
        }
    }
    METRICS.with(|slot| *slot = Some(m));
}

// ===========================================================================
// Phase 3: Live PCIe NVMe Anti-Brick 4-Partition GPT `LbaWall` + Asymmetric
//          VT-d (`RxInSlabs WO 0x82` / `TxOutSlab RO 0x81`) + Real Hardware
//          AEAD Dual-Superblock CoW Commit & Clean `SHST=2` Shutdown (`+0` asm)
// ===========================================================================

#[derive(Copy, Clone)]
pub struct ProdNvmeRwReport {
    pub present: bool,
    pub identified: bool,
    pub nsze: u64,
    pub lba_bytes: u32,
    pub unsafe_shdn: u64,
    pub gpt_wall_minted: bool,
    pub wall_first_lba: u64,
    pub wall_last_lba: u64,
    pub bad_writes_rejected: u32,
    pub bad_opcs_rejected: u32,
    pub cow_write_ok: bool,
    pub flush_count: u32,
    pub readback_decrypt_ok: bool,
    pub tx_scrubbed: bool,
    pub shutdown_ok: bool,
}

#[repr(C, align(64))]
struct ProdNvmeWork {
    mbr: [u8; 512],
    pri_gpt: [u8; 512],
    bak_gpt: [u8; 512],
    gpt_entries: [u8; 16384],
    data_buf: [u8; 4096],
    sb_page: [u8; 4096],
    read_buf: [u8; 4096],
}

struct ProdNvmeCell {
    inner: core::cell::UnsafeCell<ProdNvmeWork>,
}
unsafe impl Sync for ProdNvmeCell {}

static PROD_NVME_WORK: ProdNvmeCell = ProdNvmeCell {
    inner: core::cell::UnsafeCell::new(ProdNvmeWork {
        mbr: [0u8; 512],
        pri_gpt: [0u8; 512],
        bak_gpt: [0u8; 512],
        gpt_entries: [0u8; 16384],
        data_buf: [0u8; 4096],
        sb_page: [0u8; 4096],
        read_buf: [0u8; 4096],
    }),
};

#[inline(never)]
unsafe fn submit_walled_io_and_wait(
    c: &Controller,
    io_tail: &mut u16,
    io_head: &mut u16,
    wall: &lba_wall::LbaWall,
    rx_lo: u64,
    rx_hi: u64,
    tx_lo: u64,
    tx_hi: u64,
    cmd: &[u32; 16],
) -> bool {
    let old_tail = *io_tail;
    let new_tail = (old_tail + 1) & 63;
    let Some(sq_db) = doorbell_offset(1, false, c.stride) else {
        return false;
    };
    let Some(cq_db) = doorbell_offset(1, true, c.stride) else {
        return false;
    };
    let sq_slot = (c.queue.base + 8192 + 64 * old_tail as u64) as *mut u32;
    let mut i = 0usize;
    while i < 16 {
        write_volatile(sq_slot.add(i), cmd[i]);
        i += 1;
    }
    mfence();
    let mut readback = [0u32; 16];
    let mut k = 0usize;
    while k < 16 {
        readback[k] = read_volatile(sq_slot.add(k));
        if readback[k] != cmd[k] {
            return false;
        }
        k += 1;
    }
    // Verus pre-doorbell audit on exact volatile SQE readback!
    if !nvme_rw_walled::audit_walled_io_sqe(&readback, wall, rx_lo, rx_hi, tx_lo, tx_hi) {
        return false;
    }
    mfence();
    if mmio(c.bar, c.stride, sq_db, new_tail as u64).is_none() {
        return false;
    }
    *io_tail = new_tail;

    let head = *io_head;
    let cq_entry = (c.queue.base + 4096 + 8192 + 16 * head as u64) as *const u32;
    let start = rdtsc();
    let budget = ticks(5000);
    loop {
        let dw3 = read_volatile(cq_entry.add(3));
        core::sync::atomic::compiler_fence(SeqCst);
        if ((dw3 >> 16) & 1) == 1 {
            let status = (dw3 >> 17) & 0x7FFF;
            let next_head = (head + 1) & 63;
            *io_head = next_head;
            if mmio(c.bar, c.stride, cq_db, next_head as u64).is_none() {
                return false;
            }
            return status == 0;
        }
        if rdtsc().wrapping_sub(start) >= budget {
            return false;
        }
        cpu_pause();
    }
}

#[inline(never)]
unsafe fn copy_volatile_from_dma(src_pa: u64, dst: &mut [u8]) {
    let src = src_pa as *const u8;
    let mut i = 0usize;
    while i < dst.len() {
        dst[i] = read_volatile(src.add(i));
        i += 1;
    }
}

#[inline(never)]
unsafe fn copy_volatile_to_dma(src: &[u8], dst_pa: u64) {
    let dst = dst_pa as *mut u8;
    let mut i = 0usize;
    while i < src.len() {
        write_volatile(dst.add(i), src[i]);
        i += 1;
    }
    mfence();
}

#[inline(never)]
unsafe fn run_prod_nvme_rw_antibrick_inner(hz: u64) -> ProdNvmeRwReport {
    let mut rep = ProdNvmeRwReport {
        present: false,
        identified: false,
        nsze: 0,
        lba_bytes: 0,
        unsafe_shdn: 0,
        gpt_wall_minted: false,
        wall_first_lba: 0,
        wall_last_lba: 0,
        bad_writes_rejected: 0,
        bad_opcs_rejected: 0,
        cow_write_ok: false,
        flush_count: 0,
        readback_decrypt_ok: false,
        tx_scrubbed: false,
        shutdown_ok: false,
    };
    let Some(dev) = device() else {
        return rep;
    };
    if !is_ready() {
        return rep;
    }
    rep.present = true;

    let (base, n) = crate::types::nvme_layout();
    if n < 2 {
        return rep;
    }
    let rx_lo = base + CHUNK;
    let rx_hi = base + (n as u64) * CHUNK;
    let tx_lo = rx_hi;
    let tx_hi = tx_lo + CHUNK;

    let ws = &mut *PROD_NVME_WORK.inner.get();
    let ws_ptr = (ws as *mut ProdNvmeWork) as *mut u8;
    let ws_len = core::mem::size_of::<ProdNvmeWork>();
    crate::secret::hal_explicit_zero(ws_ptr, ws_len);

    let mut m = MediaReport::default();
    if let Some(mut c) = nvme_init_ro(dev, hz, &mut m) {
        rep.identified = true;
        rep.nsze = c.nsze;
        rep.lba_bytes = c.bytes;
        rep.unsafe_shdn = m.unsafe_shdn;

        if c.bytes == 512 && c.nsze >= 65_536 {
            // 1. Read real Protective MBR (LBA 0), Primary GPT (LBA 1), 128 GPT Entries (LBA 2..33),
            //    and Backup GPT (LBA nsze-1) via hardware PCIe NVMe Read into RxInSlabs (`WO` 0x82)!
            let r0 = c.post(0, 0, 512).and_then(|_| c.wait(1)).is_some();
            if r0 { copy_volatile_from_dma(rx_lo, &mut ws.mbr); }
            let r1 = r0 && c.post(0, 512, 512).and_then(|_| c.wait(1)).is_some();
            if r1 { copy_volatile_from_dma(rx_lo, &mut ws.pri_gpt); }
            let r2 = r1 && c.post(0, 1024, 16384).and_then(|_| c.wait(1)).is_some();
            if r2 { copy_volatile_from_dma(rx_lo, &mut ws.gpt_entries); }
            let r3 = r2 && c.post(0, (c.nsze - 1) * 512, 512).and_then(|_| c.wait(1)).is_some();
            if r3 { copy_volatile_from_dma(rx_lo, &mut ws.bak_gpt); }

            // 2. Mint Verus linear `LbaWall` strictly inside Partition 4 (`CREATEOS_VAULT_TYPE_GUID`)!
            if r3 {
                if let Some(wall) = lba_wall::LbaWall::verify_gpt_and_mint(
                    &ws.mbr,
                    &ws.pri_gpt,
                    &ws.bak_gpt,
                    &ws.gpt_entries,
                    c.nsze,
                    512,
                ) {
                    rep.gpt_wall_minted = true;
                    rep.wall_first_lba = wall.first_lba();
                    rep.wall_last_lba = wall.last_lba();

                    // 3. Reject ALL 9 out-of-wall write attempts & 4 destructive opcodes (0 doorbells rung!)
                    let bad_lbas: [u64; 9] = [
                        0, 1, 2048, 6144, 8192,
                        rep.wall_first_lba - 1,
                        rep.wall_last_lba + 1,
                        u64::MAX,
                        c.nsze - 1,
                    ];
                    let mut bi = 0usize;
                    while bi < 9 {
                        let slba = bad_lbas[bi];
                        let forged: [u32; 16] = [
                            (10u32 << 16) | 0x01u32, 1, 0, 0, 0, 0,
                            tx_lo as u32, (tx_lo >> 32) as u32, 0, 0,
                            slba as u32, (slba >> 32) as u32, 0, 0, 0, 0,
                        ];
                        if !wall.check_write_range(slba, 1)
                            && nvme_rw_walled::build_walled_write_sqe(10, 1, &wall, slba, 1, tx_lo, tx_lo).is_none()
                            && !nvme_rw_walled::audit_walled_io_sqe(&forged, &wall, rx_lo, rx_hi, tx_lo, tx_hi)
                        {
                            rep.bad_writes_rejected += 1;
                        }
                        bi += 1;
                    }
                    let bad_opcs: [u32; 4] = [0x80, 0x84, 0x09, 0x08];
                    let mut oi = 0usize;
                    while oi < 4 {
                        let forged: [u32; 16] = [
                            (11u32 << 16) | bad_opcs[oi], 1, 0, 0, 0, 0,
                            tx_lo as u32, (tx_lo >> 32) as u32, 0, 0,
                            rep.wall_first_lba as u32, (rep.wall_first_lba >> 32) as u32, 7, 0, 0, 0,
                        ];
                        if !nvme_rw_walled::audit_walled_io_sqe(&forged, &wall, rx_lo, rx_hi, tx_lo, tx_hi) {
                            rep.bad_opcs_rejected += 1;
                        }
                        oi += 1;
                    }

                    // 4. Live Hardware AEAD Dual-Superblock CoW Commit inside `LbaWall` via `TxOutSlab` (`RO` 0x81)!
                    let mut io_tail = c.io.tail();
                    let mut io_head = c.io.head();
                    let sb_a = nvme_rw_walled::VaultSuperblock {
                        epoch: 1,
                        active_data_slot: 0,
                        tpm_nv_counter: 1,
                        nonce_counter: 1,
                        root_tag: [0x11u8; 16],
                    };
                    if let Some(plan) = nvme_rw_walled::next_cow_plan(true, &sb_a, &wall) {
                        let vmk: [u8; 32] = [0x7Eu8; 32];
                        let marker = b"FACTOTUM_VMK_VAULT_SECRET_PAYLOAD_V2";
                        let mut mi = 0usize;
                        while mi < marker.len() {
                            ws.data_buf[mi] = marker[mi];
                            mi += 1;
                        }
                        let aad = aead_chacha20::encode_vault_aad(aead_chacha20::VaultAad {
                            version: 2,
                            epoch: plan.new_epoch,
                            lba: plan.target_data_lba,
                            slot_id: plan.target_data_slot as u32,
                            payload_len: 4096,
                            flags: 1,
                        });
                        if let Some(mut nsrc) = aead_chacha20::AeadNonceSource::new(1u32) {
                            if let Some(nonce) = nsrc.next_nonce() {
                                if let Some(tag) = aead_chacha20::aead_encrypt_in_place(&vmk, &nonce, &aad, &mut ws.data_buf) {
                                    // Step A: Copy ciphertext ONLY to `TxOutSlab` (`RO` in DMAR1) -> Write -> Scrub -> Flush!
                                    copy_volatile_to_dma(&ws.data_buf, tx_lo);
                                    let w_data_ok = nvme_rw_walled::build_walled_write_sqe(
                                        20, 1, &wall, plan.target_data_lba, plan.nlb_per_4k, tx_lo, tx_lo,
                                    ).is_some_and(|sqe| {
                                        submit_walled_io_and_wait(&c, &mut io_tail, &mut io_head, &wall, rx_lo, rx_hi, tx_lo, tx_hi, &sqe)
                                    });
                                    crate::secret::hal_explicit_zero(tx_lo as *mut u8, 4096);
                                    crate::cpu::clflush_range(tx_lo, 4096);
                                    mfence();

                                    let fl1_ok = w_data_ok && nvme_rw_walled::build_flush_sqe(21, 1).is_some_and(|sqe| {
                                        submit_walled_io_and_wait(&c, &mut io_tail, &mut io_head, &wall, rx_lo, rx_hi, tx_lo, tx_hi, &sqe)
                                    });
                                    if fl1_ok { rep.flush_count += 1; }

                                    // Step B: Encode `SB_B` (epoch=2) -> `TxOutSlab` -> Write -> Scrub -> Flush!
                                    let sb_b = nvme_rw_walled::VaultSuperblock {
                                        epoch: plan.new_epoch,
                                        active_data_slot: plan.target_data_slot,
                                        tpm_nv_counter: 2,
                                        nonce_counter: 2,
                                        root_tag: tag,
                                    };
                                    let sb_bytes = nvme_rw_walled::encode_superblock(&sb_b);
                                    crate::secret::hal_explicit_zero(ws.sb_page.as_mut_ptr(), 4096);
                                    let mut si = 0usize;
                                    while si < 56 {
                                        ws.sb_page[si] = sb_bytes[si];
                                        si += 1;
                                    }
                                    copy_volatile_to_dma(&ws.sb_page, tx_lo);
                                    let w_sb_ok = fl1_ok && nvme_rw_walled::build_walled_write_sqe(
                                        22, 1, &wall, plan.target_sb_lba, plan.nlb_per_4k, tx_lo, tx_lo,
                                    ).is_some_and(|sqe| {
                                        submit_walled_io_and_wait(&c, &mut io_tail, &mut io_head, &wall, rx_lo, rx_hi, tx_lo, tx_hi, &sqe)
                                    });
                                    crate::secret::hal_explicit_zero(tx_lo as *mut u8, 4096);
                                    crate::cpu::clflush_range(tx_lo, 4096);
                                    mfence();
                                    rep.tx_scrubbed = read_volatile(tx_lo as *const u64) == 0;

                                    let fl2_ok = w_sb_ok && nvme_rw_walled::build_flush_sqe(23, 1).is_some_and(|sqe| {
                                        submit_walled_io_and_wait(&c, &mut io_tail, &mut io_head, &wall, rx_lo, rx_hi, tx_lo, tx_hi, &sqe)
                                    });
                                    if fl2_ok { rep.flush_count += 1; }
                                    rep.cow_write_ok = fl2_ok;

                                    // Step C: Live Hardware Readback of `SB_B` + Ciphertext into `RxInSlabs` (`WO` 0x82) -> AEAD Decrypt!
                                    if fl2_ok {
                                        let rd_sb_sqe: [u32; 16] = [
                                            (24u32 << 16) | 0x02u32, 1, 0, 0, 0, 0,
                                            rx_lo as u32, (rx_lo >> 32) as u32, 0, 0,
                                            plan.target_sb_lba as u32, (plan.target_sb_lba >> 32) as u32,
                                            (plan.nlb_per_4k - 1) as u32, 0, 0, 0,
                                        ];
                                        let rd_sb_ok = submit_walled_io_and_wait(&c, &mut io_tail, &mut io_head, &wall, rx_lo, rx_hi, tx_lo, tx_hi, &rd_sb_sqe);
                                        let mut sb_chk = [0u8; 56];
                                        if rd_sb_ok {
                                            copy_volatile_from_dma(rx_lo, &mut sb_chk);
                                        }
                                        let sb_dec = nvme_rw_walled::decode_superblock_checked(&sb_chk);

                                        let rd_data_sqe: [u32; 16] = [
                                            (25u32 << 16) | 0x02u32, 1, 0, 0, 0, 0,
                                            rx_lo as u32, (rx_lo >> 32) as u32, 0, 0,
                                            plan.target_data_lba as u32, (plan.target_data_lba >> 32) as u32,
                                            (plan.nlb_per_4k - 1) as u32, 0, 0, 0,
                                        ];
                                        let rd_data_ok = rd_sb_ok && submit_walled_io_and_wait(&c, &mut io_tail, &mut io_head, &wall, rx_lo, rx_hi, tx_lo, tx_hi, &rd_data_sqe);
                                        if rd_data_ok {
                                            copy_volatile_from_dma(rx_lo, &mut ws.read_buf);
                                        }
                                        let dec_ok = rd_data_ok
                                            && matches!(sb_dec, Some(sb) if sb.epoch == 2 && sb.root_tag == tag)
                                            && aead_chacha20::aead_decrypt_in_place(&vmk, &nonce, &aad, &mut ws.read_buf, &tag)
                                            && ws.read_buf[0] == b'F'
                                            && ws.read_buf[7] == b'M'
                                            && ws.read_buf[35] == b'2';
                                        rep.readback_decrypt_ok = dec_ok;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    rep.shutdown_ok = shutdown_nvme_clean();
    set_ready(false);
    crate::secret::hal_explicit_zero(ws_ptr, ws_len);
    crate::cpu::clflush_range(ws_ptr as u64, ws_len);
    rep
}

#[inline(never)]
pub(crate) unsafe fn run_prod_nvme_rw_antibrick(hz: u64) -> ProdNvmeRwReport {
    let rep = run_prod_nvme_rw_antibrick_inner(hz);
    crate::secret::hal_scrub_stack_below();
    rep
}
