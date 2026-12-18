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

#[inline(never)]
unsafe fn mmio(bar: u64, stride: u8, off: u64, value: u64) -> Option<()> {
    if !is_allowed_mmio_write_offset(off, stride) {
        return None;
    }
    if off == 0x28 || off == 0x30 {
        write_volatile(bar.wrapping_add(off) as *mut u64, value);
    } else {
        if value > u32::MAX as u64 {
            return None;
        }
        write_volatile(bar.wrapping_add(off) as *mut u32, value as u32);
    }
    Some(())
}
unsafe fn reg(bar: u64, off: u64) -> u32 {
    read_volatile(bar.wrapping_add(off) as *const u32)
}
fn ticks(ms: u64) -> u64 {
    (HZ.load(SeqCst) / 1000).saturating_mul(ms)
}
#[inline(never)]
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
#[inline(never)]
fn arm(bar: u64, hz: u64) {
    BAR.store(bar, SeqCst);
    HZ.store(if hz == 0 { 5_000_000_000 } else { hz }, SeqCst);
    STOP_MS.store(hw_seal_v2::nvme_shutdown_timeout_ms_pure(0), SeqCst);
}
#[inline(never)]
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
    let to = ((reg(d.bar, 0) >> 24) as u64).max(1).wrapping_mul(500);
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
static SQE_WORDS_LEN: usize = 16;

#[inline(never)]
unsafe fn write_and_verify_sqe(slot: *mut u32, cmd: &[u32; 16], out: &mut [u32; 16]) -> bool {
    let n = read_volatile(core::ptr::addr_of!(SQE_WORDS_LEN));
    let mut i = 0usize;
    while i < n {
        write_volatile(slot.add(i), *cmd.as_ptr().add(i));
        i = core::hint::black_box(i.wrapping_add(1));
    }
    mfence();
    let mut k = 0usize;
    while k < n {
        let v = read_volatile(slot.add(k));
        *out.as_mut_ptr().add(k) = v;
        if v != *cmd.as_ptr().add(k) {
            return false;
        }
        k = core::hint::black_box(k.wrapping_add(1));
    }
    true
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
        let db = hw_seal_v2::nvme_doorbell_off_pure(qid, false, self.stride)?;
        let sq = self.queue.base + 8192 * qid as u64;
        let slot = (sq.wrapping_add((old_tail as u64) << 6)) as *mut u32;
        let mut w = [0u32; 16];
        if !write_and_verify_sqe(slot, cmd, &mut w) {
            return None;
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
        let db = hw_seal_v2::nvme_doorbell_off_pure(qid, true, self.stride)?;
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

    #[inline(never)]
    unsafe fn admin_cmd(&mut self, kind: AdminCommand) -> Option<()> {
        let cmd = AdminSqe::new(0, kind, self.queue)?;
        let slot = self.admin.submit_admin(&cmd)?;
        let new_tail = self.admin.tail();
        if !audit_advance(slot, new_tail) {
            return None;
        }
        let sq_db = hw_seal_v2::nvme_doorbell_off_pure(0, false, self.stride)?;
        let cq_db = hw_seal_v2::nvme_doorbell_off_pure(0, true, self.stride)?;
        let sq_slot = (self.queue.base.wrapping_add((slot as u64) << 6)) as *mut u32;
        let mut w_slot = core::mem::MaybeUninit::<[u32; 16]>::uninit();
        let w = &mut *w_slot.as_mut_ptr();
        crate::memset(w.as_mut_ptr() as *mut u8, 0, 64);
        if !write_and_verify_sqe(sq_slot, cmd.words(), w)
            || !audit_admin_sqe(w, self.queue, self.queue.base.wrapping_add(81920))
        {
            return None;
        }
        mfence();
        mmio(self.bar, self.stride, sq_db, new_tail as u64)?;
        let head = self.admin.head();
        let cq = (self.queue.base.wrapping_add(4096).wrapping_add((head as u64) << 4)) as *const u32;
        let start = rdtsc();
        let budget = ticks(5000);
        loop {
            let dw3 = read_volatile(cq.add(3));
            core::sync::atomic::compiler_fence(SeqCst);
            let dw0 = read_volatile(cq);
            let dw2 = read_volatile(cq.add(2));
            match self.admin.complete(dw0, dw2, dw3) {
                CqeStep::Empty => {
                    if rdtsc().wrapping_sub(start) >= budget {
                        return None;
                    }
                    cpu_pause();
                }
                CqeStep::ProtocolFault => return None,
                CqeStep::Complete { status, .. } => {
                    mmio(self.bar, self.stride, cq_db, self.admin.head() as u64)?;
                    return if status == 0 { Some(()) } else { None };
                }
            }
        }
    }

    #[inline(never)]
    unsafe fn snapshot(&self, len: usize) -> *const u8 {
        // DMA storage is never borrowed as a Rust slice.
        let p = core::ptr::addr_of_mut!(IDENTIFY) as *mut u8;
        let dst = core::slice::from_raw_parts_mut(p, len.min(4096));
        copy_volatile_from_dma(self.queue.base.wrapping_add(81920), dst);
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
unsafe fn nvme_init_ro_into(
    dev: Device,
    base: u64,
    n: usize,
    hz: u64,
    m: &mut MediaReport,
    out: *mut Controller,
) -> bool {
    let bar = dev.bar;
    let Some((stride, timeout_ms)) = hw_seal_v2::nvme_cap_parse_pure(read_volatile(bar as *const u64)) else {
        return false;
    };
    let Some(io) = IoRing::new(n as u16) else {
        return false;
    };
    core::ptr::write(
        out,
        Controller {
            bar,
            stride,
            queue: PhysRange { base, len: CHUNK },
            chunks: n as u16,
            admin: AdminRing::new(),
            io,
            bytes: 0,
            nsze: 0,
            pages: 0,
        },
    );
    let c = &mut *out;
    arm(bar, hz);
    let cc = reg(bar, CC);
    if cc & 1 != 0 {
        if cc == u32::MAX || reg(bar, CSTS) & 12 != 8 {
            return false;
        }
        if mmio(bar, stride, CC, (cc & !0xc001) as u64).is_none() {
            return false;
        }
    }
    if !poll(bar, 1, 0, timeout_ms) || reg(bar, CC) & 1 != 0 {
        return false;
    }
    mfence();
    if mmio(bar, stride, 0x24, 0x003f003f).is_none()
        || mmio(bar, stride, 0x28, base).is_none()
        || mmio(bar, stride, 0x30, base.wrapping_add(4096)).is_none()
    {
        return false;
    }
    NVME_LIVE.store(true, SeqCst);
    if mmio(bar, stride, CC, 0x00460001).is_none() || !poll(bar, 3, 1, timeout_ms) {
        return false;
    }
    #[cfg(plant_nvme_fatal)]
    if read_volatile(core::ptr::addr_of!(crate::cpu::IS_HYPERVISOR_GLOBAL)) {
        crate::cpu::fatal_halt("FATAL: planted live NVMe\n");
    }
    if c.admin_cmd(AdminCommand::IdentifyController).is_none() {
        return false;
    }
    let ctrl = c.snapshot(4096);
    let mdts = *ctrl.add(77);
    let rtd3e = core::ptr::read_unaligned(ctrl.add(88) as *const u32);
    STOP_MS.store(hw_seal_v2::nvme_shutdown_timeout_ms_pure(rtd3e), SeqCst);
    c.pages = hw_seal_v2::nvme_max_pages_pure(mdts);
    if c.admin_cmd(AdminCommand::IdentifyNamespace).is_none() {
        return false;
    }
    let ns = c.snapshot(4096);
    let flbas = *ns.add(26);
    let fmt = ns.add(128usize.wrapping_add(((flbas & 15) as usize) << 2));
    let Some(lba_bytes) = hw_seal_v2::nvme_lba_bytes_pure(
        flbas, *ns.add(25), *ns.add(29),
        core::ptr::read_unaligned(fmt as *const u16),
        *fmt.add(2),
    ) else {
        return false;
    };
    c.bytes = lba_bytes;
    c.nsze = core::ptr::read_unaligned(ns as *const u64);
    if c.bytes == 0 || c.nsze.saturating_mul(c.bytes as u64) < 4096 {
        return false;
    }
    if c.admin_cmd(AdminCommand::SmartHealth).is_none() {
        return false;
    }
    let smart = c.snapshot(512);
    m.bdf = ((dev.id.bus() as u16) << 8) | dev.id.devfn() as u16;
    m.lba = c.bytes;
    m.mdts_kib = (c.pages as u32) << 2;
    m.unsafe_shdn = core::ptr::read_unaligned(smart.add(144) as *const u64);
    m.pwr_cyc = core::ptr::read_unaligned(smart.add(112) as *const u64);
    m.identified = true;
    crate::types::log_kv("NVME_IDENTIFY: nsze=", c.nsze);
    crate::types::log_kv(" lba_bytes=", c.bytes as u64);
    crate::types::log_kv(" mdts=", mdts as u64);
    crate::types::log_kv(" rtd3e_us=", rtd3e as u64);
    crate::types::log_kv(" unsafe_shdn=", m.unsafe_shdn);
    crate::types::log_kv(" pwr_cyc=", m.pwr_cyc);
    log_str("\n");
    c.admin_cmd(AdminCommand::CreateIoCq).is_some()
        && c.admin_cmd(AdminCommand::CreateIoSq).is_some()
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
    let (base, n_st) = crate::types::nvme_layout();
    let mut c_slot = core::mem::MaybeUninit::<Controller>::uninit();
    if !nvme_init_ro_into(d, base, n_st, hz, m, c_slot.as_mut_ptr()) {
        return None;
    }
    let mut c = c_slot.assume_init();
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
// Phase 4: Thin Audited PCIe NVMe Session Primitives for Safe `kernel_prod_core`
//          (Zero test orchestration inside `unsafe` HAL; double-locked Read-Only
//           on bare-metal `!is_hypervisor` + mandatory clean `SHST=2` shutdown!)
// ===========================================================================

pub struct ProdNvmeSession {
    c: Controller,
    io_tail: u16,
    io_head: u16,
    io_phase: bool,
    bound_nsid: u32,
    bound_wall: Option<(u64, u64, u32)>,
    rx_lo: u64,
    rx_hi: u64,
    tx_lo: u64,
    tx_hi: u64,
    unsafe_shdn: u64,
    allow_write: bool,
}

impl ProdNvmeSession {
    /// Binds one GPT-verified `LbaWall` to this NVMe session and namespace (`nsid = 1`).
    /// Prevents any subsequent caller from swapping an unrelated wall or targeting another namespace.
    #[inline(never)]
    pub fn bind_verified_wall(&mut self, wall: &lba_wall::LbaWall) -> bool {
        if wall.sector_bytes() != self.c.bytes
            || wall.last_lba() >= self.c.nsze
            || wall.first_lba() > wall.last_lba()
        {
            return false;
        }
        let bounds = (wall.first_lba(), wall.last_lba(), wall.sector_bytes());
        if let Some(prev) = self.bound_wall {
            return prev == bounds;
        }
        self.bound_wall = Some(bounds);
        true
    }
    pub fn nsze(&self) -> u64 {
        self.c.nsze
    }
    pub fn lba_bytes(&self) -> u32 {
        self.c.bytes
    }
    pub fn unsafe_shdn(&self) -> u64 {
        self.unsafe_shdn
    }
    pub fn allow_write(&self) -> bool {
        self.allow_write
    }
    pub fn dma_bounds(&self) -> (u64, u64, u64, u64) {
        (self.rx_lo, self.rx_hi, self.tx_lo, self.tx_hi)
    }

    /// Strictly read-only hardware NVMe DMA read into `RxInSlabs` (`WO 0x82`) -> copies into `dst`.
    #[inline(never)]
    pub fn read_bytes(&mut self, byte_off: u64, dst: &mut [u8]) -> bool {
        let Some((lba, blocks, pages)) = hw_seal_v2::nvme_read_plan_pure(
            byte_off, dst.len(), self.c.bytes, self.c.nsze, self.c.pages,
        ) else {
            return false;
        };
        let prp2 = if pages == 1 {
            0u64
        } else if pages == 2 {
            self.rx_lo.wrapping_add(4096)
        } else {
            let list = self.c.list(0);
            unsafe {
                let lim = pages.wrapping_sub(1);
                let mut j = 0u16;
                while j < lim {
                    write_volatile(
                        (list.wrapping_add((j as u64) << 3)) as *mut u64,
                        self.rx_lo.wrapping_add(((j as u64).wrapping_add(1)) << 12),
                    );
                    j = j.wrapping_add(1);
                }
            }
            list
        };
        let cmd: [u32; 16] = [
            0x02u32, 1u32, 0, 0, 0, 0,
            self.rx_lo as u32, (self.rx_lo >> 32) as u32,
            prp2 as u32, (prp2 >> 32) as u32,
            lba as u32, (lba >> 32) as u32,
            blocks.wrapping_sub(1), 0, 0, 0,
        ];
        let ok = unsafe {
            submit_io_sqe_and_wait_raw(
                &self.c,
                &mut self.io_tail,
                &mut self.io_head,
                &mut self.io_phase,
                &cmd,
            )
        };
        if ok {
            unsafe {
                copy_volatile_from_dma(self.rx_lo, dst);
            }
        }
        ok
    }

    /// Stages a single 4 KiB ciphertext/superblock page into `TxOutSlab` (`RO 0x81`).
    /// Hard-refused (`false`) whenever `!allow_write` (bare-metal `Boot A`!).
    #[inline(never)]
    pub fn stage_tx_4k(&self, src: &[u8; 4096]) -> bool {
        if !self.allow_write {
            return false;
        }
        unsafe {
            copy_volatile_to_dma(src, self.tx_lo);
        }
        true
    }

    /// Explicitly zeroes + CLFLUSHes the 4 KiB `TxOutSlab` window and verifies zero readback.
    #[inline(never)]
    pub fn scrub_tx_4k(&self) -> bool {
        if !self.allow_write {
            return true;
        }
        unsafe {
            crate::secret::hal_explicit_zero(self.tx_lo as *mut u8, 4096);
            crate::cpu::clflush_range(self.tx_lo, 4096);
            mfence();
            read_volatile(self.tx_lo as *const u64) == 0
        }
    }

    /// Copies the latest `RxInSlabs` readback into `dst` (bounded to `<= 4096 B`).
    #[inline(never)]
    pub fn read_rx_bytes(&self, dst: &mut [u8]) -> bool {
        if dst.is_empty() || dst.len() > 4096 {
            return false;
        }
        unsafe {
            copy_volatile_from_dma(self.rx_lo, dst);
        }
        true
    }

    /// Submits one Verus-audited (`audit_walled_io_sqe`) I/O command and waits for CQE.
    /// Hard-refuses ANY non-Read opcode (`opc != 0x02`) when `!allow_write` (bare-metal `Boot A`),
    /// enforces `nsid == bound_nsid`, and requires `wall` to match the session's bound `LbaWall`!
    #[inline(never)]
    pub fn submit_walled_io(&mut self, wall: &lba_wall::LbaWall, cmd: &[u32; 16]) -> bool {
        let opc = cmd[0] & 0xFF;
        if !self.allow_write && opc != 0x02 {
            return false;
        }
        if cmd[1] != self.bound_nsid {
            return false;
        }
        let Some((bfirst, blast, bsec)) = self.bound_wall else {
            return false;
        };
        if wall.first_lba() != bfirst
            || wall.last_lba() != blast
            || wall.sector_bytes() != bsec
        {
            return false;
        }
        if !nvme_rw_walled::audit_walled_io_sqe(cmd, wall, self.rx_lo, self.rx_hi, self.tx_lo, self.tx_hi) {
            return false;
        }
        unsafe {
            submit_io_sqe_and_wait_raw(
                &self.c,
                &mut self.io_tail,
                &mut self.io_head,
                &mut self.io_phase,
                cmd,
            )
        }
    }
}

#[inline(never)]
unsafe fn submit_io_sqe_and_wait_raw(
    c: &Controller,
    io_tail: &mut u16,
    io_head: &mut u16,
    io_phase: &mut bool,
    cmd: &[u32; 16],
) -> bool {
    let old_tail = *io_tail;
    let new_tail = old_tail.wrapping_add(1) & 63;
    let Some(sq_db) = hw_seal_v2::nvme_doorbell_off_pure(1, false, c.stride) else {
        return false;
    };
    let Some(cq_db) = hw_seal_v2::nvme_doorbell_off_pure(1, true, c.stride) else {
        return false;
    };
    let sq_slot = (c.queue.base.wrapping_add(8192).wrapping_add((old_tail as u64) << 6)) as *mut u32;
    let mut rb_slot = core::mem::MaybeUninit::<[u32; 16]>::uninit();
    let readback = &mut *rb_slot.as_mut_ptr();
    crate::memset(readback.as_mut_ptr() as *mut u8, 0, 64);
    if !write_and_verify_sqe(sq_slot, cmd, readback) {
        return false;
    }
    mfence();
    if mmio(c.bar, c.stride, sq_db, new_tail as u64).is_none() {
        return false;
    }
    *io_tail = new_tail;
    let expected_cid: u32 = (cmd[0] >> 16) & 0xFFFF;
    let head = *io_head;
    let want_phase: u32 = if *io_phase { 1 } else { 0 };
    let cq_entry = (c.queue.base.wrapping_add(4096 + 8192).wrapping_add((head as u64) << 4)) as *const u32;
    let start = rdtsc();
    let budget = ticks(5000);
    loop {
        let dw3 = read_volatile(cq_entry.add(3));
        core::sync::atomic::compiler_fence(SeqCst);
        if ((dw3 >> 16) & 1) == want_phase {
            let got_cid = dw3 & 0xFFFF;
            let status = (dw3 >> 17) & 0x7FFF;
            let next_head = head.wrapping_add(1) & 63;
            *io_head = next_head;
            if next_head == 0 {
                *io_phase = !*io_phase;
            }
            if mmio(c.bar, c.stride, cq_db, next_head as u64).is_none() {
                return false;
            }
            return status == 0 && got_cid == expected_cid;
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
    let out = dst.as_mut_ptr();
    let n = dst.len();
    let mut i = 0usize;
    while i < n {
        *out.add(i) = read_volatile(src.add(i));
        i = core::hint::black_box(i.wrapping_add(1));
    }
}

#[inline(never)]
unsafe fn copy_volatile_to_dma(src: &[u8], dst_pa: u64) {
    let dst = dst_pa as *mut u8;
    let inp = src.as_ptr();
    let n = src.len();
    let mut i = 0usize;
    while i < n {
        write_volatile(dst.add(i), *inp.add(i));
        i = core::hint::black_box(i.wrapping_add(1));
    }
    mfence();
}

static mut PROD_NVME_SESS: core::mem::MaybeUninit<ProdNvmeSession> =
    core::mem::MaybeUninit::uninit();
static mut PROD_NVME_ACTIVE: bool = false;

/// Non-generic session prologue for `with_prod_nvme_session` (in-place init, zero stack copies!).
/// Returns `0` if absent, `1` if `nvme_init_ro_into` failed (caller still runs `end_prod_nvme_session()`),
/// or `2` when `PROD_NVME_SESS` is populated and ready.
#[inline(never)]
unsafe fn begin_prod_nvme_session(hz: u64, allow_write: bool) -> u8 {
    let Some(dev) = DEVICE.with_outlined(|d| *d) else {
        return 0;
    };
    if !is_ready() {
        return 0;
    }
    let (base, n) = crate::types::nvme_layout_outlined();
    if n < 2 {
        return 0;
    }
    let rx_lo = base.wrapping_add(CHUNK);
    let rx_hi = base.wrapping_add((n as u64) << 21);
    let tx_lo = rx_hi;
    let tx_hi = tx_lo.wrapping_add(CHUNK);

    crate::secret::hal_explicit_zero(base as *mut u8, 16_384);
    mfence();

    let mut m_slot = core::mem::MaybeUninit::<MediaReport>::uninit();
    crate::memset(m_slot.as_mut_ptr() as *mut u8, 0, core::mem::size_of::<MediaReport>());
    let m = &mut *m_slot.as_mut_ptr();
    let sess_ptr = (*core::ptr::addr_of_mut!(PROD_NVME_SESS)).as_mut_ptr();
    let c_ptr = core::ptr::addr_of_mut!((*sess_ptr).c);
    if nvme_init_ro_into(dev, base, n, hz, m, c_ptr) {
        let io_tail = (*c_ptr).io.tail();
        let io_head = (*c_ptr).io.head();
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).io_tail), io_tail);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).io_head), io_head);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).io_phase), true);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).bound_nsid), 1);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).bound_wall), None);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).rx_lo), rx_lo);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).rx_hi), rx_hi);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).tx_lo), tx_lo);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).tx_hi), tx_hi);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).unsafe_shdn), m.unsafe_shdn);
        core::ptr::write(core::ptr::addr_of_mut!((*sess_ptr).allow_write), allow_write);
        *core::ptr::addr_of_mut!(PROD_NVME_ACTIVE) = true;
        2
    } else {
        1
    }
}

/// Non-generic session epilogue: unconditionally executes clean `SHST=2` shutdown + stack scrub.
#[inline(never)]
unsafe fn end_prod_nvme_session() -> bool {
    *core::ptr::addr_of_mut!(PROD_NVME_ACTIVE) = false;
    let shdn_ok = shutdown_nvme_clean();
    if !shdn_ok {
        set_ready(false);
    }
    crate::secret::hal_scrub_stack_below();
    shdn_ok
}

/// Runs a scoped hardware PCIe NVMe session (Identify + SMART + caller closure) and
/// **unconditionally** executes clean `SHST=2` shutdown + `set_ready(false)` + stack scrub on exit!
#[inline(always)]
pub(crate) unsafe fn with_prod_nvme_session<R>(
    hz: u64,
    allow_write: bool,
    f: impl FnOnce(&mut ProdNvmeSession) -> R,
) -> Option<(Option<R>, bool)> {
    let st = begin_prod_nvme_session(hz, allow_write);
    if st == 0 {
        return None;
    }
    let out = if st == 2 && *core::ptr::addr_of!(PROD_NVME_ACTIVE) {
        let sess = (*core::ptr::addr_of_mut!(PROD_NVME_SESS)).assume_init_mut();
        Some(f(sess))
    } else {
        None
    };
    let shdn_ok = end_prod_nvme_session();
    Some((out, shdn_ok))
}
