//! BSP-only i8042 adapter. The verified machines own the write sequence.
use crate::cpu::{inb, outb, pause_spin, rdtsc_serialized, read_smi_count};
use core::sync::atomic::{AtomicU64, AtomicU8, Ordering};
use kbd_ps2::{
    I8042Init, I8042Restore, IoCmd, KeyAction, KeyEvent, KeyRing, RestoreStage, ScancodeState, Stage, CAP,
    MAX_DRAIN, MAX_IBF_SPINS,
};

pub const POLL_PERIOD_US: u64 = 1_000;
const STATUS: u16 = 0x64;
const DATA: u16 = 0x60;
const AUX_RING_CAP: usize = 63; // Exact multiple of 3-byte PS/2 mouse packets

#[inline(never)]
fn now() -> u64 {
    rdtsc_serialized().raw()
}

#[inline(never)]
fn smi_now(hv: bool) -> u64 {
    read_smi_count(hv)
}

fn status() -> u8 {
    unsafe { inb(STATUS) }
}

fn read() -> u8 {
    unsafe { inb(DATA) }
}

// ReadData acknowledges the single sample passed to step.
fn issue(cmd: IoCmd) {
    match cmd {
        IoCmd::WriteCmd(c) => unsafe { outb(STATUS, c) },
        IoCmd::WriteData(v) => unsafe { outb(DATA, v) },
        IoCmd::Wait => pause_spin(),
        _ => {}
    }
}

// The fatal path cannot borrow console memory. Publish the recovery record
// before each state-changing write so even a stop in DrainPost is covered.
// The BSP is the only writer. An inactive record never touches the ports.
const INACTIVE: u8 = 0;
const AUX_ONLY: u8 = 1;
const FULL: u8 = 2;
static KBD_EMERGENCY: AtomicU8 = AtomicU8::new(INACTIVE);
static ORIGINAL: AtomicU8 = AtomicU8::new(0);
static TIMEOUT: AtomicU64 = AtomicU64::new(0);

#[inline(never)]
fn recover(kind: u8) -> &'static str {
    let mut r = match kind {
        FULL => I8042Restore::new(ORIGINAL.load(Ordering::Relaxed)),
        AUX_ONLY => I8042Restore::aux_only(),
        _ => return "skip",
    };
    let timeout = TIMEOUT.load(Ordering::Relaxed);
    let mut since = now();
    loop {
        let old = r.stage();
        let s = status();
        let cmd = r.step(s, 0, now().wrapping_sub(since) >= timeout);
        issue(cmd);
        if r.stage() != old {
            since = now();
        }
        match r.stage() {
            RestoreStage::Complete => return if kind == FULL { "ok" } else { "aux_ok" },
            RestoreStage::Timeout => return "timeout",
            _ => {}
        }
    }
}

/// Only for a non-returning BSP failure/reset path. Claim before issuing
/// commands so a nested failure or the subsequent CF9 fallback cannot retry.
pub(crate) unsafe fn emergency_restore_if_active() {
    let kind = KBD_EMERGENCY.swap(INACTIVE, Ordering::AcqRel);
    recover(kind);
}

#[repr(C)]
pub struct Keyboard {
    // Preserved hardware/config header (NOT wiped by `scrub_secrets`).
    hv: bool,
    stage: Stage,
    orig: u8,
    ccb: u8,
    aux_capture: bool,
    expect_aux_ack: bool,
    swallow_sc: u8,
    pub smi_delta: u64,
    aux_gap_ticks: u64,

    // Volatile-scrubbed secret & runtime tail: `scrub_secrets` zeroes `[ring..end_of_self]`
    // in ONE `hal_explicit_zero` + `clflush_slice` pass (zero residue, zero per-field bloat).
    ring: KeyRing,
    state: ScancodeState,
    timestamps: [u64; CAP],
    smi: [u64; CAP],
    aux_ring: [(u8, u8); AUX_RING_CAP],
    held: [u64; 4],
    head: usize,
    tail: usize,
    aux_head: usize,
    aux_tail: usize,
    aux_len: usize,
    aux_last_tsc: u64,
    prefix: u8,
    pub reboot: bool,
    pub bus_ff: u64,
    pub aux_discarded: u64,
    pub err_discarded: u64,
    pub key_makes: u64,
    pub released: u64,
    pub mod_makes: u64,
    pub ring_dropped: u64,
    studio_f5: bool,
    lock_req: bool,
    sas_xray_req: bool,
    #[cfg(plant_kbd_drop)]
    clean: u64,
}

impl Keyboard {
    pub(crate) unsafe fn init_in_place(dst: *mut Self) {
        core::ptr::write_bytes(dst.cast::<u8>(), 0, core::mem::size_of::<Self>());
        core::ptr::addr_of_mut!((*dst).hv).write(true);
        core::ptr::addr_of_mut!((*dst).stage).write(Stage::Probe);
        core::ptr::addr_of_mut!((*dst).ring).write(KeyRing::new());
        core::ptr::addr_of_mut!((*dst).state).write(ScancodeState::new());
    }

    pub(crate) fn empty() -> Self {
        Self {
            hv: true,
            stage: Stage::Probe,
            orig: 0,
            ccb: 0,
            aux_capture: false,
            expect_aux_ack: false,
            swallow_sc: 0,
            smi_delta: 0,
            aux_gap_ticks: 0,
            ring: KeyRing::new(),
            state: ScancodeState::new(),
            timestamps: [0; CAP],
            smi: [0; CAP],
            aux_ring: [(0, 0); AUX_RING_CAP],
            held: [0; 4],
            head: 0,
            tail: 0,
            aux_head: 0,
            aux_tail: 0,
            aux_len: 0,
            aux_last_tsc: 0,
            prefix: 0,
            reboot: false,
            bus_ff: 0,
            aux_discarded: 0,
            err_discarded: 0,
            key_makes: 0,
            released: 0,
            mod_makes: 0,
            ring_dropped: 0,
            studio_f5: false,
            lock_req: false,
            sas_xray_req: false,
            #[cfg(plant_kbd_drop)]
            clean: 0,
        }
    }

    pub fn start(&mut self, hz: u64, hv: bool) {
        if self.stage != Stage::Probe {
            return;
        }
        self.hv = hv;
        self.aux_gap_ticks = (hz / 4).max(1);
        let timeout = hz / 50;
        let before = smi_now(hv);
        for _ in 0..1_000 {
            let _ = status();
        }
        self.smi_delta = smi_now(hv).wrapping_sub(before);
        let mut init = I8042Init::new();
        let mut since = now();
        let (mut count, mut spins) = (0u32, 0u32);
        loop {
            let old = init.stage();
            let s = status();
            let hit = now().wrapping_sub(since) >= timeout;
            // Never consume a byte after a bound, or on a floating bus.
            let take = matches!(old, Stage::DrainPre | Stage::DrainPost | Stage::ReadCfgWait | Stage::ConfirmWait)
                && !hit
                && spins < MAX_IBF_SPINS
                && count < MAX_DRAIN
                && s != 0xff
                && s & 1 != 0;
            let d = if take { read() } else { 0 };
            let sampled = if s == 0xff && old != Stage::Probe {
                s & !1
            } else {
                s
            };
            let cmd = init.step(sampled, d, hit);
            if old == Stage::AuxOffCmd && init.aux_disabled() {
                ORIGINAL.store(init.saved(), Ordering::Relaxed);
                TIMEOUT.store(timeout, Ordering::Relaxed);
                KBD_EMERGENCY.store(AUX_ONLY, Ordering::Release);
            } else if let IoCmd::WriteData(v) = cmd {
                self.ccb = v;
                KBD_EMERGENCY.store(FULL, Ordering::Release);
            }
            issue(cmd);
            if cmd == IoCmd::Done {
                break;
            }
            if init.stage() != old {
                since = now();
                count = 0;
                spins = 0;
            } else if cmd == IoCmd::ReadData {
                count += 1;
            } else {
                spins += 1;
            }
        }
        self.stage = init.stage();
        self.orig = init.saved();
    }

    pub fn mode(&self) -> &'static str {
        match self.stage {
            Stage::Ready => "ready",
            Stage::PollOnly => "pollonly",
            _ => "absent",
        }
    }

    pub fn config(&self) -> u8 {
        self.ccb
    }

    pub fn original(&self) -> u8 {
        self.orig
    }

    pub fn restore(&mut self) -> &'static str {
        self.aux_capture = false;
        self.expect_aux_ack = false;
        self.studio_f5 = false;
        let result = recover(KBD_EMERGENCY.load(Ordering::Acquire));
        KBD_EMERGENCY.store(INACTIVE, Ordering::Release);
        result
    }

    #[inline(always)]
    fn wait_ibf_clear(timeout: u64) -> bool {
        let start = now();
        let mut spins = 0u32;
        while spins < MAX_IBF_SPINS && now().wrapping_sub(start) < timeout {
            let s = status();
            if s == 0xff {
                return false;
            }
            if s & 2 == 0 {
                return true;
            }
            pause_spin();
            spins += 1;
        }
        false
    }

    #[inline(never)]
    fn drain_obf_bounded(timeout: u64) {
        let start = now();
        let mut iter = 0u32;
        while iter < MAX_DRAIN && now().wrapping_sub(start) < timeout {
            let s = status();
            if s == 0xff || (s & 1) == 0 {
                break;
            }
            let _ = read();
            iter += 1;
        }
    }

    #[inline(never)]
    fn send_port_byte(port: u16, val: u8, timeout: u64) -> bool {
        if Self::wait_ibf_clear(timeout) {
            unsafe { outb(port, val) };
            true
        } else {
            false
        }
    }

    /// Enable or disable polled PS/2 AUX capture (Linux `i8042.c` non-eating pattern):
    ///   - Checks `stage == Ready` BEFORE enabling `aux_capture`.
    ///   - Caps IBF wait to `<= 2 ms` (`hz / 500`, down from `20 ms`).
    ///   - On enable, sets `expect_aux_ack = true` instead of synchronously reading/eating KBD bytes!
    #[inline(never)]
    pub fn set_aux_studio(&mut self, enable: bool, hz: u64) {
        self.disarm_aux_software();
        self.studio_f5 = false;
        if self.stage != Stage::Ready {
            return;
        }
        self.aux_capture = enable;
        let timeout = (hz / 500).max(1);
        if enable {
            let _ = Self::send_port_byte(STATUS, 0xa8, timeout);
            if Self::send_port_byte(STATUS, 0xd4, timeout) && Self::send_port_byte(DATA, 0xf4, timeout) {
                self.expect_aux_ack = true;
            }
        } else {
            let _ = Self::send_port_byte(STATUS, 0xd4, timeout) && Self::send_port_byte(DATA, 0xf5, timeout);
            let _ = Self::send_port_byte(STATUS, 0xa7, timeout);
        }
    }

    /// Instant RAM-only disarm of AUX capture (zero port I/O — safe BEFORE lock-barrier wipe!).
    #[inline(never)]
    pub fn disarm_aux_software(&mut self) {
        self.aux_capture = false;
        self.expect_aux_ack = false;
        self.aux_head = 0;
        self.aux_tail = 0;
        self.aux_len = 0;
        self.aux_last_tsc = 0;
    }

    #[inline(always)]
    pub fn enable_aux_studio(&mut self, hz: u64) {
        self.set_aux_studio(true, hz);
    }

    #[inline(always)]
    pub fn disable_aux_studio(&mut self, hz: u64) {
        self.set_aux_studio(false, hz);
    }

    #[inline(never)]
    pub fn pop_aux(&mut self) -> Option<(u8, u8)> {
        if self.aux_len == 0 {
            return None;
        }
        let idx = self.aux_head;
        let next = idx.wrapping_add(1);
        self.aux_head = if next >= AUX_RING_CAP { 0 } else { next };
        self.aux_len = self.aux_len.wrapping_sub(1);
        Some(self.aux_ring.get(idx).copied().unwrap_or((0xC0, 0x00)))
    }

    pub fn take_studio_f5(&mut self) -> bool {
        let hit = self.studio_f5;
        self.studio_f5 = false;
        hit
    }

    pub fn take_physical_lock(&mut self) -> Option<auth_fsm::InputOrigin> {
        if self.lock_req {
            self.lock_req = false;
            Some(auth_fsm::InputOrigin::physical_ps2())
        } else {
            None
        }
    }

    pub fn take_physical_sas(&mut self) -> Option<auth_fsm::InputOrigin> {
        if self.sas_xray_req {
            self.sas_xray_req = false;
            Some(auth_fsm::InputOrigin::physical_ps2())
        } else {
            None
        }
    }

    #[inline(never)]
    fn reset_decoder_state(&mut self) {
        self.prefix = 0;
        self.held = [0; 4];
        self.state = ScancodeState::new();
        self.swallow_sc = 0;
    }

    /// Volatile-scrub the entire secret/runtime tail `[ring..end_of_self]` in ONE `hal_explicit_zero`
    /// call + `clflush_slice` (clears `ring`, `timestamps`, `smi`, `aux_ring`, `held`, `reboot`, and
    /// all counters with zero residue while preserving `hv`/`stage`/`orig`/`ccb`/`swallow_sc`).
    #[inline(never)]
    pub fn scrub_secrets(&mut self) {
        let base = core::ptr::addr_of_mut!(self.ring).cast::<u8>();
        let self_base = (self as *mut Self).cast::<u8>();
        let off = (base as usize).saturating_sub(self_base as usize);
        let len = core::mem::size_of::<Self>().saturating_sub(off);
        crate::secret::hal_explicit_zero(base, len);
        self.ring = KeyRing::new();
        self.state = ScancodeState::new();
        unsafe {
            crate::cpu::clflush_slice(core::slice::from_raw_parts(
                self as *const Self as *const u8,
                core::mem::size_of::<Self>(),
            ));
        }
    }

    #[inline(never)]
    pub fn drain_queues(&mut self, hz: u64) -> bool {
        self.scrub_secrets();
        if self.stage != Stage::Absent {
            Self::drain_obf_bounded((hz / 250).max(1));
        }
        self.stage == Stage::Absent || (status() & 1) == 0 || status() == 0xff
    }

    /// Phase 18B Zero-Leak In-HAL Locked Password Sink:
    /// Feeds PS/2 hardware bytes directly into `SecretLease` without writing `timestamps[]`, `smi[]`,
    /// `KeyRing`, or keystroke counters, and without returning ANY plaintext key byte across HAL!
    /// Returns `(lock_req, reboot_req, sas_req, outcome)`:
    ///   `0` = NoKey, `1` = ByteAccepted, `2` = BytePopped, `3` = Cleared, `4` = SubmitFresh
    #[inline(always)]
    pub fn poll_locked_into_lease(
        &mut self,
        lease: &mut crate::secret::SecretLease,
        accept_pass_keys: bool,
    ) -> (bool, bool, bool, u8) {
        self.poll_inner(Some((lease, accept_pass_keys)))
    }

    // Return true only for a fresh make, including a modifier. This shadow
    // tracks releases for idle timing only. The decoder alone chooses actions.
    #[inline(always)]
    pub fn poll(&mut self) -> bool {
        self.poll_inner(None).0
    }

    /// Unified bounded PS/2 poll engine (`<= 16` bytes/call).
    /// When `locked` is `Some((lease, accept_pass_keys))`, NEVER touches `timestamps[]`, `smi[]`,
    /// `ring`, `aux_ring`, or counters; feeds passphrase bytes strictly inside `SecretLease` and
    /// scrubs the stack below before returning `(lock_req, reboot_req, sas_req, outcome)`.
    /// When `locked` is `None`, runs the unlocked session poll and returns `(fresh, false, false, 0)`.
    #[inline(never)]
    fn poll_inner(
        &mut self,
        mut locked: Option<(&mut crate::secret::SecretLease, bool)>,
    ) -> (bool, bool, bool, u8) {
        if self.stage == Stage::Absent {
            return (false, false, false, 0);
        }
        let is_locked = locked.is_some();
        let mut fresh = false;
        let mut iter = 0u32;
        while iter < 16 {
            iter = iter.wrapping_add(1);
            let s = status();
            if s == 0xff {
                if !is_locked {
                    self.bus_ff = self.bus_ff.wrapping_add(1);
                }
                self.reset_decoder_state();
                break;
            }
            if (s & 1) == 0 {
                break;
            }
            let t = if !is_locked { now() } else { 0 };
            let d = read();
            let smi = if !is_locked { smi_now(self.hv) } else { 0 };
            #[cfg(plant_kbd_drop)]
            if !is_locked && (s & 0xe0 == 0) {
                self.clean = self.clean.wrapping_add(1);
                if (self.clean & 7) == 0 {
                    continue;
                }
            }
            if (s & 32) != 0 {
                if self.expect_aux_ack && (d == 0xfa || d == 0xfe || d == 0xfc) {
                    self.expect_aux_ack = false;
                    continue;
                }
                if !is_locked {
                    if self.aux_capture {
                        // Linux `psmouse-base.c:375-383`: stamp inter-byte gap in unused status bit `0x02`.
                        let gap = self.aux_last_tsc != 0
                            && self.aux_gap_ticks != 0
                            && t.wrapping_sub(self.aux_last_tsc) >= self.aux_gap_ticks;
                        self.aux_last_tsc = t;
                        let st_tagged = if gap { s | 0x02 } else { s & !0x02 };
                        if self.aux_len < AUX_RING_CAP {
                            let idx = self.aux_tail;
                            if let Some(slot) = self.aux_ring.get_mut(idx) {
                                *slot = (st_tagged, d);
                            }
                            let next = idx.wrapping_add(1);
                            self.aux_tail = if next >= AUX_RING_CAP { 0 } else { next };
                            self.aux_len = self.aux_len.wrapping_add(1);
                        } else {
                            // Overflow resync sentinel: flush ring and enqueue `(0xC0, 0x00)` -> zero phantom clicks!
                            self.aux_head = 0;
                            self.aux_tail = 1;
                            self.aux_len = 1;
                            self.aux_ring[0] = (0xC0, 0x00);
                        }
                    } else {
                        self.aux_discarded = self.aux_discarded.wrapping_add(1);
                    }
                }
                continue;
            }
            if (s & 192) != 0 {
                if !is_locked {
                    self.err_discarded = self.err_discarded.wrapping_add(1);
                }
                self.reset_decoder_state();
                continue;
            }
            if self.prefix >= 2 {
                let _ = self.state.feed_byte(s, d);
                self.prefix = if self.prefix == 6 { 0 } else { self.prefix.wrapping_add(1) };
                continue;
            }
            let ext = self.prefix == 1;
            if !ext && (d == 0xe0 || d == 0xe1) {
                let _ = self.state.feed_byte(s, d);
                self.prefix = if d == 0xe0 { 1 } else { 2 };
                continue;
            }
            self.prefix = 0;
            let lshift_held = (self.held[0] & (1u64 << 0x2Au64)) != 0;
            if hw_seal_v2::ps2_is_unsolicited_reset_pure(d, ext, lshift_held) {
                self.reset_decoder_state();
                continue;
            }
            if !ext && self.swallow_sc != 0 {
                if d == self.swallow_sc {
                    continue;
                }
                if d == (self.swallow_sc | 0x80) || d < 128 {
                    self.swallow_sc = 0;
                }
            }
            let action = self.state.feed_byte(s, d);
            let flags = hw_seal_v2::kbd_held_chord_step_pure(&mut self.held, ext, d);
            if (flags & hw_seal_v2::KBD_STEP_LOCK_CHORD) != 0 {
                self.swallow_sc = 0x26;
                if is_locked {
                    return (true, false, false, 0);
                }
                self.lock_req = true;
                return (true, false, false, 0);
            }
            if (flags & hw_seal_v2::KBD_STEP_SAS_CHORD) != 0 {
                if is_locked {
                    return (false, false, true, 0);
                }
                self.sas_xray_req = true;
                return (true, false, false, 0);
            }
            if let Some((ref mut lease, accept_pass_keys)) = locked {
                match action {
                    KeyAction::Reboot => return (false, true, false, 0),
                    KeyAction::Key(ev) if accept_pass_keys => {
                        let first = (flags & hw_seal_v2::KBD_STEP_FRESH) != 0;
                        let act = hw_seal_v2::classify_locked_key_pure(ev.mods, ev.ascii, first);
                        let out = if act == hw_seal_v2::LOCKED_KEY_PRINTABLE {
                            if lease.push_byte(ev.ascii) { 1u8 } else { 0u8 }
                        } else if act == hw_seal_v2::LOCKED_KEY_BACKSPACE {
                            if lease.pop_byte() { 2u8 } else { 0u8 }
                        } else if act == hw_seal_v2::LOCKED_KEY_CLEAR {
                            lease.scrub_now();
                            3u8
                        } else if act == hw_seal_v2::LOCKED_KEY_SUBMIT_FRESH {
                            self.swallow_sc = 0x1C;
                            4u8
                        } else {
                            0u8
                        };
                        if out != 0 {
                            crate::secret::hal_scrub_stack_below();
                            return (false, false, false, out);
                        }
                    }
                    _ => {}
                }
                continue;
            }
            if (flags & hw_seal_v2::KBD_STEP_IS_BREAK) != 0 {
                if (flags & hw_seal_v2::KBD_STEP_RELEASE_NONMOD) != 0 {
                    self.released = self.released.wrapping_add(1);
                }
                continue;
            }
            let first = (flags & hw_seal_v2::KBD_STEP_FRESH) != 0;
            match action {
                KeyAction::Key(ev) => {
                    fresh |= first;
                    self.key_makes = self.key_makes.wrapping_add(1);
                    if self.ring.push(ev) {
                        let slot = self.tail & (CAP - 1);
                        self.timestamps[slot] = t;
                        self.smi[slot] = smi;
                        self.tail = (slot.wrapping_add(1)) & (CAP - 1);
                    } else {
                        self.ring_dropped = self.ring_dropped.wrapping_add(1);
                    }
                }
                KeyAction::Reboot => {
                    self.key_makes = self.key_makes.wrapping_add(1);
                    self.reboot = true;
                    break;
                }
                KeyAction::Ignored => {
                    if self.aux_capture && (flags & hw_seal_v2::KBD_STEP_STUDIO_F5) != 0 {
                        self.studio_f5 = true;
                        fresh = true;
                    } else if (flags & hw_seal_v2::KBD_STEP_MOD_MAKE) != 0 {
                        self.mod_makes = self.mod_makes.wrapping_add(1);
                        fresh |= first;
                    }
                }
            }
        }
        (if is_locked { false } else { fresh }, false, false, 0)
    }

    #[inline(never)]
    pub fn pop(&mut self) -> Option<(KeyEvent, u64, u64)> {
        let event = self.ring.pop()?;
        let idx = self.head & (CAP - 1);
        let stamp = self.timestamps[idx];
        let smi = self.smi[idx];
        unsafe {
            core::ptr::write_volatile(&mut self.timestamps[idx], 0);
            core::ptr::write_volatile(&mut self.smi[idx], 0);
        }
        self.head = (idx.wrapping_add(1)) & (CAP - 1);
        Some((event, stamp, smi))
    }
}
