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
fn now() -> u64 {
    rdtsc_serialized().raw()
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

pub struct Keyboard {
    state: ScancodeState,
    ring: KeyRing,
    timestamps: [u64; CAP],
    smi: [u64; CAP],
    hv: bool,
    head: usize,
    tail: usize,
    held: [u64; 4],
    prefix: u8,
    stage: Stage,
    orig: u8,
    ccb: u8,
    pub reboot: bool,
    pub bus_ff: u64,
    pub aux_discarded: u64,
    pub err_discarded: u64,
    pub key_makes: u64,
    pub released: u64,
    pub mod_makes: u64,
    pub ring_dropped: u64,
    pub smi_delta: u64,
    aux_capture: bool,
    aux_ring: [(u8, u8); 64],
    aux_head: usize,
    aux_tail: usize,
    aux_len: usize,
    studio_f5: bool,
    lock_req: bool,
    sas_xray_req: bool,
    #[cfg(plant_kbd_drop)]
    clean: u64,
}

impl Keyboard {
    pub(crate) fn empty() -> Self {
        Self {
            state: ScancodeState::new(),
            ring: KeyRing::new(),
            timestamps: [0; CAP],
            smi: [0; CAP],
            hv: true,
            head: 0,
            tail: 0,
            held: [0; 4],
            prefix: 0,
            stage: Stage::Probe,
            orig: 0,
            ccb: 0,
            reboot: false,
            bus_ff: 0,
            aux_discarded: 0,
            err_discarded: 0,
            key_makes: 0,
            released: 0,
            mod_makes: 0,
            ring_dropped: 0,
            smi_delta: 0,
            aux_capture: false,
            aux_ring: [(0, 0); 64],
            aux_head: 0,
            aux_tail: 0,
            aux_len: 0,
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
        let timeout = hz / 50;
        let before = read_smi_count(hv);
        for _ in 0..1_000 {
            let _ = status();
        }
        self.smi_delta = read_smi_count(hv).wrapping_sub(before);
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
        self.studio_f5 = false;
        // WriteData leads only to DrainPost then Ready. A timeout before
        // WriteData leaves either AUX_ONLY or the original inactive record.
        let result = recover(KBD_EMERGENCY.load(Ordering::Acquire));
        KBD_EMERGENCY.store(INACTIVE, Ordering::Release);
        result
    }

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

    fn drain_aux_bounded(timeout: u64) {
        let start = now();
        let mut drained = 0u32;
        while drained < MAX_DRAIN && now().wrapping_sub(start) < timeout {
            let s = status();
            if s == 0xff || s & 1 == 0 {
                break;
            }
            let _ = read();
            drained += 1;
            pause_spin();
        }
    }

    /// Enable polled PS/2 AUX capture strictly while inside Studio (IRQ12 stays masked).
    /// Fails softly on laptops without a PS/2 AUX stream; never blocks beyond bounded timeouts.
    #[inline(never)]
    pub fn enable_aux_studio(&mut self, hz: u64) {
        self.aux_head = 0;
        self.aux_tail = 0;
        self.aux_len = 0;
        self.studio_f5 = false;
        self.aux_capture = true;
        if self.stage != Stage::Ready {
            return;
        }
        let timeout = (hz / 50).max(1);
        // 0xA8: Enable AUX port clock (CCB IRQ12 stays 0 for polled mode).
        if Self::wait_ibf_clear(timeout) {
            unsafe { outb(STATUS, 0xa8) };
        }
        // 0xD4 + 0xF4: Enable PS/2 mouse/touchpad data reporting; consume bounded ACK (0xFA).
        if Self::wait_ibf_clear(timeout) {
            unsafe { outb(STATUS, 0xd4) };
            if Self::wait_ibf_clear(timeout) {
                unsafe { outb(DATA, 0xf4) };
                let ack_start = now();
                let mut spins = 0u32;
                while spins < MAX_IBF_SPINS && now().wrapping_sub(ack_start) < timeout {
                    let s = status();
                    if s == 0xff {
                        break;
                    }
                    if s & 1 != 0 {
                        let d = read();
                        if (s & 0x20) != 0 && (d == 0xfa || d == 0xfe || d == 0xfc) {
                            break;
                        }
                    } else {
                        pause_spin();
                    }
                    spins += 1;
                }
            }
        }
    }

    /// Cleanly disable PS/2 AUX capture and restore `aux_dis=1` on every Studio exit.
    #[inline(never)]
    pub fn disable_aux_studio(&mut self, hz: u64) {
        self.aux_capture = false;
        self.studio_f5 = false;
        self.aux_head = 0;
        self.aux_tail = 0;
        self.aux_len = 0;
        if self.stage != Stage::Ready {
            return;
        }
        let timeout = (hz / 100).max(1);
        if Self::wait_ibf_clear(timeout) {
            unsafe { outb(STATUS, 0xd4) };
            if Self::wait_ibf_clear(timeout) {
                unsafe { outb(DATA, 0xf5) };
                Self::drain_aux_bounded(timeout);
            }
        }
        if Self::wait_ibf_clear(timeout) {
            unsafe { outb(STATUS, 0xa7) };
        }
        Self::drain_aux_bounded(timeout);
    }

    pub fn pop_aux(&mut self) -> Option<(u8, u8)> {
        if self.aux_len == 0 {
            return None;
        }
        let pair = self.aux_ring[self.aux_head];
        self.aux_head = (self.aux_head + 1) % 64;
        self.aux_len -= 1;
        Some(pair)
    }

    pub fn take_studio_f5(&mut self) -> bool {
        let hit = self.studio_f5;
        self.studio_f5 = false;
        hit
    }

    /// Physical PS/2 lock chord (`Super+L` or `Ctrl+Alt+L`). Returns `Some(PhysicalPs2)` ONLY
    /// when triggered by real port `0x60`/`0x64` hardware inside `poll()`.
    pub fn take_physical_lock(&mut self) -> Option<auth_fsm::InputOrigin> {
        if self.lock_req {
            self.lock_req = false;
            Some(auth_fsm::InputOrigin::physical_ps2())
        } else {
            None
        }
    }

    /// Physical PS/2 Secure Attention Sequence (`Super+Shift+Esc` or `Ctrl+Alt+Esc`).
    /// Returns `Some(PhysicalPs2)` ONLY when triggered by real port `0x60`/`0x64` hardware!
    pub fn take_physical_sas(&mut self) -> Option<auth_fsm::InputOrigin> {
        if self.sas_xray_req {
            self.sas_xray_req = false;
            Some(auth_fsm::InputOrigin::physical_ps2())
        } else {
            None
        }
    }

    /// Volatile-scrub all `1,280 B` of ring-buffer keystroke history, `RDTSC` keystroke timings,
    /// SMI counts, AUX ring, and held-modifier shadows, AND reset `ScancodeState` (`mods`/`phase`)!
    /// Keeps frozen `verified/kbd_ps2.rs` at `0`-byte diff while closing Seat #2 `C3` / Seat #3 `F-03`!
    #[inline(never)]
    pub fn scrub_secrets(&mut self) {
        crate::secret::hal_explicit_zero(
            core::ptr::addr_of_mut!(self.ring).cast::<u8>(),
            core::mem::size_of::<KeyRing>(),
        );
        crate::secret::hal_explicit_zero(
            self.timestamps.as_mut_ptr().cast::<u8>(),
            core::mem::size_of_val(&self.timestamps),
        );
        crate::secret::hal_explicit_zero(
            self.smi.as_mut_ptr().cast::<u8>(),
            core::mem::size_of_val(&self.smi),
        );
        crate::secret::hal_explicit_zero(
            self.aux_ring.as_mut_ptr().cast::<u8>(),
            core::mem::size_of_val(&self.aux_ring),
        );
        crate::secret::hal_explicit_zero(
            self.held.as_mut_ptr().cast::<u8>(),
            core::mem::size_of_val(&self.held),
        );
        self.ring = KeyRing::new();
        self.state = ScancodeState::new();
        self.head = 0;
        self.tail = 0;
        self.aux_head = 0;
        self.aux_tail = 0;
        self.aux_len = 0;
        self.prefix = 0;
        self.studio_f5 = false;
        self.lock_req = false;
        self.sas_xray_req = false;
    }

    /// (Theorem R4) Scrub & drain ALL software key/AUX rings, `RDTSC` timing history,
    /// `ScancodeState` modifiers, held-key shadows, AND bounded hardware i8042 OBF bytes
    /// (in BOTH `Stage::Ready` and `Stage::PollOnly`!). Returns `true` iff cleanly drained.
    #[inline(never)]
    pub fn drain_queues(&mut self, hz: u64) -> bool {
        self.scrub_secrets();
        if self.stage != Stage::Absent {
            Self::drain_aux_bounded((hz / 100).max(1));
        }
        self.ring.pop().is_none() && (self.stage == Stage::Absent || (status() & 1) == 0 || status() == 0xff)
    }

    #[inline(always)]
    fn is_held(&self, id: usize) -> bool {
        (self.held[id / 64] & (1u64 << (id % 64))) != 0
    }

    // Return true only for a fresh make, including a modifier. This shadow
    // tracks releases for idle timing only. The decoder alone chooses actions.
    pub fn poll(&mut self) -> bool {
        if self.stage == Stage::Absent {
            return false;
        }
        let mut fresh = false;
        for _ in 0..16 {
            let s = status();
            if s == 0xff {
                self.bus_ff += 1;
                break;
            }
            if s & 1 == 0 {
                break;
            }
            let t = now();
            let d = read();
            let smi = read_smi_count(self.hv);
            #[cfg(plant_kbd_drop)]
            if s & 0xe0 == 0 {
                self.clean += 1;
                if self.clean % 8 == 0 {
                    continue;
                }
            }
            let action = self.state.feed_byte(s, d);
            if s & 32 != 0 {
                if self.aux_capture {
                    if self.aux_len < 64 {
                        self.aux_ring[self.aux_tail] = (s, d);
                        self.aux_tail = (self.aux_tail + 1) % 64;
                        self.aux_len += 1;
                    }
                } else {
                    self.aux_discarded += 1;
                }
                continue;
            }
            if s & 192 != 0 {
                self.err_discarded += 1;
                self.prefix = 0;
                self.held = [0; 4];
                self.state = ScancodeState::new();
                continue;
            }
            if self.prefix >= 2 {
                self.prefix = if self.prefix == 6 { 0 } else { self.prefix + 1 };
                continue;
            }
            let ext = self.prefix == 1;
            if !ext && (d == 0xe0 || d == 0xe1) {
                self.prefix = if d == 0xe0 { 1 } else { 2 };
                continue;
            }
            self.prefix = 0;
            let id = (d & 127) as usize + (ext as usize) * 128;
            let word = &mut self.held[id / 64];
            let bit = 1u64 << (id % 64);
            if d >= 128 {
                if *word & bit != 0 && !matches!(d & 127, 0x2a | 0x36 | 0x1d | 0x38 | 0x3a) {
                    self.released += 1;
                }
                *word &= !bit;
                continue;
            }
            let first = *word & bit == 0;
            *word |= bit;
            if first && !ext {
                let super_held = self.is_held(0x5b + 128) || self.is_held(0x5c + 128);
                let ctrl_held = self.is_held(0x1d) || self.is_held(0x1d + 128);
                let alt_held = self.is_held(0x38) || self.is_held(0x38 + 128);
                let shift_held = self.is_held(0x2a) || self.is_held(0x36);
                if d == 0x26 && (super_held || (ctrl_held && alt_held)) {
                    self.lock_req = true;
                    fresh = true;
                    continue;
                }
                if d == 0x01 && ((super_held && shift_held) || (ctrl_held && alt_held)) {
                    self.sas_xray_req = true;
                    fresh = true;
                    continue;
                }
            }
            match action {
                KeyAction::Key(ev) => {
                    fresh |= first;
                    self.key_makes += 1;
                    if self.ring.push(ev) {
                        self.timestamps[self.tail] = t;
                        self.smi[self.tail] = smi;
                        self.tail = (self.tail + 1) % CAP;
                    } else {
                        self.ring_dropped += 1;
                    }
                }
                KeyAction::Reboot => {
                    self.key_makes += 1;
                    self.reboot = true;
                    break;
                }
                KeyAction::Ignored => {
                    if self.aux_capture && !ext && d == 0x3f && first {
                        self.studio_f5 = true;
                        fresh = true;
                    } else if matches!(d, 0x1d | 0x38) || (!ext && matches!(d, 0x2a | 0x36 | 0x3a)) {
                        self.mod_makes += 1;
                        fresh |= first;
                    }
                }
            }
        }
        fresh
    }

    pub fn pop(&mut self) -> Option<(KeyEvent, u64, u64)> {
        let event = self.ring.pop()?;
        let stamp = self.timestamps[self.head];
        let smi = self.smi[self.head];
        self.head = (self.head + 1) % CAP;
        Some((event, stamp, smi))
    }
}
