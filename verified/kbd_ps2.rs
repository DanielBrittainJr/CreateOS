#![no_std]
use vstd::prelude::*;

verus! {
// Set 1, US layout. A key carries the raw make code, including for navigation.
// The extended flag distinguishes the E0 cluster from the numeric keypad.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct KeyEvent {
    pub code: u8,
    pub ascii: u8,
    pub mods: u8,
    pub extended: bool,
}
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum KeyAction { Ignored, Key(KeyEvent), Reboot }

pub const HOME: u8 = 0x47;
pub const UP: u8 = 0x48;
pub const PAGE_UP: u8 = 0x49;
pub const LEFT: u8 = 0x4b;
pub const RIGHT: u8 = 0x4d;
pub const END: u8 = 0x4f;
pub const DOWN: u8 = 0x50;
pub const PAGE_DOWN: u8 = 0x51;
pub const INSERT: u8 = 0x52;
pub const DELETE: u8 = 0x53;

// Backspace, Tab, CR, Esc are 8, 9, 13, 27. Zero means no ASCII character.
pub const PLAIN: [u8; 128] = [
      0,  27,  49,  50,  51,  52,  53,  54,  55,  56,  57,  48,  45,  61,   8,   9,
    113, 119, 101, 114, 116, 121, 117, 105, 111, 112,  91,  93,  13,   0,  97, 115,
    100, 102, 103, 104, 106, 107, 108,  59,  39,  96,   0,  92, 122, 120,  99, 118,
     98, 110, 109,  44,  46,  47,   0,  42,   0,  32,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,  45,   0,   0,   0,  43,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
];
pub const SHIFTED: [u8; 128] = [
      0,  27,  33,  64,  35,  36,  37,  94,  38,  42,  40,  41,  95,  43,   8,   9,
     81,  87,  69,  82,  84,  89,  85,  73,  79,  80, 123, 125,  13,   0,  65,  83,
     68,  70,  71,  72,  74,  75,  76,  58,  34, 126,   0, 124,  90,  88,  67,  86,
     66,  78,  77,  60,  62,  63,   0,  42,   0,  32,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,  45,   0,   0,   0,  43,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
];
pub open spec fn glyph(d: u8, ext: bool, m: u8) -> u8 {
    if ext { if d == 0x1c { 13 } else if d == 0x35 { 47 } else { 0 } }
    else if d >= 128 { 0 }
    else {
        let a = PLAIN@[d as int];
        if ((m & 3) != 0) != ((m & 64) != 0 && 97 <= a <= 122) { SHIFTED@[d as int] } else { a }
    }
}
fn ascii(d: u8, ext: bool, m: u8) -> (a: u8)
    ensures a == glyph(d,ext,m),
{
    if ext { return if d == 0x1c { 13 } else if d == 0x35 { 47 } else { 0 }; }
    if d >= 128 { return 0; }
    let a = PLAIN[d as usize];
    let upper = (m & 64) != 0 && 97 <= a && a <= 122;
    if ((m & 3) != 0) != upper { SHIFTED[d as usize] } else { a }
}

// Bits 0..5 are left/right Shift, Ctrl, Alt. Bit 6 is Caps Lock.
pub open spec fn modifier(d: u8, ext: bool) -> u8 {
    let k = d & 127;
    if k == 0x1d { if ext { 8 } else { 4 } }
    else if k == 0x38 { if ext { 32 } else { 16 } }
    else if !ext && k == 0x2a { 1 }
    else if !ext && k == 0x36 { 2 }
    else if !ext && k == 0x3a { 64 }
    else { 0 }
}
pub open spec fn updated(m: u8, d: u8, ext: bool) -> u8 {
    let b = modifier(d,ext);
    if b == 64 { if d == 0x3a { m ^ 64 } else { m } }
    else if d < 128 { m | b } else { m & !b }
}
fn change_mods(m: u8, d: u8, ext: bool) -> (res: (u8,bool))
    requires m & 128 == 0,
    ensures res.0 == updated(m,d,ext), res.0 & 128 == 0, res.1 == (modifier(d,ext) != 0),
{
    let k = d & 127;
    let b: u8 = if k == 0x1d { if ext { 8 } else { 4 } }
        else if k == 0x38 { if ext { 32 } else { 16 } }
        else if !ext && k == 0x2a { 1 }
        else if !ext && k == 0x36 { 2 }
        else if !ext && k == 0x3a { 64 }
        else { 0 };
    let v = if b == 64 { if d == 0x3a { m ^ 64 } else { m } }
        else if d < 128 { m | b } else { m & !b };
    assert(b & 128 == 0) by (bit_vector) requires b == 0 || b == 1 || b == 2 || b == 4 ||
        b == 8 || b == 16 || b == 32 || b == 64;
    assert((m | b) & 128 == 0 && (m & !b) & 128 == 0 && (m ^ 64) & 128 == 0)
        by (bit_vector) requires m & 128 == 0, b & 128 == 0;
    (v,b != 0)
}
pub open spec fn keyboard(s: u8) -> bool { s & 1 != 0 && s & 0x20 == 0 }
pub open spec fn clean(s: u8) -> bool { keyboard(s) && s & 0xc0 == 0 }
pub open spec fn nav(d: u8) -> bool {
    d == HOME || d == UP || d == PAGE_UP || d == LEFT || d == RIGHT ||
    d == END || d == DOWN || d == PAGE_DOWN || d == INSERT || d == DELETE
}
pub struct ScancodeState { phase: u8, mods: u8 }

impl ScancodeState {
    pub closed spec fn prefix(self) -> u8 { self.phase }
    pub closed spec fn flags(self) -> u8 { self.mods }
    #[verifier::type_invariant]
    spec fn valid(self) -> bool { self.phase <= 6 && self.mods & 128 == 0 }

    pub open spec fn reboot(self, s: u8, d: u8) -> bool {
        clean(s) && self.flags() & 12 != 0 && self.flags() & 48 != 0 &&
            ((self.prefix() == 0 && d == 0x58) || (self.prefix() == 1 && d == DELETE))
    }
    pub open spec fn decode(self, s: u8, d: u8) -> KeyAction {
        let ext = self.prefix() == 1;
        let a = glyph(d,ext,self.flags());
        if self.reboot(s,d) { KeyAction::Reboot }
        else if clean(s) && self.prefix() <= 1 && d < 128 && modifier(d,ext) == 0 &&
            (a != 0 || (ext && nav(d))) {
            KeyAction::Key(KeyEvent { code:d, ascii:a, mods:self.flags(), extended:ext })
        } else { KeyAction::Ignored }
    }
    pub fn new() -> (st: Self)
        ensures st.prefix() == 0, st.flags() == 0,
    { assert(0u8 & 128 == 0) by (bit_vector); Self {phase:0, mods:0} }

    // AUX and empty samples do not count as bytes of a prefix.
    pub fn feed_byte(&mut self, status: u8, data: u8) -> (ev: KeyAction)
        ensures
            !keyboard(status) ==> ev == KeyAction::Ignored && *final(self) == *old(self),
            keyboard(status) && !clean(status) ==> ev == KeyAction::Ignored && final(self).prefix() == 0,
            keyboard(status) && old(self).prefix() == 1 ==> final(self).prefix() == 0,
            clean(status) && old(self).prefix() >= 2 ==> ev == KeyAction::Ignored &&
                final(self).prefix() == if old(self).prefix() == 6 { 0int } else { old(self).prefix()+1 },
            clean(status) && old(self).prefix() == 0 ==> final(self).prefix() ==
                if data == 0xe0 { 1u8 } else if data == 0xe1 { 2 } else { 0 },
            final(self).flags() == if clean(status) && old(self).prefix() <= 1 &&
                (old(self).prefix() == 1 || (data != 0xe0 && data != 0xe1)) {
                updated(old(self).flags(),data,old(self).prefix() == 1)
            } else { old(self).flags() },
            (ev == KeyAction::Reboot) <==> old(self).reboot(status,data),
            data == 0x01 || data == 0x81 ==> ev != KeyAction::Reboot,
            ev == old(self).decode(status,data),
    {
        proof { use_type_invariant(&*self); }
        if status & 1 == 0 || status & 0x20 != 0 { return KeyAction::Ignored; }
        if status & 0xc0 != 0 {
            self.phase = 0;
            return KeyAction::Ignored;
        }
        if self.phase >= 2 {
            self.phase = if self.phase == 6 { 0 } else { self.phase + 1 };
            return KeyAction::Ignored;
        }
        let ext = self.phase == 1;
        if !ext && (data == 0xe0 || data == 0xe1) {
            self.phase = if data == 0xe0 { 1 } else { 2 };
            return KeyAction::Ignored;
        }
        self.phase = 0; // consume even malformed E0
        let m = self.mods;
        let (next,is_mod) = change_mods(m,data,ext);
        self.mods = next;
        if m & 12 != 0 && m & 48 != 0 && ((!ext && data == 0x58) || (ext && data == DELETE)) {
            return KeyAction::Reboot;
        }
        if data >= 128 || is_mod { return KeyAction::Ignored; }
        let a = ascii(data,ext,m);
        let arrow = data == HOME || data == UP || data == PAGE_UP || data == LEFT || data == RIGHT ||
            data == END || data == DOWN || data == PAGE_DOWN || data == INSERT || data == DELETE;
        if a == 0 && !(ext && arrow) { return KeyAction::Ignored; }
        KeyAction::Key(KeyEvent {code:data, ascii:a, mods:m, extended:ext})
    }
}

pub const CAP: usize = 64;
pub struct KeyRing {
    buf: [KeyEvent; 64],
    head: usize,
    len: usize,
    dropped: u32,
}
impl KeyRing {
    #[verifier::type_invariant]
    spec fn valid(self) -> bool { self.head < CAP && self.len <= CAP }
    pub closed spec fn view(self) -> Seq<KeyEvent> {
        Seq::new(self.len as nat, |i:int| self.buf@[(self.head+i)%64])
    }
    pub closed spec fn losses(self) -> u32 { self.dropped }
    pub fn dropped(&self) -> (n:u32) ensures n == self.losses() { self.dropped }
    #[inline(never)]
    pub fn new() -> (r: Self) ensures r.view().len() == 0, r.losses() == 0 {
        let empty = KeyEvent { code:0, ascii:0, mods:0, extended:false };
        Self { buf:[empty;64], head:0, len:0, dropped:0 }
    }
    #[inline(never)]
    pub fn push(&mut self, ev: KeyEvent) -> (ok: bool)
        ensures ok == (old(self).view().len() < CAP),
            ok ==> final(self).view() =~= old(self).view().push(ev) && final(self).losses() == old(self).losses(),
            !ok ==> final(self).view() =~= old(self).view() && final(self).losses() ==
                if old(self).losses() < u32::MAX { old(self).losses()+1 } else { u32::MAX as int },
    {
        proof { use_type_invariant(&*self); }
        if self.len == CAP {
            if self.dropped < u32::MAX { self.dropped += 1; }
            return false;
        }
        let tail = (self.head + self.len) % CAP;
        self.buf[tail] = ev;
        self.len += 1;
        assert forall|i:int| 0 <= i < old(self).len implies
            #[trigger] self.view()[i] == old(self).view()[i] by {
            assert((self.head+i)%64 != tail);
        }
        assert(self.view() =~= old(self).view().push(ev));
        true
    }
    #[inline(never)]
    pub fn pop(&mut self) -> (res: Option<KeyEvent>)
        ensures final(self).losses() == old(self).losses(),
            old(self).view().len() == 0 ==> res == None && *final(self) == *old(self),
            old(self).view().len() > 0 ==> res == Some(old(self).view()[0]) &&
                final(self).view() =~= old(self).view().skip(1),
    {
        proof { use_type_invariant(&*self); }
        if self.len == 0 { return None; }
        let ev = self.buf[self.head];
        let old_head = self.head;
        self.buf[old_head] = KeyEvent { code: 0, ascii: 0, mods: 0, extended: false };
        assert(old_head % 64 == old_head);
        self.head = (self.head + 1) % CAP;
        self.len -= 1;
        assert forall|i:int| 0 <= i < self.len implies
            #[trigger] self.view()[i] == old(self).view()[i+1] by {
            assert((self.head+i)%64 == (old(self).head+i+1)%64);
            assert((self.head+i)%64 != old_head);
        }
        assert(self.view() =~= old(self).view().skip(1));
        Some(ev)
    }
}

pub const MAX_IBF_SPINS: u32 = 65_536;
pub const MAX_DRAIN: u32 = 64;
// Seven IBF/OBF waits, two drains and two independent AUX budgets, plus Probe.
pub const INIT_BOUND: u32 = 7 * (MAX_IBF_SPINS + 1) + 4 * (MAX_DRAIN + 1) + 1;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum IoCmd { Wait, ReadData, WriteCmd(u8), WriteData(u8), Done }

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Stage {
    Probe, DrainPre, ReadCfgCmd, ReadCfgWait, ConfirmCmd, ConfirmWait,
    AuxOffCmd, WriteCfgCmd, WriteCfgData, DrainPost,
    Ready, Absent, PollOnly,
}
pub struct I8042Init {
    stage: Stage, spins: u32, drained: u32, orig: u8, aux_disabled: bool,
}

pub open spec fn configured(orig: u8) -> u8 { (orig & !0x13u8) | 0x60 }
proof fn config_mask(orig: u8)
    ensures configured(orig) & 0x73 == 0x60,
{
    assert(((orig & !0x13u8) | 0x60) & 0x73 == 0x60) by (bit_vector);
}
pub open spec fn finished(stage: Stage) -> bool {
    stage == Stage::Absent || stage == Stage::PollOnly || stage == Stage::Ready
}

// Each wait reserves a terminal test as well as its spin budget. AUX
// discards never reset the wait. Both drains have their own final test.
spec fn budget(stage: Stage) -> int {
    let wait = MAX_IBF_SPINS + 1;
    let drain = MAX_DRAIN + 1;
    match stage {
        Stage::Probe => 7*wait + 4*drain + 1,
        Stage::DrainPre => 7*wait + 4*drain,
        Stage::ReadCfgCmd => 7*wait + 3*drain,
        Stage::ReadCfgWait => 6*wait + 3*drain,
        Stage::ConfirmCmd => 5*wait + 2*drain,
        Stage::ConfirmWait => 4*wait + 2*drain,
        Stage::AuxOffCmd => 3*wait + drain,
        Stage::WriteCfgCmd => 2*wait + drain,
        Stage::WriteCfgData => wait + drain,
        Stage::DrainPost => drain,
        _ => 0,
    }
}
impl I8042Init {
    pub closed spec fn mode(self) -> Stage { self.stage }
    pub closed spec fn original(self) -> u8 { self.orig }
    pub closed spec fn remaining(self) -> int { budget(self.stage) - self.spins - self.drained }
    pub closed spec fn idle_polls(self) -> u32 { self.spins }
    pub closed spec fn disabled(self) -> bool { self.aux_disabled }
    pub open spec fn reading(self) -> bool {
        self.mode() == Stage::ReadCfgWait || self.mode() == Stage::ConfirmWait
    }
    // This predicate first becomes true on the second matching response.
    pub open spec fn confirmed(self) -> bool {
        self.mode() == Stage::AuxOffCmd || self.disabled()
    }
    pub closed spec fn count(self) -> u32 { self.drained }
    #[verifier::type_invariant]
    spec fn valid(self) -> bool {
        &&& self.spins <= MAX_IBF_SPINS && self.drained <= MAX_DRAIN
        &&& self.drained > 0 ==> self.stage == Stage::DrainPre || self.stage == Stage::DrainPost ||
                self.reading()
        &&& self.stage != Stage::PollOnly ==> self.aux_disabled == (
            self.stage == Stage::WriteCfgCmd || self.stage == Stage::WriteCfgData ||
            self.stage == Stage::DrainPost || self.stage == Stage::Ready)
        &&& self.spins > 0 ==> !finished(self.stage) && self.stage != Stage::Probe &&
                self.stage != Stage::DrainPre && self.stage != Stage::DrainPost
    }
    pub fn new() -> (i: Self)
        ensures i.mode() == Stage::Probe, i.remaining() <= INIT_BOUND, i.original() == 0, !i.disabled(),
    { Self { stage:Stage::Probe, spins:0, drained:0, orig:0, aux_disabled:false } }

    pub fn stage(&self) -> (s: Stage) ensures s == self.mode() { self.stage }
    pub fn aux_disabled(&self) -> (b: bool) ensures b == self.disabled() { self.aux_disabled }
    pub fn saved(&self) -> (v: u8) ensures v == self.original() { self.orig }

    // WriteCfgData is a pending 0x60, initially false. The only intervening
    // action permitted while the input buffer is busy is a passive Wait.
    pub open spec fn transition(self, z: Self, s: u8, d: u8, hit: bool, cmd: IoCmd) -> bool {
        &&& 0 <= z.remaining() <= INIT_BOUND && 0 <= self.remaining() <= INIT_BOUND
        &&& (z.remaining() == 0) == finished(z.mode())
        &&& !finished(self.mode()) ==> z.remaining() < self.remaining()
        &&& finished(self.mode()) ==> z == self && cmd == IoCmd::Done
        &&& self.mode() == Stage::Probe ==> z.mode() ==
            if s == 0xff { Stage::Absent } else { Stage::DrainPre }
        &&& z.disabled() == (self.disabled() || cmd == IoCmd::WriteCmd(0xa7))
        &&& z.mode() == Stage::ReadCfgWait && self.mode() != z.mode() ==>
            self.mode() == Stage::ReadCfgCmd && cmd == IoCmd::WriteCmd(0x20)
        &&& z.mode() == Stage::ConfirmCmd && self.mode() != z.mode() ==>
            self.mode() == Stage::ReadCfgWait && cmd == IoCmd::ReadData && s & 0x20 == 0 && z.original() == d
        &&& z.mode() == Stage::ConfirmWait && self.mode() != z.mode() ==>
            self.mode() == Stage::ConfirmCmd && cmd == IoCmd::WriteCmd(0x20)
        &&& !self.confirmed() && z.confirmed() ==> self.mode() == Stage::ConfirmWait &&
            cmd == IoCmd::ReadData && s & 0x20 == 0 && d == self.original()
        &&& match cmd {
            IoCmd::WriteCmd(c) => !hit && s & 2 == 0 && (
                (c == 0x20 && self.mode() == Stage::ReadCfgCmd && z.mode() == Stage::ReadCfgWait) ||
                (c == 0x20 && self.mode() == Stage::ConfirmCmd && z.mode() == Stage::ConfirmWait) ||
                (c == 0xa7 && self.confirmed() && self.mode() == Stage::AuxOffCmd && z.mode() == Stage::WriteCfgCmd) ||
                (c == 0x60 && self.confirmed() && self.mode() == Stage::WriteCfgCmd && z.mode() == Stage::WriteCfgData)),
            IoCmd::WriteData(v) => !hit && s & 2 == 0 && self.confirmed() && self.mode() == Stage::WriteCfgData &&
                z.mode() == Stage::DrainPost && v == configured(self.original()) && v & 0x73 == 0x60,
            IoCmd::ReadData => s & 1 != 0 && self.count() < MAX_DRAIN &&
                (self.mode() == Stage::DrainPre || self.mode() == Stage::DrainPost ||
                    self.reading()),
            IoCmd::Done => finished(z.mode()),
            IoCmd::Wait => true,
        }
        &&& (z.mode() == Stage::WriteCfgData) == (cmd == IoCmd::WriteCmd(0x60) ||
            (self.mode() == Stage::WriteCfgData && cmd == IoCmd::Wait))
        &&& self.reading() && cmd == IoCmd::ReadData && s & 0x20 != 0 ==>
            z.original() == self.original() && z.count() == self.count()+1 && z.mode() == self.mode()
        &&& self.mode() == Stage::ConfirmWait && cmd == IoCmd::ReadData && s & 0x20 == 0 ==>
            z.mode() == if d == self.original() { Stage::AuxOffCmd } else { Stage::PollOnly }
        &&& if self.mode() == Stage::ReadCfgWait && cmd == IoCmd::ReadData && s & 0x20 == 0 {
            z.original() == d && z.mode() == Stage::ConfirmCmd
        } else { z.original() == self.original() }
        &&& z.mode() != self.mode() ==> z.count() == 0 && z.idle_polls() == 0
        &&& self.waiting() && !hit && !self.exhausted() ==> {
            if self.reading() {
                if s & 1 != 0 { cmd == IoCmd::ReadData }
                else { cmd == IoCmd::Wait && z.mode() == self.mode() && z.idle_polls() == self.idle_polls()+1 }
            } else if s & 2 != 0 {
                cmd == IoCmd::Wait && z.mode() == self.mode() && z.idle_polls() == self.idle_polls()+1
            } else {
                match self.mode() {
                    Stage::ReadCfgCmd | Stage::ConfirmCmd => cmd == IoCmd::WriteCmd(0x20),
                    Stage::AuxOffCmd => cmd == IoCmd::WriteCmd(0xa7),
                    Stage::WriteCfgCmd => cmd == IoCmd::WriteCmd(0x60),
                    _ => cmd == IoCmd::WriteData(configured(self.original())),
                }
            }
        }
        &&& self.mode() == Stage::DrainPre || self.mode() == Stage::DrainPost ==> {
            if !hit && self.count() < MAX_DRAIN && s & 1 != 0 {
                cmd == IoCmd::ReadData && z.mode() == self.mode() && z.count() == self.count()+1
            } else if self.mode() == Stage::DrainPre {
                z.mode() == Stage::ReadCfgCmd && cmd == IoCmd::Wait
            } else { z.mode() == Stage::Ready && cmd == IoCmd::Done }
        }
        &&& (hit || self.exhausted()) && self.waiting() ==> z.mode() == Stage::PollOnly
    }
    pub closed spec fn exhausted(self) -> bool {
        self.spins >= MAX_IBF_SPINS || self.drained >= MAX_DRAIN
    }
    pub open spec fn waiting(self) -> bool {
        !finished(self.mode()) && self.mode() != Stage::Probe &&
            self.mode() != Stage::DrainPre && self.mode() != Stage::DrainPost
    }

    // data is the byte from the matching output-full observation. ReadData
    // denotes consuming that byte once, never a second read of the port.
    pub fn step(&mut self, status: u8, data: u8, deadline_hit: bool) -> (cmd: IoCmd)
        ensures old(self).transition(*final(self),status,data,deadline_hit,cmd),
    {
        self.init_step(status,data,deadline_hit)
    }
    fn init_step(&mut self, status: u8, data: u8, deadline_hit: bool) -> (cmd: IoCmd)
        ensures old(self).transition(*final(self),status,data,deadline_hit,cmd),
    {
        proof { use_type_invariant(&*self); }
        let stage = self.stage;
        let mut orig = self.orig;
        let (next, action) = match stage {
            Stage::Absent | Stage::Ready | Stage::PollOnly => return IoCmd::Done,
            Stage::Probe => {
                if status == 0xff { (Stage::Absent, IoCmd::Done) }
                else { (Stage::DrainPre, IoCmd::Wait) }
            },
            Stage::DrainPre | Stage::DrainPost => {
                if !deadline_hit && self.drained < MAX_DRAIN && status & 1 != 0 {
                    self.drained += 1;
                    return IoCmd::ReadData;
                }
                if matches!(stage, Stage::DrainPre) { (Stage::ReadCfgCmd, IoCmd::Wait) }
                else { (Stage::Ready, IoCmd::Done) }
            },
            _ => {
                if deadline_hit || self.spins >= MAX_IBF_SPINS || self.drained >= MAX_DRAIN {
                    *self = Self { stage:Stage::PollOnly, spins:0, drained:0, orig, aux_disabled:self.aux_disabled };
                    return IoCmd::Done;
                }
                if matches!(stage, Stage::ReadCfgWait | Stage::ConfirmWait) {
                    if status & 1 == 0 {
                        self.spins += 1;
                        return IoCmd::Wait;
                    }
                    if status & 0x20 != 0 {
                        self.drained += 1;
                        return IoCmd::ReadData;
                    }
                    if matches!(stage, Stage::ReadCfgWait) {
                        orig = data;
                        (Stage::ConfirmCmd, IoCmd::ReadData)
                    } else if data == orig {
                        (Stage::AuxOffCmd, IoCmd::ReadData)
                    } else {
                        (Stage::PollOnly, IoCmd::ReadData)
                    }
                } else if status & 2 != 0 {
                    self.spins += 1;
                    return IoCmd::Wait;
                } else if matches!(stage, Stage::ReadCfgCmd) {
                    (Stage::ReadCfgWait, IoCmd::WriteCmd(0x20))
                } else if matches!(stage, Stage::ConfirmCmd) {
                    (Stage::ConfirmWait, IoCmd::WriteCmd(0x20))
                } else if matches!(stage, Stage::AuxOffCmd) {
                    (Stage::WriteCfgCmd, IoCmd::WriteCmd(0xa7))
                } else if matches!(stage, Stage::WriteCfgCmd) {
                    (Stage::WriteCfgData, IoCmd::WriteCmd(0x60))
                } else {
                    proof { config_mask(orig); }
                    (Stage::DrainPost, IoCmd::WriteData((orig & !0x13u8) | 0x60))
                }
            },
        };
        let aux_disabled = self.aux_disabled || matches!(stage, Stage::AuxOffCmd);
        *self = Self { stage:next, spins:0, drained:0, orig, aux_disabled };
        action
    }
}

#[derive(Copy, Clone, Eq, PartialEq)]
pub enum RestoreStage { Command, Data, EnableAux, Complete, Timeout }
pub struct I8042Restore { stage: RestoreStage, spins: u32, orig: u8 }

impl I8042Restore {
    pub closed spec fn mode(self) -> RestoreStage { self.stage }
    pub closed spec fn original(self) -> u8 { self.orig }
    pub closed spec fn remaining(self) -> int {
        let n = match self.stage {
            RestoreStage::Command => 3int,
            RestoreStage::Data => 2,
            RestoreStage::EnableAux => 1,
            _ => 0,
        };
        n * (MAX_IBF_SPINS + 1) - self.spins
    }
    #[verifier::type_invariant]
    spec fn valid(self) -> bool {
        &&& self.spins <= MAX_IBF_SPINS
        &&& self.stage == RestoreStage::EnableAux ==> self.orig & 0x20 == 0
        &&& self.stage == RestoreStage::Complete || self.stage == RestoreStage::Timeout ==> self.spins == 0
    }
    pub fn new(orig: u8) -> (r: Self)
        ensures r.mode() == RestoreStage::Command, r.remaining() == 3*(MAX_IBF_SPINS+1),
            r.original() == orig,
    { Self { stage:RestoreStage::Command, spins:0, orig } }

    // Enter at the final command only. No config data can be written on
    // this suffix, so there is no saved config to consume.
    pub fn aux_only() -> (r: Self)
        ensures r.mode() == RestoreStage::EnableAux, r.remaining() == MAX_IBF_SPINS+1,
    {
        assert(0u8 & 0x20 == 0) by (bit_vector);
        Self { stage:RestoreStage::EnableAux, spins:0, orig:0 }
    }

    pub fn stage(&self) -> (s: RestoreStage) ensures s == self.mode() { self.stage }

    pub open spec fn transition(self, z: Self, s: u8, hit: bool, cmd: IoCmd) -> bool {
        &&& z.original() == self.original()
        &&& match cmd {
            IoCmd::WriteCmd(c) => c == 0x60 || c == 0xa8,
            IoCmd::WriteData(v) => v == self.original() && self.mode() == RestoreStage::Data,
            _ => true,
        }
        &&& 0 <= z.remaining() <= 3*(MAX_IBF_SPINS+1)
        &&& self.remaining() > 0 ==> z.remaining() < self.remaining()
        &&& (z.mode() == RestoreStage::Data) == (cmd == IoCmd::WriteCmd(0x60) ||
            (self.mode() == RestoreStage::Data && cmd == IoCmd::Wait))
        &&& if self.remaining() == 0 { z == self && cmd == IoCmd::Done }
            else if hit || self.at_limit() { z.mode() == RestoreStage::Timeout && cmd == IoCmd::Done }
            else if s & 2 != 0 { z.mode() == self.mode() && cmd == IoCmd::Wait }
            else { match self.mode() {
                RestoreStage::Command => cmd == IoCmd::WriteCmd(0x60) && z.mode() == RestoreStage::Data,
                RestoreStage::Data => cmd == IoCmd::WriteData(self.original()) &&
                    z.mode() == if self.original() & 0x20 == 0 { RestoreStage::EnableAux }
                        else { RestoreStage::Complete },
                RestoreStage::EnableAux => self.original() & 0x20 == 0 && cmd == IoCmd::WriteCmd(0xa8)
                    && z.mode() == RestoreStage::Complete,
                _ => false,
            } }
    }
    pub closed spec fn at_limit(self) -> bool { self.spins >= MAX_IBF_SPINS }

    #[inline(never)]
    pub fn step(&mut self, status: u8, _data: u8, deadline_hit: bool) -> (cmd: IoCmd)
        ensures old(self).transition(*final(self),status,deadline_hit,cmd),
    {
        proof { use_type_invariant(&*self); }
        let orig = self.orig;
        if matches!(self.stage, RestoreStage::Complete | RestoreStage::Timeout) { return IoCmd::Done; }
        if deadline_hit || self.spins >= MAX_IBF_SPINS {
            *self = Self { stage:RestoreStage::Timeout, spins:0, orig };
            return IoCmd::Done;
        }
        if status & 2 != 0 {
            self.spins += 1;
            return IoCmd::Wait;
        }
        let (stage,action) = match self.stage {
            RestoreStage::Command => (RestoreStage::Data, IoCmd::WriteCmd(0x60)),
            RestoreStage::Data => {
                let next = if orig & 0x20 == 0 { RestoreStage::EnableAux } else { RestoreStage::Complete };
                (next, IoCmd::WriteData(orig))
            },
            _ => (RestoreStage::Complete, IoCmd::WriteCmd(0xa8)),
        };
        *self = Self { stage, spins:0, orig };
        action
    }
}

// Concrete witnesses use the same public transition predicates as the
// executables. One pending command may span idle polls, never another write.
spec fn at(s: Stage, orig: u8) -> I8042Init {
    I8042Init {stage:s, spins:0, drained:0, orig, aux_disabled:
        s == Stage::WriteCfgCmd || s == Stage::WriteCfgData || s == Stage::DrainPost || s == Stage::Ready}
}
spec fn restoring(s: RestoreStage) -> I8042Restore {
    I8042Restore {stage:s, spins:0, orig:3}
}
pub proof fn lemma_kbd_ps2_non_vacuous()
    ensures exists|s:ScancodeState| #[trigger] s.decode(1,DELETE) == KeyAction::Reboot &&
        s.decode(33,DELETE) == KeyAction::Ignored && s.decode(1,1) != KeyAction::Reboot,
{
    assert(459020 == INIT_BOUND);
    let a = at(Stage::Probe,0);
    let b = at(Stage::DrainPre,0);
    let c = at(Stage::ReadCfgCmd,0);
    let d = at(Stage::ReadCfgWait,0);
    let aux = I8042Init {stage:Stage::ReadCfgWait, spins:0, drained:1, orig:0, aux_disabled:false};
    let again = at(Stage::ConfirmCmd,3);
    let second = at(Stage::ConfirmWait,3);
    let e = at(Stage::AuxOffCmd,3);
    let f = at(Stage::WriteCfgCmd,3);
    let g = at(Stage::WriteCfgData,3);
    let h = at(Stage::DrainPost,3);
    assert(0u8 & 2 == 0 && 0u8 & 1 == 0 && 1u8 & 1 == 1 && 1u8 & 32 == 0 &&
        33u8 & 1 == 1 && 33u8 & 32 == 32 && 3u8 & 32 == 0 &&
        (3u8 & !0x13u8) | 0x60 == 0x60 && 0x60u8 & 0x73 == 0x60) by (bit_vector);
    assert(a.transition(b,0,0,false,IoCmd::Wait));
    assert(a.transition(at(Stage::Absent,0),255,0,false,IoCmd::Done));
    assert(b.transition(c,0,0,false,IoCmd::Wait));
    assert(c.transition(d,0,0,false,IoCmd::WriteCmd(0x20)));
    assert(d.transition(aux,33,255,false,IoCmd::ReadData));
    assert(aux.transition(again,1,3,false,IoCmd::ReadData));
    assert(again.transition(second,0,0,false,IoCmd::WriteCmd(0x20)));
    assert(second.transition(at(Stage::PollOnly,3),1,4,false,IoCmd::ReadData));
    assert(second.transition(e,1,3,false,IoCmd::ReadData));
    assert(e.transition(f,0,0,false,IoCmd::WriteCmd(0xa7)));
    assert(f.transition(g,0,0,false,IoCmd::WriteCmd(0x60)));
    assert(g.transition(h,0,0,false,IoCmd::WriteData(0x60)));
    assert(h.transition(at(Stage::Ready,3),0,0,false,IoCmd::Done));
    let partial = I8042Init {stage:Stage::PollOnly, spins:0, drained:0, orig:3, aux_disabled:true};
    assert(g.transition(partial,0,0,true,IoCmd::Done));
    assert(f.transition(partial,0,0,true,IoCmd::Done));

    assert(0u8 & 128 == 0 && 20u8 & 128 == 0 && 20u8 & 12 == 4 && 20u8 & 48 == 16 &&
        1u8 & 192 == 0) by (bit_vector);
    let st = ScancodeState {phase:0, mods:0};
    let ev = KeyEvent {code:30, ascii:97, mods:0, extended:false};
    assert(st.decode(33,0x58) == KeyAction::Ignored) by (compute);
    example_keys();
    assert(st.decode(1,30) == KeyAction::Key(ev));
    let ctrl = updated(0,0x1d,false);
    let both = updated(ctrl,0x38,false);
    assert(updated(updated(0,0x1d,false),0x38,false) == 20) by (compute);
    let del = ScancodeState {phase:1, mods:both};
    let f12_chord = ScancodeState {phase:0, mods:both};
    assert(del.decode(1,DELETE) == KeyAction::Reboot);
    assert(f12_chord.decode(1,0x58) == KeyAction::Reboot);
    assert(0u8 & 12 == 0) by (bit_vector);
    assert(glyph(0x58, false, 0) == 0) by (compute);
    assert(st.decode(1,0x58) == KeyAction::Ignored);
    assert(!del.reboot(1,1) && !st.reboot(1,0x81)) by (compute);

    assert(del.decode(33,DELETE) == KeyAction::Ignored && del.decode(1,1) != KeyAction::Reboot);
    // Push into the last slot and pop across the wrap boundary.
    let zero = KeyEvent {code:0, ascii:0, mods:0, extended:false};
    let empty = vstd::array::spec_array_fill_for_copy_type::<KeyEvent,64>(zero);
    let buf = vstd::array::spec_array_update(empty,63,ev);
    let q = KeyRing {buf:empty, head:63, len:0, dropped:0};
    let pushed = KeyRing {buf, head:63, len:1, dropped:0};
    let popped = KeyRing {buf, head:0, len:0, dropped:0};
    assert(pushed.view() =~= q.view().push(ev));
    assert(pushed.view()[0] == ev && popped.view() =~= pushed.view().skip(1));
    let x = restoring(RestoreStage::Command);
    let y = restoring(RestoreStage::Data);
    let z = restoring(RestoreStage::EnableAux);
    assert(x.transition(y,0,false,IoCmd::WriteCmd(0x60)));
    assert(y.transition(z,0,false,IoCmd::WriteData(3)));
    assert(z.transition(restoring(RestoreStage::Complete),0,false,IoCmd::WriteCmd(0xa8)));
}

proof fn example_keys()
    ensures (ScancodeState {phase:0, mods:0}).decode(1,30) ==
        KeyAction::Key(KeyEvent {code:30, ascii:97, mods:0, extended:false}),
{
    assert(1u8 & 1 == 1 && 1u8 & 32 == 0 && 1u8 & 192 == 0 && 30u8 & 127 == 30 &&
        0u8 & 3 == 0 && 0u8 & 64 == 0) by (bit_vector);
    assert(PLAIN@[30] == 97);
}

// Exercise actual executable contracts too, including a real ring instance.
fn check_key_round_trip() {
    let mut s = ScancodeState::new();
    let mut q = KeyRing::new();
    let key = s.feed_byte(1,30);
    proof { example_keys(); }
    if let KeyAction::Key(e) = key {
        let accepted = q.push(e);
        let popped = q.pop();
        assert(accepted && popped == Some(e) && e.ascii == 97 && q.view().len() == 0);
    } else { assert(false); }
}
}
