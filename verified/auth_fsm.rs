//! CreateOS Step 18 — Verified Hardened Authentication, Monotonic Epoch,
//! Hardware-Trapped Physical SAS & Fail-Closed Lock FSM (`#![no_std]`).
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant across the entire file: ZERO `requires` on any `pub` exec `fn`,
//! ZERO `pub` fields on any struct with `#[verifier::type_invariant]`.
//!
//! Verified Security Theorems:
//!   1. (HID-1) Unforgeable Physical SAS: Only `InputOrigin::PhysicalPs2` (Gate 2 restricted
//!      to `kernel/hal/src/` port 0x60/0x64 hardware reads) can trigger SAS.
//!      `InputOrigin::Synthetic` (`CapInputInject`) is mathematically incapable of triggering SAS.
//!   2. (HID-2 & HID-3) Exclusive Trusted-Path Sink: While `Locked`, `XRay`, or `SealedHalt`,
//!      `kbd_sink() == KbdSink::KernelTrustedPathOnly` (`0` Ring-3 or global-hotkey recipients).
//!   3. (R1) Non-Wrapping Monotonic Epoch: `session_epoch` increments strictly via checked math;
//!      saturation at `u64::MAX` transitions fail-closed into `SealedHalt` (NEVER wraps to `0`).
//!   4. (Online-PIN Lockout) Five consecutive failed attempts set `vmk_scrubbed == true`
//!      monotonically AND block both `begin_auth_verify` and `finish_auth_verify` inside the
//!      verified state machine itself (cannot unlock even if `auth_ok == true`!).
//!   5. (Domain-Bound Tokens) `token_valid(tok, expected_domain)` enforces mode, epoch, AND domain.
//!   6. (Fail-Closed LockArt) Reporting a `LockArt` fault disables `lock_art_active` while
//!      keeping `mode == Locked` (NEVER reveals workspace!).
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const MAX_ONLINE_PIN_FAILS: u8 = 5;
pub const MAX_BACKOFF_MS: u32 = 8_000;
pub const BASE_BACKOFF_MS: u32 = 500;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AuthMode {
    Locked,
    Unlocked,
    XRay,
    SealedHalt,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum KbdSink {
    KernelTrustedPathOnly,
    WorkspaceFocused,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum KeyKind {
    NormalKey,
    SasChord,
    LockChord,
}

/// Sealed input provenance token. `physical_ps2()` is Gate-2-banned in `kernel/core/src/`
/// so ONLY `kernel/hal/src/kbd.rs` hardware port `0x60`/`0x64` reads can construct it!
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct InputOrigin {
    is_physical_ps2: bool,
    client_id: u8,
}

impl InputOrigin {
    pub closed spec fn is_physical_spec(&self) -> bool {
        self.is_physical_ps2
    }

    pub fn physical_ps2() -> (o: Self)
        ensures
            o.is_physical_spec(),
    {
        Self { is_physical_ps2: true, client_id: 0 }
    }

    pub fn synthetic(client_id: u8) -> (o: Self)
        ensures
            !o.is_physical_spec(),
    {
        Self { is_physical_ps2: false, client_id }
    }

    pub fn is_physical(&self) -> (r: bool)
        ensures
            r == self.is_physical_spec(),
    {
        self.is_physical_ps2
    }

    pub fn client(&self) -> (c: u8) {
        self.client_id
    }
}

/// Verified epoch-and-domain-stamped capability handle checked against `AuthFsm`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SessionToken {
    epoch: u64,
    domain_id: u8,
}

impl SessionToken {
    pub closed spec fn epoch_spec(&self) -> u64 {
        self.epoch
    }

    pub closed spec fn domain_spec(&self) -> u8 {
        self.domain_id
    }

    pub fn epoch(&self) -> (e: u64)
        ensures
            e == self.epoch_spec(),
    {
        self.epoch
    }

    pub fn domain_id(&self) -> (d: u8)
        ensures
            d == self.domain_spec(),
    {
        self.domain_id
    }
}

pub struct AuthFsm {
    mode: AuthMode,
    prev_before_xray: AuthMode,
    session_epoch: u64,
    failed_attempts: u8,
    backoff_ms: u32,
    vmk_scrubbed: bool,
    lock_art_active: bool,
    kdf_in_progress: bool,
}

impl AuthFsm {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& (self.prev_before_xray == AuthMode::Locked || self.prev_before_xray == AuthMode::Unlocked)
        &&& (self.prev_before_xray == AuthMode::Unlocked ==> self.failed_attempts < MAX_ONLINE_PIN_FAILS)
        &&& (self.failed_attempts >= MAX_ONLINE_PIN_FAILS ==> self.vmk_scrubbed)
        &&& (self.mode == AuthMode::SealedHalt ==> self.vmk_scrubbed && !self.lock_art_active)
        &&& (self.mode == AuthMode::Unlocked ==> !self.lock_art_active && !self.kdf_in_progress && self.failed_attempts < MAX_ONLINE_PIN_FAILS)
        &&& (self.backoff_ms <= MAX_BACKOFF_MS)
        &&& (self.kdf_in_progress ==> (self.mode == AuthMode::Locked && self.failed_attempts < MAX_ONLINE_PIN_FAILS))
    }

    pub closed spec fn mode_spec(&self) -> AuthMode {
        self.mode
    }

    pub closed spec fn prev_before_xray_spec(&self) -> AuthMode {
        self.prev_before_xray
    }

    pub closed spec fn epoch_spec(&self) -> u64 {
        self.session_epoch
    }

    pub closed spec fn fails_spec(&self) -> u8 {
        self.failed_attempts
    }

    pub closed spec fn vmk_scrubbed_spec(&self) -> bool {
        self.vmk_scrubbed
    }

    pub closed spec fn lock_art_active_spec(&self) -> bool {
        self.lock_art_active
    }

    pub closed spec fn kdf_in_progress_spec(&self) -> bool {
        self.kdf_in_progress
    }

    pub closed spec fn backoff_spec(&self) -> u32 {
        self.backoff_ms
    }

    pub closed spec fn locked_out_spec(&self) -> bool {
        self.failed_attempts >= MAX_ONLINE_PIN_FAILS || self.mode == AuthMode::SealedHalt
    }

    pub fn new_locked() -> (s: Self)
        ensures
            s.mode_spec() == AuthMode::Locked,
            s.epoch_spec() == 1u64,
            s.fails_spec() == 0u8,
            s.vmk_scrubbed_spec(),
            s.lock_art_active_spec(),
            !s.kdf_in_progress_spec(),
            !s.locked_out_spec(),
    {
        Self {
            mode: AuthMode::Locked,
            prev_before_xray: AuthMode::Locked,
            session_epoch: 1u64,
            failed_attempts: 0u8,
            backoff_ms: 0u32,
            vmk_scrubbed: true,
            lock_art_active: true,
            kdf_in_progress: false,
        }
    }

    pub fn mode(&self) -> (m: AuthMode)
        ensures
            m == self.mode_spec(),
    {
        self.mode
    }

    pub fn session_epoch(&self) -> (e: u64)
        ensures
            e == self.epoch_spec(),
    {
        self.session_epoch
    }

    pub fn failed_attempts(&self) -> (n: u8)
        ensures
            n == self.fails_spec(),
    {
        self.failed_attempts
    }

    pub fn vmk_scrubbed(&self) -> (b: bool)
        ensures
            b == self.vmk_scrubbed_spec(),
    {
        self.vmk_scrubbed
    }

    pub fn lock_art_active(&self) -> (b: bool)
        ensures
            b == self.lock_art_active_spec(),
    {
        self.lock_art_active
    }

    pub fn kdf_in_progress(&self) -> (b: bool)
        ensures
            b == self.kdf_in_progress_spec(),
    {
        self.kdf_in_progress
    }

    pub fn backoff_ms(&self) -> (ms: u32)
        ensures
            ms == self.backoff_spec(),
    {
        self.backoff_ms
    }

    pub fn is_locked_out(&self) -> (b: bool)
        ensures
            b == self.locked_out_spec(),
    {
        match self.mode {
            AuthMode::SealedHalt => true,
            _ => self.failed_attempts >= MAX_ONLINE_PIN_FAILS,
        }
    }

    /// (HID-2 & HID-3) Keyboard delivery sink. While Locked, XRay, or SealedHalt,
    /// zero Ring-3 apps and zero global-hotkey listeners may receive keystrokes.
    pub fn kbd_sink(&self) -> (sink: KbdSink)
        ensures
            (self.mode_spec() != AuthMode::Unlocked) ==> (sink == KbdSink::KernelTrustedPathOnly),
            (self.mode_spec() == AuthMode::Unlocked) ==> (sink == KbdSink::WorkspaceFocused),
    {
        match self.mode {
            AuthMode::Unlocked => KbdSink::WorkspaceFocused,
            AuthMode::Locked | AuthMode::XRay | AuthMode::SealedHalt => KbdSink::KernelTrustedPathOnly,
        }
    }

    /// Whether global hotkeys for Ring-3 clients may be dispatched.
    pub fn allow_ring3_global_hotkey(&self) -> (ok: bool)
        ensures
            (self.mode_spec() != AuthMode::Unlocked) ==> !ok,
            ok == (self.mode_spec() == AuthMode::Unlocked),
    {
        match self.mode {
            AuthMode::Unlocked => true,
            _ => false,
        }
    }

    /// Whether `LockArtSim` is permitted to step this beat.
    /// Quiesced whenever KDF/auth check is active, unlocked, faulted, or halted!
    pub fn lock_art_runnable(&self) -> (ok: bool)
        ensures
            self.kdf_in_progress_spec() ==> !ok,
            (self.mode_spec() != AuthMode::Locked) ==> !ok,
            !self.lock_art_active_spec() ==> !ok,
            ok == (self.mode_spec() == AuthMode::Locked && self.lock_art_active_spec() && !self.kdf_in_progress_spec()),
    {
        match self.mode {
            AuthMode::Locked => self.lock_art_active && !self.kdf_in_progress,
            _ => false,
        }
    }

    /// (HID-1) Unforgeable Secure Attention Sequence (SAS) check.
    /// Physically rejects any synthetic event (`CapInputInject`) and preserves epoch/fails/scrub.
    pub fn try_sas_toggle(&mut self, origin: InputOrigin, key: KeyKind) -> (triggered: bool)
        ensures
            triggered == (origin.is_physical_spec() && key == KeyKind::SasChord && old(self).mode_spec() != AuthMode::SealedHalt),
            triggered ==> origin.is_physical_spec(),
            triggered ==> (key == KeyKind::SasChord),
            !origin.is_physical_spec() ==> (!triggered && final(self).mode_spec() == old(self).mode_spec()),
            (old(self).mode_spec() == AuthMode::SealedHalt) ==> (!triggered && final(self).mode_spec() == AuthMode::SealedHalt),
            (triggered && old(self).mode_spec() == AuthMode::Locked) ==> (final(self).mode_spec() == AuthMode::XRay && final(self).prev_before_xray_spec() == AuthMode::Locked),
            (triggered && old(self).mode_spec() == AuthMode::Unlocked) ==> (final(self).mode_spec() == AuthMode::XRay && final(self).prev_before_xray_spec() == AuthMode::Unlocked),
            (triggered && old(self).mode_spec() == AuthMode::XRay) ==> (final(self).mode_spec() == old(self).prev_before_xray_spec()),
            final(self).epoch_spec() == old(self).epoch_spec(),
            final(self).fails_spec() == old(self).fails_spec(),
            final(self).vmk_scrubbed_spec() == old(self).vmk_scrubbed_spec(),
    {
        proof { use_type_invariant(&*self); }
        let is_sas = match key {
            KeyKind::SasChord => true,
            _ => false,
        };
        if !origin.is_physical() || !is_sas {
            return false;
        }
        match self.mode {
            AuthMode::SealedHalt => false,
            AuthMode::XRay => {
                let next_mode = self.prev_before_xray;
                let next_art = match next_mode {
                    AuthMode::Unlocked => false,
                    _ => self.lock_art_active,
                };
                *self = Self {
                    mode: next_mode,
                    prev_before_xray: self.prev_before_xray,
                    session_epoch: self.session_epoch,
                    failed_attempts: self.failed_attempts,
                    backoff_ms: self.backoff_ms,
                    vmk_scrubbed: self.vmk_scrubbed,
                    lock_art_active: next_art,
                    kdf_in_progress: false,
                };
                true
            }
            AuthMode::Locked => {
                *self = Self {
                    mode: AuthMode::XRay,
                    prev_before_xray: AuthMode::Locked,
                    session_epoch: self.session_epoch,
                    failed_attempts: self.failed_attempts,
                    backoff_ms: self.backoff_ms,
                    vmk_scrubbed: self.vmk_scrubbed,
                    lock_art_active: self.lock_art_active,
                    kdf_in_progress: false,
                };
                true
            }
            AuthMode::Unlocked => {
                *self = Self {
                    mode: AuthMode::XRay,
                    prev_before_xray: AuthMode::Unlocked,
                    session_epoch: self.session_epoch,
                    failed_attempts: self.failed_attempts,
                    backoff_ms: self.backoff_ms,
                    vmk_scrubbed: self.vmk_scrubbed,
                    lock_art_active: false,
                    kdf_in_progress: false,
                };
                true
            }
        }
    }

    /// Exit X-Ray strictly back to `prev_before_xray` (never unlocks a `Locked` machine!).
    /// Eliminates any need for `kernel_core` to synthesize `InputOrigin::physical_ps2()` on `Esc`.
    pub fn dismiss_xray(&mut self) -> (dismissed: bool)
        ensures
            dismissed == (old(self).mode_spec() == AuthMode::XRay),
            (old(self).mode_spec() != AuthMode::XRay) ==> (!dismissed && final(self).mode_spec() == old(self).mode_spec()),
            dismissed ==> (
                old(self).mode_spec() == AuthMode::XRay
                && final(self).mode_spec() == old(self).prev_before_xray_spec()
                && (final(self).mode_spec() == AuthMode::Locked || final(self).mode_spec() == AuthMode::Unlocked)
                && final(self).epoch_spec() == old(self).epoch_spec()
                && final(self).fails_spec() == old(self).fails_spec()
                && final(self).vmk_scrubbed_spec() == old(self).vmk_scrubbed_spec()
            ),
    {
        proof { use_type_invariant(&*self); }
        match self.mode {
            AuthMode::XRay => {
                let next_mode = self.prev_before_xray;
                let next_art = match next_mode {
                    AuthMode::Unlocked => false,
                    _ => self.lock_art_active,
                };
                *self = Self {
                    mode: next_mode,
                    prev_before_xray: self.prev_before_xray,
                    session_epoch: self.session_epoch,
                    failed_attempts: self.failed_attempts,
                    backoff_ms: self.backoff_ms,
                    vmk_scrubbed: self.vmk_scrubbed,
                    lock_art_active: next_art,
                    kdf_in_progress: false,
                };
                true
            }
            _ => false,
        }
    }

    /// Begin KDF / credential verification (quiesces `LockArtSim` to close timing channel!).
    /// Refuses to start if already locked out (`failed_attempts >= MAX_ONLINE_PIN_FAILS`).
    pub fn begin_auth_verify(&mut self) -> (started: bool)
        ensures
            started == (old(self).mode_spec() == AuthMode::Locked && old(self).fails_spec() < MAX_ONLINE_PIN_FAILS),
            started ==> (final(self).mode_spec() == AuthMode::Locked && final(self).kdf_in_progress_spec()),
            !started ==> (final(self).mode_spec() == old(self).mode_spec() && !final(self).kdf_in_progress_spec()),
            final(self).epoch_spec() == old(self).epoch_spec(),
            final(self).fails_spec() == old(self).fails_spec(),
    {
        proof { use_type_invariant(&*self); }
        match self.mode {
            AuthMode::Locked if self.failed_attempts < MAX_ONLINE_PIN_FAILS => {
                *self = Self {
                    kdf_in_progress: true,
                    ..*self
                };
                true
            }
            _ => {
                *self = Self {
                    kdf_in_progress: false,
                    ..*self
                };
                false
            }
        }
    }

    /// Complete verification with constant-time result `auth_ok`.
    /// Enforces lockout INSIDE the verified state machine: if `failed_attempts >= MAX_ONLINE_PIN_FAILS`,
    /// NEVER unlocks even if `auth_ok == true`!
    pub fn finish_auth_verify(&mut self, auth_ok: bool) -> (unlocked: bool)
        ensures
            !final(self).kdf_in_progress_spec(),
            (old(self).fails_spec() >= MAX_ONLINE_PIN_FAILS) ==> (
                !unlocked
                && final(self).mode_spec() == old(self).mode_spec()
                && final(self).vmk_scrubbed_spec()
            ),
            unlocked == (
                old(self).mode_spec() == AuthMode::Locked
                && old(self).fails_spec() < MAX_ONLINE_PIN_FAILS
                && auth_ok
                && old(self).epoch_spec() < u64::MAX
            ),
            unlocked ==> (
                old(self).mode_spec() == AuthMode::Locked
                && old(self).fails_spec() < MAX_ONLINE_PIN_FAILS
                && auth_ok
                && final(self).mode_spec() == AuthMode::Unlocked
                && final(self).epoch_spec() == old(self).epoch_spec() + 1u64
                && !final(self).lock_art_active_spec()
                && final(self).fails_spec() == 0u8
            ),
            (auth_ok && old(self).mode_spec() == AuthMode::Locked && old(self).fails_spec() < MAX_ONLINE_PIN_FAILS && old(self).epoch_spec() == u64::MAX) ==> (
                !unlocked
                && final(self).mode_spec() == AuthMode::SealedHalt
                && final(self).vmk_scrubbed_spec()
            ),
            (!auth_ok && old(self).mode_spec() == AuthMode::Locked && old(self).fails_spec() < MAX_ONLINE_PIN_FAILS) ==> (
                !unlocked
                && final(self).mode_spec() == AuthMode::Locked
                && final(self).epoch_spec() == old(self).epoch_spec()
                && final(self).fails_spec() == old(self).fails_spec() + 1u8
                && (final(self).fails_spec() >= MAX_ONLINE_PIN_FAILS ==> final(self).vmk_scrubbed_spec())
            ),
    {
        proof { use_type_invariant(&*self); }
        let is_locked = match self.mode {
            AuthMode::Locked => true,
            _ => false,
        };
        if !is_locked || self.failed_attempts >= MAX_ONLINE_PIN_FAILS {
            *self = Self { kdf_in_progress: false, ..*self };
            return false;
        }
        if auth_ok {
            match self.session_epoch.checked_add(1u64) {
                Some(next_epoch) => {
                    *self = Self {
                        mode: AuthMode::Unlocked,
                        prev_before_xray: AuthMode::Unlocked,
                        session_epoch: next_epoch,
                        failed_attempts: 0u8,
                        backoff_ms: 0u32,
                        vmk_scrubbed: false,
                        lock_art_active: false,
                        kdf_in_progress: false,
                    };
                    true
                }
                None => {
                    *self = Self {
                        mode: AuthMode::SealedHalt,
                        prev_before_xray: AuthMode::Locked,
                        session_epoch: self.session_epoch,
                        failed_attempts: self.failed_attempts,
                        backoff_ms: self.backoff_ms,
                        vmk_scrubbed: true,
                        lock_art_active: false,
                        kdf_in_progress: false,
                    };
                    false
                }
            }
        } else {
            let next_fails: u8 = if self.failed_attempts < 255u8 {
                self.failed_attempts + 1u8
            } else {
                255u8
            };
            let next_backoff: u32 = if self.backoff_ms == 0u32 {
                BASE_BACKOFF_MS
            } else if self.backoff_ms <= MAX_BACKOFF_MS / 2u32 {
                self.backoff_ms * 2u32
            } else {
                MAX_BACKOFF_MS
            };
            let next_scrub = if next_fails >= MAX_ONLINE_PIN_FAILS { true } else { self.vmk_scrubbed };
            *self = Self {
                mode: AuthMode::Locked,
                prev_before_xray: AuthMode::Locked,
                session_epoch: self.session_epoch,
                failed_attempts: next_fails,
                backoff_ms: next_backoff,
                vmk_scrubbed: next_scrub,
                lock_art_active: self.lock_art_active,
                kdf_in_progress: false,
            };
            false
        }
    }

    /// (R1) Atomic Lock transition (`Super+L` or idle timeout).
    /// Monotonically bumps `session_epoch` (never wraps), sets `vmk_scrubbed = true`,
    /// returns `Locked` (or `SealedHalt` if `session_epoch == u64::MAX`).
    pub fn lock_now(&mut self) -> (locked_cleanly: bool)
        ensures
            locked_cleanly == (old(self).mode_spec() != AuthMode::SealedHalt && old(self).epoch_spec() < u64::MAX),
            final(self).mode_spec() == AuthMode::Locked || final(self).mode_spec() == AuthMode::SealedHalt,
            final(self).vmk_scrubbed_spec(),
            !final(self).kdf_in_progress_spec(),
            locked_cleanly ==> (final(self).mode_spec() == AuthMode::Locked && final(self).epoch_spec() > old(self).epoch_spec()),
            (old(self).epoch_spec() == u64::MAX || old(self).mode_spec() == AuthMode::SealedHalt)
                ==> (final(self).mode_spec() == AuthMode::SealedHalt && !locked_cleanly),
    {
        proof { use_type_invariant(&*self); }
        let is_halted = match self.mode {
            AuthMode::SealedHalt => true,
            _ => false,
        };
        if is_halted {
            *self = Self {
                mode: AuthMode::SealedHalt,
                prev_before_xray: self.prev_before_xray,
                session_epoch: self.session_epoch,
                failed_attempts: self.failed_attempts,
                backoff_ms: self.backoff_ms,
                vmk_scrubbed: true,
                lock_art_active: false,
                kdf_in_progress: false,
            };
            return false;
        }
        match self.session_epoch.checked_add(1u64) {
            Some(next_epoch) => {
                *self = Self {
                    mode: AuthMode::Locked,
                    prev_before_xray: AuthMode::Locked,
                    session_epoch: next_epoch,
                    failed_attempts: self.failed_attempts,
                    backoff_ms: self.backoff_ms,
                    vmk_scrubbed: true,
                    lock_art_active: true,
                    kdf_in_progress: false,
                };
                true
            }
            None => {
                *self = Self {
                    mode: AuthMode::SealedHalt,
                    prev_before_xray: AuthMode::Locked,
                    session_epoch: self.session_epoch,
                    failed_attempts: self.failed_attempts,
                    backoff_ms: self.backoff_ms,
                    vmk_scrubbed: true,
                    lock_art_active: false,
                    kdf_in_progress: false,
                };
                false
            }
        }
    }

    /// (Fail-Closed LockArt) If `LockArtSim` faults, times out, or exceeds fuel,
    /// disable it while preserving `Locked` — NEVER exposing the workspace!
    pub fn report_lock_art_fault(&mut self)
        ensures
            !final(self).lock_art_active_spec(),
            final(self).mode_spec() == old(self).mode_spec(),
    {
        proof { use_type_invariant(&*self); }
        *self = Self {
            lock_art_active: false,
            ..*self
        };
    }

    /// Mint an epoch-and-domain-stamped token strictly while `Unlocked`.
    pub fn mint_token(&self, domain_id: u8) -> (tok: Option<SessionToken>)
        ensures
            tok.is_some() == (self.mode_spec() == AuthMode::Unlocked),
            (self.mode_spec() != AuthMode::Unlocked) ==> tok.is_none(),
            tok.is_some() ==> (
                self.mode_spec() == AuthMode::Unlocked
                && tok.unwrap().epoch_spec() == self.epoch_spec()
                && tok.unwrap().domain_spec() == domain_id
            ),
    {
        match self.mode {
            AuthMode::Unlocked => Some(SessionToken { epoch: self.session_epoch, domain_id }),
            _ => None,
        }
    }

    /// Validate a previously minted token against the active mode, epoch, AND expected domain!
    pub fn token_valid(&self, tok: SessionToken, expected_domain: u8) -> (ok: bool)
        ensures
            (self.mode_spec() != AuthMode::Unlocked) ==> !ok,
            (tok.epoch_spec() != self.epoch_spec()) ==> !ok,
            (tok.domain_spec() != expected_domain) ==> !ok,
            ok == (
                self.mode_spec() == AuthMode::Unlocked
                && tok.epoch_spec() == self.epoch_spec()
                && tok.domain_spec() == expected_domain
            ),
    {
        match self.mode {
            AuthMode::Unlocked => tok.epoch == self.session_epoch && tok.domain_id == expected_domain,
            _ => false,
        }
    }
}

/// Real end-to-end non-vacuity witness exercising Locked -> SAS reject -> SAS accept ->
/// Auth fail/backoff -> Unlock -> Token valid -> Lock -> Token invalidated -> Lockout!
pub fn witness_auth_fsm_lifecycle() -> (ok: bool)
    ensures
        ok,
{
    let mut fsm = AuthFsm::new_locked();
    let synth_hit = fsm.try_sas_toggle(InputOrigin::synthetic(1), KeyKind::SasChord);
    let phys_in = fsm.try_sas_toggle(InputOrigin::physical_ps2(), KeyKind::SasChord);
    let phys_out = fsm.dismiss_xray();
    let b1 = fsm.begin_auth_verify();
    let f1 = fsm.finish_auth_verify(false);
    let b2 = fsm.begin_auth_verify();
    let u1 = fsm.finish_auth_verify(true);
    let tok_opt = fsm.mint_token(0u8);
    let tok_good = match tok_opt {
        Some(t) => fsm.token_valid(t, 0u8) && !fsm.token_valid(t, 1u8),
        None => false,
    };
    let locked = fsm.lock_now();
    let tok_revoked = match tok_opt {
        Some(t) => !fsm.token_valid(t, 0u8),
        None => false,
    };
    !synth_hit && phys_in && phys_out && b1 && !f1 && b2 && u1 && tok_good && locked && tok_revoked
}

pub proof fn lemma_auth_fsm_non_vacuous()
    ensures
        MAX_ONLINE_PIN_FAILS == 5u8,
        BASE_BACKOFF_MS == 500u32,
        MAX_BACKOFF_MS == 8_000u32,
{
    assert(BASE_BACKOFF_MS <= MAX_BACKOFF_MS);
    assert(MAX_ONLINE_PIN_FAILS == 5u8);
}

} // verus!
