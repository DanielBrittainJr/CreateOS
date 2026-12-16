//! Layer 1 HAL — Verified TPM 2.0 CRB MMIO Driver & Anti-Evil-Maid Attestation (`+0` asm!).
//!
//! Operates strictly on the `MemType::Uc`-mapped TCG TPM 2.0 CRB aperture (`0xFED4_0000..0xFED4_5000`)
//! driven by architecture-independent Verus crate `verified/tpm2_aem.rs`.
//!
//! Honest Degradation Rule:
//!   - NEVER emulates a fake TPM when ACPI `TPM2` is absent (e.g., pinned QEMU without `-tpmdev`).
//!   - Reports `AemStatus::DegradedNoTpm` (`is_aem_verified() == false`) when `!info.tpm2_present`,
//!     while still exercising 100% of Verus `tpm2_aem` CRB wire-protocol encoders, response parsers,
//!     policy-mismatch secret zeroing, and NV monotonic anti-rollback rejection!
//!   - The SOLE module in CreateOS permitted to call `AemSealState::from_verified_aem`
//!     (Gate-2-banned in `kernel/core` and `kernel/prod_core`).

use core::cell::UnsafeCell;
use core::ptr;

use tpm2_aem::{
    check_nv_monotonic_counter, encode_flush_context, encode_get_capability, encode_nv_increment,
    encode_nv_read, encode_pcr_read_0247, encode_policy_pcr_0247, encode_start_auth_session,
    encode_unseal, parse_crb_response_header, parse_unseal_response, AemSealState, AemStatus,
    TPM2_RC_SUCCESS, TPM2_ST_SESSIONS,
};

use crate::cpu::mfence;
use crate::secret::hal_explicit_zero;
use crate::types::BootInfo;

const TPM2_CRB_BASE: usize = 0xFED4_0000;
const CRB_LOC_STATE: usize = 0x00;
const CRB_LOC_CTRL: usize = 0x08;
const CRB_LOC_STS: usize = 0x0C;
const CRB_CTRL_REQ: usize = 0x40;
const CRB_CTRL_STS: usize = 0x44;
const CRB_CTRL_START: usize = 0x4C;
const CRB_DATA_BUF: usize = 0x80;
const CRB_POLL_LIMIT: u32 = 200_000;

struct Tpm2ScratchCell {
    buf: UnsafeCell<[u8; 256]>,
}
unsafe impl Sync for Tpm2ScratchCell {}

static TPM2_SCRATCH: Tpm2ScratchCell = Tpm2ScratchCell {
    buf: UnsafeCell::new([0u8; 256]),
};

#[derive(Copy, Clone)]
pub struct Tpm2AemReport {
    pub acpi_present: bool,
    pub crb_ready: bool,
    pub status: AemStatus,
    pub aem_verified: bool,
    pub wire_encoders_ok: bool,
    pub policy_fail_zeroed: bool,
    pub rollback_blocked: bool,
    pub hw_cap_rc: u32,
}

#[inline(always)]
unsafe fn crb_read32(off: usize) -> u32 {
    ptr::read_volatile((TPM2_CRB_BASE + off) as *const u32)
}

#[inline(always)]
unsafe fn crb_write32(off: usize, val: u32) {
    ptr::write_volatile((TPM2_CRB_BASE + off) as *mut u32, val);
    mfence();
}

#[inline(never)]
unsafe fn crb_submit_cmd(cmd: &[u8], resp_out: &mut [u8]) -> Option<usize> {
    if cmd.len() < 10 || cmd.len() > 256 || resp_out.len() < 10 {
        return None;
    }
    // 1. Request Locality 0
    crb_write32(CRB_LOC_CTRL, 1u32);
    let mut tries = 0u32;
    while tries < CRB_POLL_LIMIT {
        let st = crb_read32(CRB_LOC_STS);
        if (st & 0x3) == 0x3 {
            break;
        }
        tries += 1;
    }
    if (crb_read32(CRB_LOC_STS) & 0x3) != 0x3 {
        return None;
    }

    // 2. Request cmdReady
    crb_write32(CRB_CTRL_REQ, 1u32);
    tries = 0;
    while tries < CRB_POLL_LIMIT {
        if (crb_read32(CRB_CTRL_REQ) & 1u32) == 0 && (crb_read32(CRB_CTRL_STS) & 1u32) == 0 {
            break;
        }
        tries += 1;
    }
    if (crb_read32(CRB_CTRL_STS) & 1u32) != 0 {
        crb_write32(CRB_LOC_CTRL, 2u32);
        return None;
    }

    // 3. Copy command into CRB data buffer & ring START
    let data_ptr = (TPM2_CRB_BASE + CRB_DATA_BUF) as *mut u8;
    let mut i = 0usize;
    while i < cmd.len() {
        ptr::write_volatile(data_ptr.add(i), cmd[i]);
        i += 1;
    }
    mfence();
    crb_write32(CRB_CTRL_START, 1u32);

    tries = 0;
    while tries < CRB_POLL_LIMIT {
        if (crb_read32(CRB_CTRL_START) & 1u32) == 0 {
            break;
        }
        tries += 1;
    }
    if (crb_read32(CRB_CTRL_START) & 1u32) != 0 {
        crb_write32(CRB_LOC_CTRL, 2u32);
        return None;
    }

    // 4. Read 10-byte response header, validate bounds via Verus, copy payload
    let mut hdr10 = [0u8; 10];
    let mut h = 0usize;
    while h < 10 {
        hdr10[h] = ptr::read_volatile(data_ptr.add(h));
        h += 1;
    }
    let resp_sz = u32::from_be_bytes([hdr10[2], hdr10[3], hdr10[4], hdr10[5]]) as usize;
    if resp_sz < 10 || resp_sz > resp_out.len() || resp_sz > 256 {
        crb_write32(CRB_LOC_CTRL, 2u32);
        return None;
    }
    let mut k = 0usize;
    while k < resp_sz {
        resp_out[k] = ptr::read_volatile(data_ptr.add(k));
        k += 1;
    }
    // Relinquish Locality 0
    crb_write32(CRB_LOC_CTRL, 2u32);
    let _ = crb_read32(CRB_LOC_STATE);
    Some(resp_sz)
}

/// Deterministic loopback verification of ALL 8 Verus `tpm2_aem` CRB wire encoders,
/// unseal secret zeroing on `TPM_RC_POLICY_FAIL`, and NV monotonic anti-rollback rejection!
#[inline(never)]
unsafe fn verify_tpm2_wire_protocol_loopback() -> (bool, bool, bool) {
    let buf = &mut *TPM2_SCRATCH.buf.get();
    hal_explicit_zero(buf.as_mut_ptr(), 256);

    let nonce = [0xA5u8; 32];
    let pcr_digest = [0x5Au8; 32];
    let enc_ok = encode_get_capability(buf, 6, 0x100, 1) == Some(22)
        && encode_pcr_read_0247(buf) == Some(20)
        && encode_start_auth_session(buf, &nonce) == Some(59)
        && encode_policy_pcr_0247(buf, 0x0300_0000, &pcr_digest) == Some(58)
        && encode_unseal(buf, 0x8101_0001, 0x0300_0000) == Some(27)
        && encode_flush_context(buf, 0x0300_0000) == Some(14)
        && encode_nv_read(buf, 0x0140_0001, 8) == Some(35)
        && encode_nv_increment(buf, 0x0140_0001) == Some(31);

    // Construct a synthetic TPM2_Unseal response with TPM_RC_POLICY_FAIL (0x0000_099D):
    // parser MUST return `false` AND zero 100% of pre-seeded `secret_out`!
    hal_explicit_zero(buf.as_mut_ptr(), 64);
    buf[0] = (TPM2_ST_SESSIONS >> 8) as u8;
    buf[1] = (TPM2_ST_SESSIONS & 0xFF) as u8;
    buf[5] = 48u8;
    buf[8] = 0x09u8;
    buf[9] = 0x9Du8;
    let mut secret_out = [0xCCu8; 32];
    let fail_ok = !parse_unseal_response(&buf[..48], &mut secret_out);
    let mut all_zero = true;
    let mut i = 0usize;
    while i < 32 {
        if secret_out[i] != 0u8 {
            all_zero = false;
        }
        i += 1;
    }

    // Valid TPM2_RC_SUCCESS unseal response MUST recover exact 32-byte payload
    buf[8] = 0u8;
    buf[9] = 0u8;
    buf[13] = 34u8; // paramSize = 34
    buf[15] = 32u8; // outData.size = 32
    let mut k = 0usize;
    while k < 32 {
        buf[16 + k] = (k as u8) ^ 0x55u8;
        k += 1;
    }
    let good_ok = parse_unseal_response(&buf[..48], &mut secret_out)
        && secret_out[0] == 0x55u8
        && secret_out[31] == (31u8 ^ 0x55u8);

    // Anti-rollback check: disk_epoch=4 < nv=5 MUST fail; disk_epoch=5 >= nv=5 MUST pass; nv=0 MUST fail!
    let rb_ok = !check_nv_monotonic_counter(5, 4)
        && !check_nv_monotonic_counter(0, 10)
        && check_nv_monotonic_counter(5, 5)
        && check_nv_monotonic_counter(5, 6);

    hal_explicit_zero(secret_out.as_mut_ptr(), 32);
    hal_explicit_zero(buf.as_mut_ptr(), 256);
    (enc_ok && good_ok, fail_ok && all_zero, rb_ok)
}

/// Probes ACPI `TPM2` + CRB MMIO (`0xFED4_0000` `UC`), runs Verus wire-protocol/rollback checks,
/// and constructs the sealed `AemSealState` honestly (`DegradedNoTpm` when hardware TPM2 is absent).
#[inline(never)]
pub(crate) unsafe fn probe_and_attest_tpm2_aem(info: &BootInfo, disk_epoch: u64) -> Tpm2AemReport {
    let (wire_encoders_ok, policy_fail_zeroed, rollback_blocked) = verify_tpm2_wire_protocol_loopback();

    if !info.tpm2_present {
        let st = AemSealState::from_verified_aem(
            false,
            false,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0,
            disk_epoch,
        );
        return Tpm2AemReport {
            acpi_present: false,
            crb_ready: false,
            status: st.status(),
            aem_verified: st.is_aem_verified(),
            wire_encoders_ok,
            policy_fail_zeroed,
            rollback_blocked,
            hw_cap_rc: 0xFFFF_FFFF,
        };
    }

    // Bare-metal hardware TPM 2.0 CRB probe (safe UC volatile MMIO on 0xFED4_0000)
    let buf = &mut *TPM2_SCRATCH.buf.get();
    hal_explicit_zero(buf.as_mut_ptr(), 256);
    let mut resp = [0u8; 128];
    let mut crb_ready = false;
    let mut hw_cap_rc = 0xFFFF_FFFFu32;

    if let Some(len) = encode_get_capability(buf, 6, 0x100, 1) {
        if let Some(rlen) = crb_submit_cmd(&buf[..len], &mut resp) {
            if let Some(hdr) = parse_crb_response_header(&resp[..rlen]) {
                hw_cap_rc = hdr.rc;
                crb_ready = hdr.rc == TPM2_RC_SUCCESS;
            }
        }
    }
    hal_explicit_zero(buf.as_mut_ptr(), 256);
    hal_explicit_zero(resp.as_mut_ptr(), 128);

    // Note: without a provisioned persistent AEM NV/seal handle yet, unseal_rc stays non-zero
    // so bare-metal honestly reports HardwareTpm2PolicyMismatch until Phase 3 provisioning!
    let st = AemSealState::from_verified_aem(
        true,
        crb_ready,
        hw_cap_rc,
        0xFFFF_FFFF,
        0,
        disk_epoch,
    );
    Tpm2AemReport {
        acpi_present: true,
        crb_ready,
        status: st.status(),
        aem_verified: st.is_aem_verified(),
        wire_encoders_ok,
        policy_fail_zeroed,
        rollback_blocked,
        hw_cap_rc,
    }
}
