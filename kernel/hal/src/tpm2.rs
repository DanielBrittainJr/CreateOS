//! Layer 1 HAL — Verified TPM 2.0 CRB MMIO Driver & Anti-Evil-Maid Attestation (`+0` asm!).
//!
//! Operates strictly on the `MemType::Uc`-mapped TCG TPM 2.0 CRB aperture (`0xFED4_0000..0xFED4_5000`)
//! validated by Verus `boot_parse_v2::is_valid_tpm2_crb_config` and driven by Verus `tpm2_aem`.
//!
//! Phase 4 Hardening:
//!   - Evicted zero-MMIO wire loopback self-test (`912 B`) to `#![forbid(unsafe_code)]` `kernel_prod_core`.
//!   - Validates ACPI `tpm2_start_method == 7` (TCG CRB) and `tpm2_ctrl_area == 0xFED4_0040` BEFORE
//!     writing any CRB MMIO register (refuses FIFO `6` or unknown methods fail-closed).
//!   - Reads hardware `CRB_CTRL_CMD_LADDR`/`HADDR` (`0x5C`/`0x60`) and `CRB_CTRL_RSP_ADDR` (`0x68`/`0x6C`),
//!     verifies both lie inside `[0xFED4_0000, 0xFED4_5000)` via Verus `is_valid_tpm2_crb_config`, and
//!     executes read-only `TPM2_GetCapability(PT_FIXED)` + `TPM2_PCR_Read(PCR 0, 2, 4, 7)`.
//!   - The SOLE module in CreateOS permitted to call `AemSealState::from_verified_aem`.

use core::cell::UnsafeCell;
use core::ptr;

use boot_parse_v2::{is_valid_tpm2_crb_config, TPM2_CRB_CTRL_AREA_STD, TPM2_METHOD_CRB};
use tpm2_aem::{
    encode_get_capability, encode_pcr_read_0247, parse_crb_response_header, AemSealState,
    AemStatus, TPM2_RC_SUCCESS,
};

use crate::cpu::{cpu_pause, mfence};
use crate::secret::hal_explicit_zero;
use crate::types::BootInfo;

const TPM2_CRB_BASE: usize = 0xFED4_0000;
const CRB_LOC_STATE: usize = 0x00;
const CRB_LOC_CTRL: usize = 0x08;
const CRB_LOC_STS: usize = 0x0C;
const CRB_CTRL_REQ: usize = 0x40;
const CRB_CTRL_STS: usize = 0x44;
const CRB_CTRL_CANCEL: usize = 0x48;
const CRB_CTRL_START: usize = 0x4C;
const CRB_CTRL_CMD_LADDR: usize = 0x5C;
const CRB_CTRL_CMD_HADDR: usize = 0x60;
const CRB_CTRL_RSP_LADDR: usize = 0x68;
const CRB_CTRL_RSP_HADDR: usize = 0x6C;
const CRB_DATA_BUF_DEFAULT: u64 = 0xFED4_0080;
/// TCG PTP CRB Locality 0 valid + assigned + activeLocality==0 mask (`bit7 | bits4:2 | bit1`).
const CRB_LOC_STATE_LOC0_MASK: u32 = 0x9E;
const CRB_LOC_STATE_LOC0_VAL: u32 = 0x82;
/// TCG PTP `TPM_LOC_STS` bit 0 = `Granted` (bit 1 is `beenSeized`, normally `0`!).
const CRB_LOC_STS_GRANTED: u32 = 0x01;
const CRB_LOC_CTRL_REQUEST_ACCESS: u32 = 0x01;
const CRB_LOC_CTRL_RELINQUISH: u32 = 0x02;
const CRB_CTRL_REQ_CMD_READY: u32 = 0x01;
const CRB_CTRL_REQ_GO_IDLE: u32 = 0x02;
const CRB_CTRL_STS_ERROR: u32 = 0x01;
const CRB_CTRL_STS_IDLE: u32 = 0x02;
const CRB_POLL_LIMIT: u32 = 1_000_000;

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
    pub crb_method_valid: bool,
    pub crb_ready: bool,
    pub crb_fail_stage: u8,
    pub status: AemStatus,
    pub aem_verified: bool,
    pub hw_cap_rc: u32,
    pub pcr_read_rc: u32,
    pub pcr_read_ok: bool,
    pub pcr0_prefix: u32,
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
unsafe fn crb_release_idle() {
    crb_write32(CRB_CTRL_REQ, CRB_CTRL_REQ_GO_IDLE);
    crb_write32(CRB_LOC_CTRL, CRB_LOC_CTRL_RELINQUISH);
    let _ = crb_read32(CRB_LOC_STATE);
}

#[inline(never)]
unsafe fn crb_wait_mask(off: usize, mask: u32, want: u32) -> bool {
    let mut tries = 0u32;
    while tries < CRB_POLL_LIMIT {
        if (crb_read32(off) & mask) == want {
            return true;
        }
        cpu_pause();
        tries = tries.wrapping_add(1);
    }
    (crb_read32(off) & mask) == want
}

#[inline(never)]
unsafe fn crb_submit_cmd(cmd: &[u8], resp_out: &mut [u8]) -> Result<usize, u8> {
    let clen = cmd.len();
    let rcap = resp_out.len();
    if clen < 10 || clen > 256 || rcap < 10 {
        return Err(5);
    }
    // 1. Request Locality 0 per TCG PTP CRB: wait for `LOC_STATE` (valid + assigned + activeLoc==0)
    //    AND `LOC_STS.Granted == 1` (never require `beenSeized` bit 1!).
    crb_write32(CRB_LOC_CTRL, CRB_LOC_CTRL_REQUEST_ACCESS);
    let mut loc_ok = false;
    let mut tries = 0u32;
    while tries < CRB_POLL_LIMIT {
        if (crb_read32(CRB_LOC_STATE) & CRB_LOC_STATE_LOC0_MASK) == CRB_LOC_STATE_LOC0_VAL
            && (crb_read32(CRB_LOC_STS) & CRB_LOC_STS_GRANTED) == CRB_LOC_STS_GRANTED
        {
            loc_ok = true;
            break;
        }
        cpu_pause();
        tries = tries.wrapping_add(1);
    }
    if !loc_ok {
        return Err(1);
    }
    // 2. Wake TPM from Idle -> Command Ready and confirm no `tpmSts` error or stuck `tpmIdle`
    crb_write32(CRB_CTRL_REQ, CRB_CTRL_REQ_CMD_READY);
    let mut ready_ok = false;
    tries = 0u32;
    while tries < CRB_POLL_LIMIT {
        let req = crb_read32(CRB_CTRL_REQ);
        let sts = crb_read32(CRB_CTRL_STS);
        if (req & CRB_CTRL_REQ_CMD_READY) == 0 && (sts & (CRB_CTRL_STS_ERROR | CRB_CTRL_STS_IDLE)) == 0 {
            ready_ok = true;
            break;
        }
        cpu_pause();
        tries = tries.wrapping_add(1);
    }
    if !ready_ok {
        crb_write32(CRB_LOC_CTRL, CRB_LOC_CTRL_RELINQUISH);
        return Err(2);
    }
    // 3. Validate hardware CRB command/response buffer addresses strictly inside UC [0xFED4_0000, 0xFED4_5000)!
    let hw_cmd_pa = (crb_read32(CRB_CTRL_CMD_LADDR) as u64)
        | ((crb_read32(CRB_CTRL_CMD_HADDR) as u64) << 32);
    let hw_rsp_pa = (crb_read32(CRB_CTRL_RSP_LADDR) as u64)
        | ((crb_read32(CRB_CTRL_RSP_HADDR) as u64) << 32);
    let cmd_pa = if hw_cmd_pa == 0 { CRB_DATA_BUF_DEFAULT } else { hw_cmd_pa };
    let rsp_pa = if hw_rsp_pa == 0 { CRB_DATA_BUF_DEFAULT } else { hw_rsp_pa };
    if !is_valid_tpm2_crb_config(TPM2_METHOD_CRB, TPM2_CRB_CTRL_AREA_STD, cmd_pa, rsp_pa) {
        crb_release_idle();
        return Err(3);
    }
    // 4. Copy command into verified CRB command buffer, clear stale CANCEL, & ring START
    let cmd_ptr = cmd_pa as *mut u8;
    let src_ptr = cmd.as_ptr();
    let mut i = 0usize;
    while i < clen {
        ptr::write_volatile(cmd_ptr.add(i), *src_ptr.add(i));
        i = i.wrapping_add(1);
    }
    mfence();
    crb_write32(CRB_CTRL_CANCEL, 0u32);
    crb_write32(CRB_CTRL_START, 1u32);
    if !crb_wait_mask(CRB_CTRL_START, 1u32, 0u32) || (crb_read32(CRB_CTRL_STS) & CRB_CTRL_STS_ERROR) != 0 {
        crb_release_idle();
        return Err(4);
    }
    // 5. Read 10-byte response header from verified CRB response buffer, validate bounds, copy payload
    let rsp_ptr = rsp_pa as *const u8;
    let b2 = ptr::read_volatile(rsp_ptr.add(2));
    let b3 = ptr::read_volatile(rsp_ptr.add(3));
    let b4 = ptr::read_volatile(rsp_ptr.add(4));
    let b5 = ptr::read_volatile(rsp_ptr.add(5));
    let resp_sz = u32::from_be_bytes([b2, b3, b4, b5]) as usize;
    if resp_sz < 10 || resp_sz > rcap || resp_sz > 256 {
        crb_release_idle();
        return Err(5);
    }
    let dst_ptr = resp_out.as_mut_ptr();
    let mut k = 0usize;
    while k < resp_sz {
        *dst_ptr.add(k) = ptr::read_volatile(rsp_ptr.add(k));
        k = k.wrapping_add(1);
    }
    crb_release_idle();
    Ok(resp_sz)
}

/// Probes ACPI `TPM2` + CRB MMIO (`0xFED4_0000` `UC`), validates `start_method == 7` & `ctrl_area == 0xFED4_0040`
/// via Verus `boot_parse_v2`, runs read-only `TPM2_GetCapability` + `TPM2_PCR_Read(0, 2, 4, 7)` on real silicon,
/// and constructs the sealed `AemSealState` honestly (`DegradedNoTpm` when absent or non-CRB).
#[inline(never)]
pub(crate) unsafe fn probe_and_attest_tpm2_aem(info: &BootInfo, disk_epoch: u64) -> Tpm2AemReport {
    let crb_method_valid = info.tpm2_present
        && is_valid_tpm2_crb_config(
            info.tpm2_start_method,
            info.tpm2_ctrl_area,
            CRB_DATA_BUF_DEFAULT,
            CRB_DATA_BUF_DEFAULT,
        );
    if !crb_method_valid {
        let st = AemSealState::from_verified_aem(
            false,
            false,
            0xFFFF_FFFF,
            0xFFFF_FFFF,
            0,
            disk_epoch,
        );
        return Tpm2AemReport {
            acpi_present: info.tpm2_present,
            crb_method_valid: false,
            crb_ready: false,
            crb_fail_stage: 0,
            status: st.status(),
            aem_verified: st.is_aem_verified(),
            hw_cap_rc: 0xFFFF_FFFF,
            pcr_read_rc: 0xFFFF_FFFF,
            pcr_read_ok: false,
            pcr0_prefix: 0,
        };
    }

    // Bare-metal hardware TPM 2.0 CRB probe (read-only GetCapability + PCR_Read(0, 2, 4, 7))
    let buf = &mut *TPM2_SCRATCH.buf.get();
    hal_explicit_zero(buf.as_mut_ptr(), 256);
    let mut resp = [0u8; 256];
    let mut crb_ready = false;
    let mut crb_fail_stage = 0u8;
    let mut hw_cap_rc = 0xFFFF_FFFFu32;
    let mut pcr_read_rc = 0xFFFF_FFFFu32;
    let mut pcr_read_ok = false;
    let mut pcr0_prefix = 0u32;

    if let Some(len) = encode_get_capability(buf, 6, 0x100, 1) {
        match crb_submit_cmd(&buf[..len], &mut resp) {
            Ok(rlen) => {
                if let Some(hdr) = parse_crb_response_header(&resp[..rlen]) {
                    hw_cap_rc = hdr.rc;
                    crb_ready = hdr.rc == TPM2_RC_SUCCESS;
                    if !crb_ready {
                        crb_fail_stage = 6;
                    }
                } else {
                    crb_fail_stage = 5;
                }
            }
            Err(st_err) => {
                crb_fail_stage = st_err;
            }
        }
    }
    if crb_ready {
        hal_explicit_zero(buf.as_mut_ptr(), 256);
        hal_explicit_zero(resp.as_mut_ptr(), 256);
        if let Some(len) = encode_pcr_read_0247(buf) {
            match crb_submit_cmd(&buf[..len], &mut resp) {
                Ok(rlen) => {
                    if let Some(hdr) = parse_crb_response_header(&resp[..rlen]) {
                        pcr_read_rc = hdr.rc;
                        pcr_read_ok = hdr.rc == TPM2_RC_SUCCESS && rlen >= 34;
                        if pcr_read_ok {
                            pcr0_prefix = u32::from_be_bytes([resp[30], resp[31], resp[32], resp[33]]);
                        } else {
                            crb_fail_stage = 7;
                        }
                    } else {
                        crb_fail_stage = 7;
                    }
                }
                Err(_) => {
                    crb_fail_stage = 7;
                }
            }
        }
    }
    hal_explicit_zero(buf.as_mut_ptr(), 256);
    hal_explicit_zero(resp.as_mut_ptr(), 256);

    // Without a provisioned persistent AEM NV/seal handle yet, unseal_rc stays non-zero so bare-metal
    // honestly reports HardwareTpm2PolicyMismatch (never fakes `aem_verified = true`).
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
        crb_method_valid: true,
        crb_ready,
        crb_fail_stage,
        status: st.status(),
        aem_verified: st.is_aem_verified(),
        hw_cap_rc,
        pcr_read_rc,
        pcr_read_ok,
        pcr0_prefix,
    }
}
