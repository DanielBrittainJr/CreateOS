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
use sha256::{digest_to_be_bytes, sha256_bytes};
use tpm2_aem::{
    encode_flush_context, encode_get_capability, encode_nv_read,
    encode_pcr_read_0247, encode_policy_pcr_0247, encode_start_auth_session, encode_unseal,
    parse_crb_response_header, parse_nv_read_u64_response, parse_pcr_read_0247_digests,
    parse_start_auth_session_response, parse_unseal_response, AemSealState, AemStatus,
    TPM2_AEM_SEAL_HANDLE, TPM2_NV_COUNTER_INDEX, TPM2_RC_SUCCESS,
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

#[repr(C)]
struct Tpm2WorkArea {
    cmd: [u8; 256],
    resp: [u8; 256],
    pcr128: [u8; 128],
    pcr_digest: [u8; 32],
    unsealed: [u8; 32],
}

struct Tpm2ScratchCell {
    work: UnsafeCell<Tpm2WorkArea>,
}
unsafe impl Sync for Tpm2ScratchCell {}

static TPM2_SCRATCH: Tpm2ScratchCell = Tpm2ScratchCell {
    work: UnsafeCell::new(Tpm2WorkArea {
        cmd: [0u8; 256],
        resp: [0u8; 256],
        pcr128: [0u8; 128],
        pcr_digest: [0u8; 32],
        unsealed: [0u8; 32],
    }),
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
    pub nv_read_rc: u32,
    pub nv_counter: u64,
    pub policy_rc: u32,
    pub unseal_rc: u32,
}

#[inline(always)]
unsafe fn crb_read32(off: usize) -> u32 {
    ptr::read_volatile((TPM2_CRB_BASE + off) as *const u32)
}

#[inline(never)]
unsafe fn crb_write32(off: usize, val: u32) {
    ptr::write_volatile((TPM2_CRB_BASE + off) as *mut u32, val);
    mfence();
}

#[inline(never)]
unsafe fn crb_wipe_and_release(cmd_ptr: *mut u8, clen: usize, rsp_ptr: *mut u8, rlen: usize) {
    hal_explicit_zero(cmd_ptr, clen);
    if rlen > 0 {
        hal_explicit_zero(rsp_ptr, rlen);
    }
    mfence();
    crb_release_idle();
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
        i = core::hint::black_box(i.wrapping_add(1));
    }
    mfence();
    crb_write32(CRB_CTRL_CANCEL, 0u32);
    crb_write32(CRB_CTRL_START, 1u32);
    if !crb_wait_mask(CRB_CTRL_START, 1u32, 0u32) || (crb_read32(CRB_CTRL_STS) & CRB_CTRL_STS_ERROR) != 0 {
        crb_wipe_and_release(cmd_ptr, clen, cmd_ptr, 0);
        return Err(4);
    }
    // 5. Read 10-byte response header from verified CRB response buffer, validate bounds, copy payload
    let rsp_ptr = rsp_pa as *mut u8;
    let b2 = ptr::read_volatile(rsp_ptr.add(2));
    let b3 = ptr::read_volatile(rsp_ptr.add(3));
    let b4 = ptr::read_volatile(rsp_ptr.add(4));
    let b5 = ptr::read_volatile(rsp_ptr.add(5));
    let resp_sz = u32::from_be_bytes([b2, b3, b4, b5]) as usize;
    if resp_sz < 10 || resp_sz > rcap || resp_sz > 256 {
        crb_wipe_and_release(cmd_ptr, clen, rsp_ptr, 256);
        return Err(5);
    }
    let dst_ptr = resp_out.as_mut_ptr();
    let mut k = 0usize;
    while k < resp_sz {
        *dst_ptr.add(k) = ptr::read_volatile(rsp_ptr.add(k));
        k = core::hint::black_box(k.wrapping_add(1));
    }
    // Wipe hardware CRB command + response MMIO RAM (prevents TPM2_Unseal plaintext residue!)
    crb_wipe_and_release(cmd_ptr, clen, rsp_ptr, resp_sz);
    Ok(resp_sz)
}

#[inline(never)]
unsafe fn crb_run_step(w: &mut Tpm2WorkArea, enc_len: Option<usize>) -> Result<(usize, u32), u8> {
    let len = match enc_len {
        Some(l) if l <= w.cmd.len() => l,
        _ => return Err(5),
    };
    hal_explicit_zero(w.resp.as_mut_ptr(), 256);
    let rlen = crb_submit_cmd(core::slice::from_raw_parts(w.cmd.as_ptr(), len), &mut w.resp)?;
    let rlen = rlen.min(w.resp.len());
    match parse_crb_response_header(core::slice::from_raw_parts(w.resp.as_ptr(), rlen)) {
        Some(hdr) => Ok((rlen, hdr.rc)),
        None => Err(5),
    }
}

/// Probes ACPI `TPM2` + CRB MMIO (`0xFED4_0000` `UC`), validates `start_method == 7` & `ctrl_area == 0xFED4_0040`
/// via Verus `boot_parse_v2`, executes live `TPM2_GetCapability` + `TPM2_PCR_Read(0, 2, 4, 7)` +
/// `TPM2_NV_Read(0x0140_0020)` + `TPM2_StartAuthSession` + `TPM2_PolicyPCR(0, 2, 4, 7)` +
/// `TPM2_Unseal(0x8100_0020)` + `TPM2_FlushContext`, and constructs `AemSealState` from real hardware RCs.
#[inline(never)]
pub(crate) unsafe fn probe_and_attest_tpm2_aem(info: &BootInfo, disk_epoch: u64) -> Tpm2AemReport {
    let mut rep = Tpm2AemReport {
        acpi_present: info.tpm2_present,
        crb_method_valid: false,
        crb_ready: false,
        crb_fail_stage: 0,
        status: AemStatus::DegradedNoTpm,
        aem_verified: false,
        hw_cap_rc: 0xFFFF_FFFF,
        pcr_read_rc: 0xFFFF_FFFF,
        pcr_read_ok: false,
        pcr0_prefix: 0,
        nv_read_rc: 0xFFFF_FFFF,
        nv_counter: 0,
        policy_rc: 0xFFFF_FFFF,
        unseal_rc: 0xFFFF_FFFF,
    };
    let crb_method_valid = info.tpm2_present
        && is_valid_tpm2_crb_config(
            info.tpm2_start_method,
            info.tpm2_ctrl_area,
            CRB_DATA_BUF_DEFAULT,
            CRB_DATA_BUF_DEFAULT,
        );
    if crb_method_valid {
        rep.crb_method_valid = true;

        let w = &mut *TPM2_SCRATCH.work.get();
        hal_explicit_zero(w as *mut Tpm2WorkArea as *mut u8, core::mem::size_of::<Tpm2WorkArea>());

        let l0 = encode_get_capability(&mut w.cmd, 6, 0x100, 1);
        match crb_run_step(w, l0) {
            Ok((_, rc)) => {
                rep.hw_cap_rc = rc;
                rep.crb_ready = rc == TPM2_RC_SUCCESS;
                if !rep.crb_ready { rep.crb_fail_stage = 6; }
            }
            Err(e) => rep.crb_fail_stage = e,
        }
        if rep.crb_ready {
            let l1 = encode_pcr_read_0247(&mut w.cmd);
            match crb_run_step(w, l1) {
                Ok((rlen, rc)) => {
                    rep.pcr_read_rc = rc;
                    rep.pcr_read_ok = parse_pcr_read_0247_digests(
                        core::slice::from_raw_parts(w.resp.as_ptr(), rlen.min(256)),
                        &mut w.pcr128,
                    );
                    if rep.pcr_read_ok {
                        rep.pcr0_prefix = u32::from_be_bytes([w.pcr128[0], w.pcr128[1], w.pcr128[2], w.pcr128[3]]);
                        w.pcr_digest = digest_to_be_bytes(&sha256_bytes(&w.pcr128));
                    } else {
                        rep.crb_fail_stage = 7;
                    }
                }
                Err(_) => rep.crb_fail_stage = 7,
            }
            let l2 = encode_nv_read(&mut w.cmd, TPM2_NV_COUNTER_INDEX, 8);
            if let Ok((rlen, rc)) = crb_run_step(w, l2) {
                rep.nv_read_rc = rc;
                if let Some(v) = parse_nv_read_u64_response(
                    core::slice::from_raw_parts(w.resp.as_ptr(), rlen.min(256)),
                ) {
                    rep.nv_counter = v;
                }
            }
        }
        if rep.crb_ready && rep.pcr_read_ok {
            let l3 = encode_start_auth_session(&mut w.cmd, &w.pcr_digest);
            if let Ok((rlen, _)) = crb_run_step(w, l3) {
                if let Some(sh) = parse_start_auth_session_response(
                    core::slice::from_raw_parts(w.resp.as_ptr(), rlen.min(256)),
                ) {
                    let l4 = encode_policy_pcr_0247(&mut w.cmd, sh, &w.pcr_digest);
                    if let Ok((_, prc)) = crb_run_step(w, l4) {
                        rep.policy_rc = prc;
                    }
                    if rep.policy_rc == TPM2_RC_SUCCESS {
                        let l5 = encode_unseal(&mut w.cmd, TPM2_AEM_SEAL_HANDLE, sh);
                        if let Ok((urlen, urc)) = crb_run_step(w, l5) {
                            let parsed = parse_unseal_response(
                                core::slice::from_raw_parts(w.resp.as_ptr(), urlen.min(256)),
                                &mut w.unsealed,
                            );
                            let mut nz = 0u8;
                            let mut ui = 0usize;
                            while ui < w.unsealed.len() {
                                nz |= w.unsealed[ui];
                                ui = core::hint::black_box(ui.wrapping_add(1));
                            }
                            rep.unseal_rc = if parsed && nz != 0 {
                                urc
                            } else if urc == TPM2_RC_SUCCESS {
                                0xFFFF_FFFE
                            } else {
                                urc
                            };
                        }
                    }
                    let l6 = encode_flush_context(&mut w.cmd, sh);
                    let _ = crb_run_step(w, l6);
                }
            }
        }
        hal_explicit_zero(w as *mut Tpm2WorkArea as *mut u8, core::mem::size_of::<Tpm2WorkArea>());
        crate::secret::hal_scrub_stack_below();
    }

    let st = AemSealState::from_verified_aem(
        crb_method_valid,
        rep.crb_ready,
        rep.policy_rc,
        rep.unseal_rc,
        rep.nv_counter,
        disk_epoch,
    );
    rep.status = st.status();
    rep.aem_verified = st.is_aem_verified();
    rep
}

/// Phase 16B: Safe raw CRB command transport for post-boot Layer-2 NV counter maintenance
/// (never mints `AemSealState`; strictly validates ACPI CRB config + UC aperture bounds).
#[inline(never)]
pub(crate) unsafe fn tpm2_crb_transact_checked(
    info: &BootInfo,
    cmd: &[u8],
    resp_out: &mut [u8],
) -> Result<usize, u8> {
    if !info.tpm2_present
        || !is_valid_tpm2_crb_config(
            info.tpm2_start_method,
            info.tpm2_ctrl_area,
            CRB_DATA_BUF_DEFAULT,
            CRB_DATA_BUF_DEFAULT,
        )
    {
        return Err(1);
    }
    let r = crb_submit_cmd(cmd, resp_out);
    crate::secret::hal_scrub_stack_below();
    r
}
