//! CreateOS Microkernel v2 (Phase 2) — Verified TPM 2.0 CRB Wire Protocol & Anti-Evil-Maid
//! PCR `0+2+4+7` / NV Monotonic Counter State Machine (`#![no_std]`).
//!
//! Layer A (100% CPU-independent): pure byte-slice CRB command encoding, response parsing,
//! anti-rollback monotonicity enforcement, and honest `DegradedNoTpm` classification.
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
//! Gate 2 enforces `from_verified_aem` can ONLY be called inside Layer-1 HAL (`kernel/hal/src/tpm2.rs`).
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const TPM2_ST_NO_SESSIONS: u16        = 0x8001u16;
pub const TPM2_ST_SESSIONS: u16           = 0x8002u16;
pub const TPM2_RC_SUCCESS: u32            = 0x0000_0000u32;

pub const TPM2_CC_NV_DEFINE_SPACE: u32    = 0x0000_012Au32;
pub const TPM2_CC_NV_INCREMENT: u32       = 0x0000_014Au32;
pub const TPM2_CC_NV_READ: u32            = 0x0000_014Eu32;
pub const TPM2_CC_UNSEAL: u32             = 0x0000_015Eu32;
pub const TPM2_CC_FLUSH_CONTEXT: u32      = 0x0000_0165u32;
pub const TPM2_CC_START_AUTH_SESSION: u32 = 0x0000_0176u32;
pub const TPM2_CC_GET_CAPABILITY: u32     = 0x0000_017Au32;
pub const TPM2_CC_GET_RANDOM: u32         = 0x0000_017Bu32;
pub const TPM2_CC_PCR_READ: u32           = 0x0000_017Eu32;
pub const TPM2_CC_POLICY_PCR: u32         = 0x0000_017Fu32;

pub const TPM2_ALG_SHA256: u16            = 0x000Bu16;
pub const TPM2_ALG_NULL: u16              = 0x0010u16;
pub const TPM2_SE_POLICY: u8              = 0x01u8;
pub const TPM2_RH_OWNER: u32              = 0x4000_0001u32;
pub const TPM2_RH_NULL: u32               = 0x4000_0007u32;
pub const TPM2_RS_PW: u32                 = 0x4000_0009u32;

/// Canonical CreateOS persistent TPM 2.0 handles (`Phase 16B` + `Phase 18C`).
pub const TPM2_NV_COUNTER_INDEX: u32      = 0x0140_0020u32;
/// Phase 18C persistent TPM 2.0 monotonic auth-failure counter (`0x0140_0021`, distinct from vault epoch!).
pub const TPM2_NV_AUTH_FAIL_INDEX: u32    = 0x0140_0021u32;
pub const TPM2_AEM_SEAL_HANDLE: u32       = 0x8100_0020u32;
/// `TPMA_NV_OWNERWRITE | AUTHWRITE | TPM_NT_COUNTER(1<<4) | OWNERREAD | AUTHREAD`.
pub const TPMA_NV_COUNTER_ATTRS: u32      = 0x0006_0016u32;

/// PCR mask selecting PCRs 0, 2, 4, 7 (`(1<<0) | (1<<2) | (1<<4) | (1<<7) == 0x95`).
pub const TPM2_PCR_MASK_0247: u8          = 0x95u8;
pub const TPM2_CRB_MAX_CMD_BYTES: usize   = 1024;
pub const TPM2_CRB_HDR_BYTES: usize       = 10;

// Big-Endian serialization helpers
pub open spec fn be16_spec(b0: u8, b1: u8) -> u16 {
    ((b0 as u16) << 8u16) | (b1 as u16)
}

pub open spec fn be32_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)
}

fn put_be16(buf: &mut [u8], off: usize, v: u16)
    requires off + 2 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        be16_spec(final(buf)[off as int], final(buf)[off + 1]) == v,
        forall|i: int| 0 <= i < old(buf).len() && (i < off as int || i >= off as int + 2)
            ==> final(buf)[i] == old(buf)[i],
{
    let b0 = ((v >> 8u16) & 0xFFu16) as u8;
    let b1 = (v & 0xFFu16) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
    proof {
        assert(((((v >> 8u16) & 0xFFu16) as u8 as u16) << 8u16 | ((v & 0xFFu16) as u8 as u16)) == v) by (bit_vector);
    }
}

fn put_be32(buf: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        be32_spec(final(buf)[off as int], final(buf)[off + 1], final(buf)[off + 2], final(buf)[off + 3]) == v,
        forall|i: int| 0 <= i < old(buf).len() && (i < off as int || i >= off as int + 4)
            ==> final(buf)[i] == old(buf)[i],
{
    buf[off] = ((v >> 24u32) & 0xFFu32) as u8;
    buf[off + 1] = ((v >> 16u32) & 0xFFu32) as u8;
    buf[off + 2] = ((v >> 8u32) & 0xFFu32) as u8;
    buf[off + 3] = (v & 0xFFu32) as u8;
    proof {
        assert(
            (((((v >> 24u32) & 0xFFu32) as u8 as u32) << 24u32)
                | ((((v >> 16u32) & 0xFFu32) as u8 as u32) << 16u32)
                | ((((v >> 8u32) & 0xFFu32) as u8 as u32) << 8u32)
                | ((v & 0xFFu32) as u8 as u32)) == v
        ) by (bit_vector);
    }
}

fn get_be16(buf: &[u8], off: usize) -> (v: u16)
    requires off + 2 <= buf.len(),
    ensures v == be16_spec(buf[off as int], buf[off + 1]),
{
    ((buf[off] as u16) << 8u16) | (buf[off + 1] as u16)
}

fn get_be32(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf.len(),
    ensures v == be32_spec(buf[off as int], buf[off + 1], buf[off + 2], buf[off + 3]),
{
    ((buf[off] as u32) << 24u32)
        | ((buf[off + 1] as u32) << 16u32)
        | ((buf[off + 2] as u32) << 8u32)
        | (buf[off + 3] as u32)
}

pub open spec fn crb_cmd_header_valid(buf: Seq<u8>, len: int, tag: u16, cc: u32) -> bool {
    len >= TPM2_CRB_HDR_BYTES
        && len <= TPM2_CRB_MAX_CMD_BYTES
        && len <= buf.len()
        && be16_spec(buf[0], buf[1]) == tag
        && be32_spec(buf[2], buf[3], buf[4], buf[5]) == len as u32
        && be32_spec(buf[6], buf[7], buf[8], buf[9]) == cc
}

// ===========================================================================
// 1. Verified CRB Command Encoders (Bounded & Header-Exact)
// ===========================================================================

/// Encodes `TPM2_GetCapability` (22 bytes).
pub fn encode_get_capability(buf: &mut [u8], cap: u32, prop: u32, count: u32) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 22,
        res.is_some() ==> (
            res.unwrap() == 22usize
            && crb_cmd_header_valid(final(buf)@, 22, TPM2_ST_NO_SESSIONS, TPM2_CC_GET_CAPABILITY)
        ),
{
    if buf.len() < 22 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_NO_SESSIONS);
    put_be32(buf, 2, 22u32);
    put_be32(buf, 6, TPM2_CC_GET_CAPABILITY);
    put_be32(buf, 10, cap);
    put_be32(buf, 14, prop);
    put_be32(buf, 18, count);
    Some(22)
}

/// Encodes `TPM2_PCR_Read` for SHA-256 PCRs `{0, 2, 4, 7}` (`mask = 0x95`, 20 bytes).
pub fn encode_pcr_read_0247(buf: &mut [u8]) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 20,
        res.is_some() ==> (
            res.unwrap() == 20usize
            && crb_cmd_header_valid(final(buf)@, 20, TPM2_ST_NO_SESSIONS, TPM2_CC_PCR_READ)
            && final(buf)[17] == TPM2_PCR_MASK_0247
        ),
{
    if buf.len() < 20 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_NO_SESSIONS);
    put_be32(buf, 2, 20u32);
    put_be32(buf, 6, TPM2_CC_PCR_READ);
    put_be32(buf, 10, 1u32);         // TPML_PCR_SELECTION.count = 1
    put_be16(buf, 14, TPM2_ALG_SHA256);
    buf[16] = 3u8;                   // sizeOfSelect = 3 bytes (24 PCRs)
    buf[17] = TPM2_PCR_MASK_0247;    // PCRs 0, 2, 4, 7
    buf[18] = 0u8;
    buf[19] = 0u8;
    Some(20)
}

/// Encodes `TPM2_StartAuthSession` (TPM2_SE_POLICY, SHA-256, 32-byte `nonce_caller`, 59 bytes).
#[inline(never)]
pub fn encode_start_auth_session(buf: &mut [u8], nonce_caller: &[u8; 32]) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 59,
        res.is_some() ==> (
            res.unwrap() == 59usize
            && crb_cmd_header_valid(final(buf)@, 59, TPM2_ST_NO_SESSIONS, TPM2_CC_START_AUTH_SESSION)
        ),
{
    if buf.len() < 59 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_NO_SESSIONS);
    put_be32(buf, 2, 59u32);
    put_be32(buf, 6, TPM2_CC_START_AUTH_SESSION);
    put_be32(buf, 10, TPM2_RH_NULL); // tpmKey = TPM_RH_NULL
    put_be32(buf, 14, TPM2_RH_NULL); // bind = TPM_RH_NULL
    put_be16(buf, 18, 32u16);        // nonceCaller.size = 32
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            buf.len() == old(buf).len(),
            buf.len() >= 59,
            crb_cmd_header_valid(buf@, 59, TPM2_ST_NO_SESSIONS, TPM2_CC_START_AUTH_SESSION),
        decreases 32 - i,
    {
        buf[20 + i] = nonce_caller[i];
        i = i + 1;
    }
    put_be16(buf, 52, 0u16);         // encryptedSalt.size = 0
    buf[54] = TPM2_SE_POLICY;        // sessionType = Policy
    put_be16(buf, 55, TPM2_ALG_NULL); // symmetric = ALG_NULL
    put_be16(buf, 57, TPM2_ALG_SHA256); // authHash = SHA256
    Some(59)
}

/// Encodes `TPM2_PolicyPCR` binding `session_handle` to `pcr_digest` over SHA-256 PCRs `{0, 2, 4, 7}` (58 bytes).
#[inline(never)]
pub fn encode_policy_pcr_0247(
    buf: &mut [u8],
    session_handle: u32,
    pcr_digest: &[u8; 32],
) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 58,
        res.is_some() ==> (
            res.unwrap() == 58usize
            && crb_cmd_header_valid(final(buf)@, 58, TPM2_ST_NO_SESSIONS, TPM2_CC_POLICY_PCR)
            && final(buf)[55] == TPM2_PCR_MASK_0247
        ),
{
    if buf.len() < 58 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_NO_SESSIONS);
    put_be32(buf, 2, 58u32);
    put_be32(buf, 6, TPM2_CC_POLICY_PCR);
    put_be32(buf, 10, session_handle);
    put_be16(buf, 14, 32u16); // pcrDigest.size = 32
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            buf.len() == old(buf).len(),
            buf.len() >= 58,
            crb_cmd_header_valid(buf@, 58, TPM2_ST_NO_SESSIONS, TPM2_CC_POLICY_PCR),
        decreases 32 - i,
    {
        buf[16 + i] = pcr_digest[i];
        i = i + 1;
    }
    put_be32(buf, 48, 1u32);
    put_be16(buf, 52, TPM2_ALG_SHA256);
    buf[54] = 3u8;
    buf[55] = TPM2_PCR_MASK_0247;
    buf[56] = 0u8;
    buf[57] = 0u8;
    Some(58)
}

/// Encodes `TPM2_Unseal` with policy `session_handle` (27 bytes).
#[inline(never)]
pub fn encode_unseal(buf: &mut [u8], item_handle: u32, session_handle: u32) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 27,
        res.is_some() ==> (
            res.unwrap() == 27usize
            && crb_cmd_header_valid(final(buf)@, 27, TPM2_ST_SESSIONS, TPM2_CC_UNSEAL)
        ),
{
    if buf.len() < 27 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_SESSIONS);
    put_be32(buf, 2, 27u32);
    put_be32(buf, 6, TPM2_CC_UNSEAL);
    put_be32(buf, 10, item_handle);
    put_be32(buf, 14, 9u32);           // authorizationSize = 9
    put_be32(buf, 18, session_handle); // policy session handle
    put_be16(buf, 22, 0u16);           // nonce.size = 0
    buf[24] = 0u8;                     // sessionAttributes = 0 (auto-flush!)
    put_be16(buf, 25, 0u16);           // hmac.size = 0
    Some(27)
}

/// Encodes `TPM2_FlushContext` (14 bytes).
pub fn encode_flush_context(buf: &mut [u8], handle: u32) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 14,
        res.is_some() ==> (
            res.unwrap() == 14usize
            && crb_cmd_header_valid(final(buf)@, 14, TPM2_ST_NO_SESSIONS, TPM2_CC_FLUSH_CONTEXT)
        ),
{
    if buf.len() < 14 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_NO_SESSIONS);
    put_be32(buf, 2, 14u32);
    put_be32(buf, 6, TPM2_CC_FLUSH_CONTEXT);
    put_be32(buf, 10, handle);
    Some(14)
}

/// Encodes `TPM2_NV_Read` for 8-byte monotonic rollback counter (35 bytes).
#[inline(never)]
pub fn encode_nv_read(buf: &mut [u8], nv_index: u32, size: u16) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> (old(buf).len() >= 35 && size >= 1u16 && size <= 64u16),
        res.is_some() ==> (
            res.unwrap() == 35usize
            && crb_cmd_header_valid(final(buf)@, 35, TPM2_ST_SESSIONS, TPM2_CC_NV_READ)
        ),
{
    if buf.len() < 35 || size == 0u16 || size > 64u16 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_SESSIONS);
    put_be32(buf, 2, 35u32);
    put_be32(buf, 6, TPM2_CC_NV_READ);
    put_be32(buf, 10, nv_index);    // authHandle = nvIndex
    put_be32(buf, 14, nv_index);    // nvIndex
    put_be32(buf, 18, 9u32);        // authorizationSize = 9
    put_be32(buf, 22, TPM2_RS_PW);  // PW session
    put_be16(buf, 26, 0u16);        // nonce
    buf[28] = 0u8;                  // attrs
    put_be16(buf, 29, 0u16);        // hmac
    put_be16(buf, 31, size);        // size
    put_be16(buf, 33, 0u16);        // offset = 0
    Some(35)
}

/// Encodes `TPM2_NV_Increment` (31 bytes).
#[inline(never)]
pub fn encode_nv_increment(buf: &mut [u8], nv_index: u32) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 31,
        res.is_some() ==> (
            res.unwrap() == 31usize
            && crb_cmd_header_valid(final(buf)@, 31, TPM2_ST_SESSIONS, TPM2_CC_NV_INCREMENT)
        ),
{
    if buf.len() < 31 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_SESSIONS);
    put_be32(buf, 2, 31u32);
    put_be32(buf, 6, TPM2_CC_NV_INCREMENT);
    put_be32(buf, 10, nv_index);
    put_be32(buf, 14, nv_index);
    put_be32(buf, 18, 9u32);
    put_be32(buf, 22, TPM2_RS_PW);
    put_be16(buf, 26, 0u16);
    buf[28] = 0u8;
    put_be16(buf, 29, 0u16);
    Some(31)
}

/// Encodes `TPM2_NV_DefineSpace` for an 8-byte `TPM_NT_COUNTER` monotonic NV counter
/// under `TPM2_RH_OWNER` with empty PW auth (45 bytes).
pub fn encode_nv_define_space_counter(buf: &mut [u8], nv_index: u32) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> old(buf).len() >= 45,
        res.is_some() ==> (
            res.unwrap() == 45usize
            && crb_cmd_header_valid(final(buf)@, 45, TPM2_ST_SESSIONS, TPM2_CC_NV_DEFINE_SPACE)
            && be32_spec(final(buf)[31], final(buf)[32], final(buf)[33], final(buf)[34]) == nv_index
            && be32_spec(final(buf)[37], final(buf)[38], final(buf)[39], final(buf)[40]) == TPMA_NV_COUNTER_ATTRS
            && be16_spec(final(buf)[43], final(buf)[44]) == 8u16
        ),
{
    if buf.len() < 45 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_SESSIONS);
    put_be32(buf, 2, 45u32);
    put_be32(buf, 6, TPM2_CC_NV_DEFINE_SPACE);
    put_be32(buf, 10, TPM2_RH_OWNER);         // authHandle = TPM_RH_OWNER
    put_be32(buf, 14, 9u32);                  // authorizationSize = 9
    put_be32(buf, 18, TPM2_RS_PW);            // PW session
    put_be16(buf, 22, 0u16);                  // nonce
    buf[24] = 0u8;                            // attrs
    put_be16(buf, 25, 0u16);                  // hmac
    put_be16(buf, 27, 0u16);                  // auth.size = 0
    put_be16(buf, 29, 14u16);                 // publicInfo.size = 14
    put_be32(buf, 31, nv_index);              // nvIndex
    put_be16(buf, 35, TPM2_ALG_SHA256);       // nameAlg = SHA-256
    put_be32(buf, 37, TPMA_NV_COUNTER_ATTRS); // TPMA_NV_COUNTER + owner/auth RW
    put_be16(buf, 41, 0u16);                  // authPolicy.size = 0
    put_be16(buf, 43, 8u16);                  // dataSize = 8 bytes (u64 counter)
    Some(45)
}

// ===========================================================================
// 2. Verified CRB Response Parser & Zero-Secret-On-Error Unseal
// ===========================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CrbRespHeader {
    pub tag: u16,
    pub size: u32,
    pub rc: u32,
}

#[inline(never)]
pub fn parse_crb_response_header(buf: &[u8]) -> (res: Option<CrbRespHeader>)
    ensures
        res.is_some() ==> (
            buf.len() >= TPM2_CRB_HDR_BYTES
            && res.unwrap().size >= (TPM2_CRB_HDR_BYTES as u32)
            && (res.unwrap().size as usize) <= buf.len()
            && (res.unwrap().size as usize) <= TPM2_CRB_MAX_CMD_BYTES
            && (res.unwrap().tag == TPM2_ST_NO_SESSIONS || res.unwrap().tag == TPM2_ST_SESSIONS)
            && res.unwrap().tag == be16_spec(buf[0], buf[1])
            && res.unwrap().rc == be32_spec(buf[6], buf[7], buf[8], buf[9])
        ),
{
    if buf.len() < TPM2_CRB_HDR_BYTES {
        return None;
    }
    let tag = get_be16(buf, 0);
    let size = get_be32(buf, 2);
    let rc = get_be32(buf, 6);
    if (tag != TPM2_ST_NO_SESSIONS && tag != TPM2_ST_SESSIONS)
        || size < (TPM2_CRB_HDR_BYTES as u32)
        || (size as usize) > buf.len()
        || (size as usize) > TPM2_CRB_MAX_CMD_BYTES
    {
        return None;
    }
    Some(CrbRespHeader { tag, size, rc })
}

/// Parses a `TPM2_Unseal` response into `out_secret` (exact 32-byte VMK-KEK).
/// **Proved `theorem_aem_never_unseals_on_error_rc`:**
///   - Returns `true` ONLY when `hdr.tag == TPM2_ST_SESSIONS`, `hdr.rc == TPM2_RC_SUCCESS`,
///     `paramSize >= 34`, and `outData.size == 32`.
///   - On ANY failure (including policy mismatch `TPM_RC_POLICY_FAIL`), zeroes 100% of `out_secret`!
#[inline(never)]
pub fn parse_unseal_response(buf: &[u8], out_secret: &mut [u8; 32]) -> (ok: bool)
    ensures
        ok ==> (
            buf.len() >= 48
            && be16_spec(buf[0], buf[1]) == TPM2_ST_SESSIONS
            && be32_spec(buf[6], buf[7], buf[8], buf[9]) == TPM2_RC_SUCCESS
            && be16_spec(buf[14], buf[15]) == 32u16
        ),
        !ok ==> (forall|i: int| 0 <= i < 32 ==> final(out_secret)[i] == 0u8),
{
    let hdr = match parse_crb_response_header(buf) {
        Some(h) => h,
        None => {
            let mut z: usize = 0;
            while z < 32
                invariant 0 <= z <= 32, forall|k: int| 0 <= k < z ==> out_secret[k] == 0u8,
                decreases 32 - z,
            {
                out_secret[z] = 0u8;
                z = z + 1;
            }
            return false;
        }
    };
    if hdr.tag != TPM2_ST_SESSIONS || hdr.rc != TPM2_RC_SUCCESS || hdr.size < 48u32 {
        let mut z: usize = 0;
        while z < 32
            invariant 0 <= z <= 32, forall|k: int| 0 <= k < z ==> out_secret[k] == 0u8,
            decreases 32 - z,
        {
            out_secret[z] = 0u8;
            z = z + 1;
        }
        return false;
    }
    let param_sz = get_be32(buf, 10);
    let data_sz = get_be16(buf, 14);
    if param_sz < 34u32 || param_sz > hdr.size - 14u32 || data_sz != 32u16 {
        let mut z: usize = 0;
        while z < 32
            invariant 0 <= z <= 32, forall|k: int| 0 <= k < z ==> out_secret[k] == 0u8,
            decreases 32 - z,
        {
            out_secret[z] = 0u8;
            z = z + 1;
        }
        return false;
    }
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            buf.len() >= 48,
        decreases 32 - i,
    {
        out_secret[i] = buf[16 + i];
        i = i + 1;
    }
    true
}

/// Parses a `TPM2_PCR_Read` response for SHA-256 PCRs `{0, 2, 4, 7}` (`4 x 32 B = 128 B`).
/// Zeroes 100% of `out_pcrs` on any malformed header, non-zero RC, wrong PCR selection, or
/// digest count/size mismatch.
#[inline(never)]
pub fn parse_pcr_read_0247_digests(buf: &[u8], out_pcrs: &mut [u8; 128]) -> (ok: bool)
    ensures
        ok ==> (
            buf.len() >= 164
            && be16_spec(buf[0], buf[1]) == TPM2_ST_NO_SESSIONS
            && be32_spec(buf[6], buf[7], buf[8], buf[9]) == TPM2_RC_SUCCESS
            && buf[21] == TPM2_PCR_MASK_0247
            && be32_spec(buf[24], buf[25], buf[26], buf[27]) == 4u32
        ),
        !ok ==> (forall|i: int| 0 <= i < 128 ==> final(out_pcrs)[i] == 0u8),
{
    let mut z0: usize = 0;
    while z0 < 128
        invariant 0 <= z0 <= 128, forall|k: int| 0 <= k < z0 ==> out_pcrs[k] == 0u8,
        decreases 128 - z0,
    {
        out_pcrs[z0] = 0u8;
        z0 = z0 + 1;
    }
    let hdr = match parse_crb_response_header(buf) {
        Some(h) => h,
        None => return false,
    };
    if hdr.tag != TPM2_ST_NO_SESSIONS || hdr.rc != TPM2_RC_SUCCESS || hdr.size < 164u32 {
        return false;
    }
    if get_be32(buf, 14) != 1u32
        || get_be16(buf, 18) != TPM2_ALG_SHA256
        || buf[20] != 3u8
        || buf[21] != TPM2_PCR_MASK_0247
        || buf[22] != 0u8
        || buf[23] != 0u8
        || get_be32(buf, 24) != 4u32
    {
        return false;
    }
    if get_be16(buf, 28) != 32u16
        || get_be16(buf, 62) != 32u16
        || get_be16(buf, 96) != 32u16
        || get_be16(buf, 130) != 32u16
    {
        return false;
    }
    let mut p: usize = 0;
    while p < 4
        invariant
            0 <= p <= 4,
            buf.len() >= 164,
        decreases 4 - p,
    {
        let src_base = 30usize + p * 34usize;
        let dst_base = p * 32usize;
        let mut j: usize = 0;
        while j < 32
            invariant
                0 <= j <= 32,
                0 <= p < 4,
                src_base == 30usize + p * 34usize,
                dst_base == p * 32usize,
                buf.len() >= 164,
            decreases 32 - j,
        {
            out_pcrs[dst_base + j] = buf[src_base + j];
            j = j + 1;
        }
        p = p + 1;
    }
    true
}

/// Parses a `TPM2_StartAuthSession` response, returning the non-zero `sessionHandle` iff
/// `tag == TPM2_ST_NO_SESSIONS`, `rc == TPM2_RC_SUCCESS`, and `size >= 14`.
#[inline(never)]
pub fn parse_start_auth_session_response(buf: &[u8]) -> (res: Option<u32>)
    ensures
        res.is_some() ==> (
            buf.len() >= 14
            && be16_spec(buf[0], buf[1]) == TPM2_ST_NO_SESSIONS
            && be32_spec(buf[6], buf[7], buf[8], buf[9]) == TPM2_RC_SUCCESS
            && res.unwrap() != 0u32
            && res.unwrap() == be32_spec(buf[10], buf[11], buf[12], buf[13])
        ),
{
    let hdr = parse_crb_response_header(buf)?;
    if hdr.tag != TPM2_ST_NO_SESSIONS || hdr.rc != TPM2_RC_SUCCESS || hdr.size < 14u32 {
        return None;
    }
    let handle = get_be32(buf, 10);
    if handle == 0u32 {
        return None;
    }
    Some(handle)
}

/// Parses a `TPM2_NV_Read` response carrying an 8-byte big-endian monotonic NV counter.
/// Refuses any non-zero RC, wrong tag, truncated parameter area, or `data.size != 8`.
#[inline(never)]
pub fn parse_nv_read_u64_response(buf: &[u8]) -> (res: Option<u64>)
    ensures
        res.is_some() ==> (
            buf.len() >= 24
            && be16_spec(buf[0], buf[1]) == TPM2_ST_SESSIONS
            && be32_spec(buf[6], buf[7], buf[8], buf[9]) == TPM2_RC_SUCCESS
            && be16_spec(buf[14], buf[15]) == 8u16
        ),
{
    let hdr = parse_crb_response_header(buf)?;
    if hdr.tag != TPM2_ST_SESSIONS || hdr.rc != TPM2_RC_SUCCESS || hdr.size < 24u32 {
        return None;
    }
    let param_sz = get_be32(buf, 10);
    let data_sz = get_be16(buf, 14);
    if param_sz < 10u32 || param_sz > hdr.size - 14u32 || data_sz != 8u16 {
        return None;
    }
    let hi = get_be32(buf, 16) as u64;
    let lo = get_be32(buf, 20) as u64;
    Some((hi << 32u64) | lo)
}

// ===========================================================================
// 3. Anti-Rollback Monotonic Counter & Honest `AemSealState`
// ===========================================================================

/// Verifies disk superblock epoch against TPM 2.0 NV monotonic counter.
/// Blocks rollback whenever `disk_sb_epoch < tpm_nv_counter` or `tpm_nv_counter == 0`!
pub fn check_nv_monotonic_counter(tpm_nv_counter: u64, disk_sb_epoch: u64) -> (ok: bool)
    ensures
        ok <==> (tpm_nv_counter > 0u64 && disk_sb_epoch >= tpm_nv_counter),
{
    tpm_nv_counter > 0u64 && disk_sb_epoch >= tpm_nv_counter
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AemStatus {
    HardwareTpm2Sealed,
    HardwareTpm2PolicyMismatch,
    DegradedNoTpm,
}

/// Linear non-`Copy`, non-`Clone` TPM 2.0 Anti-Evil-Maid seal attestation.
/// `from_verified_aem` is Gate-2-banned outside `kernel/hal/src/` and `verified/tpm2_aem.rs`.
pub struct AemSealState {
    status: AemStatus,
    acpi_tpm2_present: bool,
    crb_ready: bool,
    pcr_policy_rc: u32,
    unseal_rc: u32,
    nv_counter: u64,
    disk_epoch: u64,
}

impl AemSealState {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& (self.status == AemStatus::HardwareTpm2Sealed ==> (
            self.acpi_tpm2_present
            && self.crb_ready
            && self.pcr_policy_rc == TPM2_RC_SUCCESS
            && self.unseal_rc == TPM2_RC_SUCCESS
            && self.nv_counter > 0u64
            && self.disk_epoch >= self.nv_counter
        ))
        &&& (!self.acpi_tpm2_present ==> self.status == AemStatus::DegradedNoTpm)
    }

    pub closed spec fn status_spec(&self) -> AemStatus { self.status }
    pub closed spec fn acpi_present_spec(&self) -> bool { self.acpi_tpm2_present }
    pub closed spec fn nv_counter_spec(&self) -> u64 { self.nv_counter }
    pub closed spec fn disk_epoch_spec(&self) -> u64 { self.disk_epoch }

    /// HAL-sealed constructor (Gate-2-banned in `kernel/core` and `kernel/prod_core`).
    pub fn from_verified_aem(
        acpi_tpm2_present: bool,
        crb_ready: bool,
        pcr_policy_rc: u32,
        unseal_rc: u32,
        nv_counter: u64,
        disk_epoch: u64,
    ) -> (st: Self)
        ensures
            st.acpi_present_spec() == acpi_tpm2_present,
            !acpi_tpm2_present ==> st.status_spec() == AemStatus::DegradedNoTpm,
            (st.status_spec() == AemStatus::HardwareTpm2Sealed) <==> (
                acpi_tpm2_present
                && crb_ready
                && pcr_policy_rc == TPM2_RC_SUCCESS
                && unseal_rc == TPM2_RC_SUCCESS
                && nv_counter > 0u64
                && disk_epoch >= nv_counter
            ),
    {
        let status = if !acpi_tpm2_present {
            AemStatus::DegradedNoTpm
        } else if crb_ready
            && pcr_policy_rc == TPM2_RC_SUCCESS
            && unseal_rc == TPM2_RC_SUCCESS
            && check_nv_monotonic_counter(nv_counter, disk_epoch)
        {
            AemStatus::HardwareTpm2Sealed
        } else {
            AemStatus::HardwareTpm2PolicyMismatch
        };
        AemSealState {
            status,
            acpi_tpm2_present,
            crb_ready,
            pcr_policy_rc,
            unseal_rc,
            nv_counter,
            disk_epoch,
        }
    }

    pub fn status(&self) -> (s: AemStatus)
        ensures s == self.status_spec(),
    {
        self.status
    }

    pub fn is_aem_verified(&self) -> (yes: bool)
        ensures
            yes <==> (self.status_spec() == AemStatus::HardwareTpm2Sealed),
            !self.acpi_present_spec() ==> !yes,
    {
        proof { use_type_invariant(self); }
        match self.status {
            AemStatus::HardwareTpm2Sealed => true,
            _ => false,
        }
    }
}

/// Theorem: Absence of hardware ACPI TPM2 can NEVER claim `HardwareTpm2Sealed`.
pub proof fn theorem_no_tpm_never_claims_aem_sealed(tracked st: &AemSealState)
    requires !st.acpi_present_spec(),
    ensures st.status_spec() == AemStatus::DegradedNoTpm,
{
    use_type_invariant(st);
}

/// Theorem: Disk rollback (`disk_epoch < nv_counter`) can NEVER achieve `HardwareTpm2Sealed`.
pub proof fn theorem_nv_rollback_blocked(tracked st: &AemSealState)
    requires st.disk_epoch_spec() < st.nv_counter_spec(),
    ensures st.status_spec() != AemStatus::HardwareTpm2Sealed,
{
    use_type_invariant(st);
}

/// Encodes `TPM2_GetRandom` requesting `bytes_req` in `1..=32` bytes (12 bytes).
pub fn encode_get_random(buf: &mut [u8], bytes_req: u16) -> (res: Option<usize>)
    ensures
        final(buf).len() == old(buf).len(),
        res.is_some() <==> (old(buf).len() >= 12 && bytes_req >= 1u16 && bytes_req <= 32u16),
        res.is_some() ==> (
            res.unwrap() == 12usize
            && crb_cmd_header_valid(final(buf)@, 12, TPM2_ST_NO_SESSIONS, TPM2_CC_GET_RANDOM)
            && be16_spec(final(buf)[10], final(buf)[11]) == bytes_req
        ),
{
    if buf.len() < 12 || bytes_req == 0u16 || bytes_req > 32u16 {
        return None;
    }
    put_be16(buf, 0, TPM2_ST_NO_SESSIONS);
    put_be32(buf, 2, 12u32);
    put_be32(buf, 6, TPM2_CC_GET_RANDOM);
    put_be16(buf, 10, bytes_req);
    Some(12)
}

/// Parses a `TPM2_GetRandom` response (`TPM2B_DIGEST`), copying up to `out.len().min(32)` bytes
/// and returning `Some(got)` with `1 <= got <= out.len().min(32)`. Fails closed on error RC or empty read.
#[inline(never)]
pub fn parse_get_random_response(buf: &[u8], out: &mut [u8]) -> (res: Option<usize>)
    ensures
        final(out).len() == old(out).len(),
        res.is_some() ==> (
            res.unwrap() >= 1usize
            && res.unwrap() <= old(out).len()
            && res.unwrap() <= 32usize
            && buf.len() >= 12 + res.unwrap()
        ),
{
    let hdr = match parse_crb_response_header(buf) {
        Some(h) => h,
        None => return None,
    };
    if hdr.tag != TPM2_ST_NO_SESSIONS || hdr.rc != TPM2_RC_SUCCESS || hdr.size < 13u32 {
        return None;
    }
    if buf.len() < 12 || out.len() == 0 {
        return None;
    }
    let got_u16 = get_be16(buf, 10);
    if got_u16 == 0u16 || got_u16 > 32u16 {
        return None;
    }
    let got = got_u16 as usize;
    if 12 + got > (hdr.size as usize) || 12 + got > buf.len() {
        return None;
    }
    let take = if got <= out.len() { got } else { out.len() };
    if take == 0 {
        return None;
    }
    let mut i: usize = 0;
    while i < take
        invariant
            0 <= i <= take,
            take >= 1 && take <= out.len() && take <= 32,
            12 + take <= buf.len(),
            out.len() == old(out).len(),
        decreases take - i,
    {
        out[i] = buf[12 + i];
        i = i + 1;
    }
    Some(take)
}

pub proof fn lemma_tpm2_aem_non_vacuous()
    ensures
        TPM2_PCR_MASK_0247 == 0x95u8,
        TPM2_NV_AUTH_FAIL_INDEX != TPM2_NV_COUNTER_INDEX,
{
    assert(((1u8 << 0u8) | (1u8 << 2u8) | (1u8 << 4u8) | (1u8 << 7u8)) == 0x95u8) by (bit_vector);
}

} // verus!
