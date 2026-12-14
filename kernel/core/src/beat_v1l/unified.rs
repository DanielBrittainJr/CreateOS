//! Exercise the real publisher, kernel ingress, cache, user exit and revoke.
use super::*;

// Read extended pointer[31] at 264+15*8. Leave a dirty word in a scratch
// page that will later become a short ingress output.
const HIGH: &[u8] = &[
    0x4c,0x8b,0x89,0x80,1,0,0,
    0x49,0xc7,0x41,80,55,0,0,0,
    // R8 = scalar page. Write one byte, load it through memory and
    // register MOVZX, then pass it through all six conditional moves.
    0x4c,0x8b,0x81,0x80,0,0,0,
    0x41,0xc6,0x00,0xd6,     // byte [r8] = 214
    0x45,0x0f,0xb6,0x10,     // r10d = byte [r8]
    0x45,0x0f,0xb6,0xda,     // r11d = r10b
    0x49,0x39,0xd3,          // cmp r11,rdx (214 < 4096)
    0x49,0x0f,0x42,0xc3,     // cmovb  rax,r11
    0x48,0x0f,0x4c,0xf0,     // cmovl  rsi,rax
    0x48,0x0f,0x4e,0xfe,     // cmovle rdi,rsi
    0x4c,0x39,0xda,          // cmp rdx,r11 (4096 > 214)
    0x4c,0x0f,0x43,0xe7,     // cmovae r12,rdi
    0x4d,0x0f,0x4d,0xec,     // cmovge r13,r12
    0x4d,0x0f,0x4f,0xf5,     // cmovg  r14,r13
    0x45,0x88,0x70,1,        // byte [r8+1] = r14b
    0x49,0x8b,0x41,80,0x0f,0x0b, // original region 31 readback, UD2
];

fn sample(col: usize, i: usize) -> i64 { ((col+1)*10000+i) as i64 }

fn carries(start: usize) -> CarryList {
    let mut c = NO_CARRY;
    c.count = 15;
    for i in 0..15 { c.entries[i].src_out_idx = (start+i) as u8; }
    c
}

#[inline(never)]
fn seed(rt: &mut KernelRuntime, publisher: &mut Option<PublisherV2>) {
    let h = rt.v1l_pool_geometry();
    new_empty(publisher,h);
    let d = ingress(h,0,0,MAX_RO_RANGES, |_| MAX_V1L_ROWS);
    rt.v1l_install_inputs(publisher.as_mut().unwrap(),d,sample);
}

#[inline(never)]
fn prepare(rt: &KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, key: ProgramKey) {
    let v = p.read_active();
    let start = if v.version == 0 { 32 } else { 16 };
    let h = rt.v1l_pool_geometry();
    let b = h.base_pfn as u32 - 11;
    let d = AttemptDescriptorV2 {
        carry: carries(usize::from(v.version != 0)),
        beat_id: v.cursor+1, base_version: v.version, program_ver: key.0, program_digest: key.1,
        ro_mask: 0xffff, rw_mask: 0xffff_0000,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L, code_pfn: b, stack_pfn: b+8, ctx_pfn: b+9, scalar_out_pfn: b+10,
            ro_in: v.out, ro_in_count: MAX_RO_RANGES,
            rw_out: core::array::from_fn(|i| block(h,start+i,MAX_V1L_ROWS)),
            rw_out_count: MAX_RW_RANGES, declared_out_count: 1, expected_nrows: MAX_V1L_ROWS,
            region_lens: core::array::from_fn(|r| if r < MAX_RO_RANGES { v.lens[r] as u16 }
                else { MAX_V1L_ROWS as u16 }),
        },
    };
    require(slot.is_none(), "FATAL: unified slot\n");
    *slot = p.begin_attempt_v2(d).ok();
}

#[inline(never)]
fn retire(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, clean: bool) {
    let r = rt.v1l_finish(slot.take().unwrap(),clean);
    let expected = if clean { PublishOutcomeV2::Published }
        else { PublishOutcomeV2::Withheld(WithholdReasonV2::Interrupted) };
    require(p.commit_attempt_v2(r) == Ok(expected), "FATAL: unified receipt\n");
}

#[inline(never)]
fn beat(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>,
        key: ProgramKey, budget: u64, phase: u8) {
    prepare(rt,p,slot,key);
    rt.v1l_map_attempt(p,slot.as_mut().unwrap());
    let cap = slot.as_ref().unwrap();
    run_probe(rt,cap,0,HIGH,budget);
    require(rt.v1l_scalar(cap) == 0xd6d6, "FATAL: V1L M41 scalar\n");
    #[cfg(plant_v1l_freeze_mixed)]
    rt.v1l_checkpoint(phase);
    retire(rt,p,slot,phase != 4);
    require(matches!(p.pin_active(),Err(PubErrV2::PinBusy)) && p.free_blocks() == 31,
        "FATAL: unified pin or pool\n");
    for i in 0..15 {
        require(p.read_active().blocks[i+1] == i as u8 && p.block_owner(i) == Some(BIT_SNAP0 | BIT_SNAP1),
            "FATAL: unified carry\n");
    }
}

#[inline(never)]
fn replace(rt: &mut KernelRuntime, p: &mut PublisherV2) {
    let mut d = ingress(rt.v1l_pool_geometry(),2,47,1, |_| 5);
    d.carry = carries(1);
    let cap = p.begin_ingress_v2(d).ok().unwrap();
    #[cfg(plant_v1l_freeze_mixed)]
    rt.v1l_checkpoint(2);
    rt.v1l_commit_ingress(p,cap,|_,i| 90000+i as i64);
    require(p.version() == 3 && p.read_active().blocks[0] == 47 && p.free_blocks() == 31
        && matches!(p.begin_attempt_v2(d),Err(PubErrV2::BaseMismatch))
        && matches!(p.pin_active(),Err(PubErrV2::PinBusy))
        && rt.v1l_published_matches(p,0,&[90000,90001,90002,90003,90004],1),
        "FATAL: unified ingress or BaseMismatch\n");
    #[cfg(plant_v1l_freeze_mixed)]
    rt.v1l_checkpoint(3);
}

#[inline(never)]
pub(super) fn exercise(rt: &mut KernelRuntime, publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>, budget: u64) {
    seed(rt,publisher);
    let key = bind_probe(rt,HIGH);
    let p = publisher.as_mut().unwrap();
    let pin = p.pin_active().ok().unwrap();
    require(rt.v1l_pin_matches(p,&pin,sample), "FATAL: M51 initial pin\n");
    beat(rt,p,slot,key,budget,0);
    beat(rt,p,slot,key,budget,1);
    replace(rt,p);
    beat(rt,p,slot,key,budget,4);
    require(p.version() == 3 && rt.v1l_pin_matches(p,&pin,sample) && p.unpin(pin).is_ok()
        && p.free_blocks() == 32 && p.block_owner(15) == Some(0)
        && (0..V1L_BLOCKS).all(|m| matches!(p.block_owner(m),Some(BIT_SNAP0 | BIT_SNAP1)) == (m < 15 || m == 47)),
        "FATAL: M51 changed reader or leaked block\n");
    let pin = p.pin_active().ok().unwrap();
    require(p.unpin(pin).is_ok(), "FATAL: M51 re-pin\n");
    rt.v1l_audit_resident();
    rt.v1l_uninstall_program();
    log_str("V1L M41 resident byte stores, MOVZX, six CMOV scalar=0xd6d6 x3 patrol and unload PASS\n");
    log_str("V1L M51 pinned 524288 bytes x2 carry ingress BaseMismatch PinBusy withheld leaked=0 PASS\n");
}
