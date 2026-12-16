#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

// ===========================================================================
// CreateOS Microkernel v2 — Phase 3 Dual-Key Verus Release Gate (`release_gate_v2`)
//
// Additive companion to frozen `build/verified/release_gate.rs` (0-byte diff!).
// Proves that dual-binary publication (`createos-verify.efi` + `createos-prod.efi`)
// is permitted ONLY when:
//   1. `verify_image_key` and `prod_image_key` are non-zero AND strictly distinct,
//   2. `createos-verify.efi` passed all 21 QMP oracles (`verify_gate_permits`),
//   3. `createos-prod.efi` passed Zero-Bloat + Gates 5/5b/5c-v2/6 (`prod_gates_ok`),
//   4. Post-link Z3 `Micro-asmrefine` returned `unsat` on BOTH binaries,
//   5. Host Oracle `#22` (6-domain Ring-3 visual split + `Super+L`) passed on `prod_image_key`,
//   6. Host Oracle `#23` (Live PCIe NVMe 4-partition GPT Anti-Brick CoW) passed on `prod_image_key`
//      with bit-exact outside-wall disk integrity AND zero cleartext anywhere on disk!
//
// 100% Gate-8 total (`0` `requires` on any `pub` exec `fn`), zero `unsafe`/`assume`/`rlimit`.
// ===========================================================================

pub struct DualReleaseGate {
    verify_image_key: u64,
    prod_image_key: u64,
    verify_gate_permits: bool,
    prod_gates_ok: bool,
    micro_asmrefine_verify_ok: bool,
    micro_asmrefine_prod_ok: bool,
    prod_oracle22_ok: bool,
    prod_oracle23_nvme_ok: bool,
    nvme_outside_wall_bit_exact: bool,
    nvme_disk_zero_cleartext: bool,
    poisoned: bool,
}

impl DualReleaseGate {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        self.verify_image_key != 0u64
        && self.prod_image_key != 0u64
        && self.verify_image_key != self.prod_image_key
    }

    pub closed spec fn verify_key_spec(self) -> u64 { self.verify_image_key }
    pub closed spec fn prod_key_spec(self) -> u64 { self.prod_image_key }
    pub closed spec fn poisoned_spec(self) -> bool { self.poisoned }

    pub closed spec fn all_evidence_sound_spec(self) -> bool {
        !self.poisoned
        && self.verify_image_key != 0u64
        && self.prod_image_key != 0u64
        && self.verify_image_key != self.prod_image_key
        && self.verify_gate_permits
        && self.prod_gates_ok
        && self.micro_asmrefine_verify_ok
        && self.micro_asmrefine_prod_ok
        && self.prod_oracle22_ok
        && self.prod_oracle23_nvme_ok
        && self.nvme_outside_wall_bit_exact
        && self.nvme_disk_zero_cleartext
    }

    pub fn new(verify_image_key: u64, prod_image_key: u64) -> (res: Option<Self>)
        ensures
            res.is_some() <==> (
                verify_image_key != 0u64
                && prod_image_key != 0u64
                && verify_image_key != prod_image_key
            ),
            res.is_some() ==> (
                res.unwrap().verify_key_spec() == verify_image_key
                && res.unwrap().prod_key_spec() == prod_image_key
                && !res.unwrap().all_evidence_sound_spec()
            ),
    {
        if verify_image_key == 0u64 || prod_image_key == 0u64 || verify_image_key == prod_image_key {
            return None;
        }
        Some(DualReleaseGate {
            verify_image_key,
            prod_image_key,
            verify_gate_permits: false,
            prod_gates_ok: false,
            micro_asmrefine_verify_ok: false,
            micro_asmrefine_prod_ok: false,
            prod_oracle22_ok: false,
            prod_oracle23_nvme_ok: false,
            nvme_outside_wall_bit_exact: false,
            nvme_disk_zero_cleartext: false,
            poisoned: false,
        })
    }

    pub fn record_verify_evidence(
        &mut self,
        image_key: u64,
        verify_gate_permits: bool,
        micro_asmrefine_verify_ok: bool,
    )
        ensures
            final(self).verify_key_spec() == old(self).verify_key_spec(),
            final(self).prod_key_spec() == old(self).prod_key_spec(),
            (image_key != old(self).verify_key_spec() || !verify_gate_permits || !micro_asmrefine_verify_ok)
                ==> final(self).poisoned_spec(),
    {
        proof { use_type_invariant(&*self); }
        if image_key != self.verify_image_key || !verify_gate_permits || !micro_asmrefine_verify_ok {
            self.poisoned = true;
            return;
        }
        self.verify_gate_permits = true;
        self.micro_asmrefine_verify_ok = true;
    }

    pub fn record_prod_static_evidence(
        &mut self,
        image_key: u64,
        prod_gates_ok: bool,
        micro_asmrefine_prod_ok: bool,
    )
        ensures
            final(self).verify_key_spec() == old(self).verify_key_spec(),
            final(self).prod_key_spec() == old(self).prod_key_spec(),
            (image_key != old(self).prod_key_spec() || !prod_gates_ok || !micro_asmrefine_prod_ok)
                ==> final(self).poisoned_spec(),
    {
        proof { use_type_invariant(&*self); }
        if image_key != self.prod_image_key || !prod_gates_ok || !micro_asmrefine_prod_ok {
            self.poisoned = true;
            return;
        }
        self.prod_gates_ok = true;
        self.micro_asmrefine_prod_ok = true;
    }

    pub fn record_prod_oracle22(&mut self, image_key: u64, passed: bool)
        ensures
            final(self).verify_key_spec() == old(self).verify_key_spec(),
            final(self).prod_key_spec() == old(self).prod_key_spec(),
            (image_key != old(self).prod_key_spec() || !passed) ==> final(self).poisoned_spec(),
    {
        proof { use_type_invariant(&*self); }
        if image_key != self.prod_image_key || !passed {
            self.poisoned = true;
            return;
        }
        self.prod_oracle22_ok = true;
    }

    pub fn record_prod_oracle23_nvme(
        &mut self,
        image_key: u64,
        passed: bool,
        outside_wall_bit_exact: bool,
        disk_zero_cleartext: bool,
    )
        ensures
            final(self).verify_key_spec() == old(self).verify_key_spec(),
            final(self).prod_key_spec() == old(self).prod_key_spec(),
            (image_key != old(self).prod_key_spec()
                || !passed
                || !outside_wall_bit_exact
                || !disk_zero_cleartext) ==> final(self).poisoned_spec(),
    {
        proof { use_type_invariant(&*self); }
        if image_key != self.prod_image_key
            || !passed
            || !outside_wall_bit_exact
            || !disk_zero_cleartext
        {
            self.poisoned = true;
            return;
        }
        self.prod_oracle23_nvme_ok = true;
        self.nvme_outside_wall_bit_exact = true;
        self.nvme_disk_zero_cleartext = true;
    }

    /// O(1) Dual-Binary Publication Gate: returns `true` iff ALL verify, prod static,
    /// Z3 `Micro-asmrefine`, Oracle `#22`, and Oracle `#23` Anti-Brick NVMe bindings hold!
    pub fn can_publish_dual(&self) -> (ok: bool)
        ensures
            ok <==> self.all_evidence_sound_spec(),
            ok ==> (
                !self.poisoned_spec()
                && self.verify_key_spec() != self.prod_key_spec()
            ),
    {
        proof { use_type_invariant(self); }
        !self.poisoned
            && self.verify_gate_permits
            && self.prod_gates_ok
            && self.micro_asmrefine_verify_ok
            && self.micro_asmrefine_prod_ok
            && self.prod_oracle22_ok
            && self.prod_oracle23_nvme_ok
            && self.nvme_outside_wall_bit_exact
            && self.nvme_disk_zero_cleartext
    }
}

/// Theorem: Poisoning (any failed/mismatched check) permanently blocks dual publication.
pub proof fn theorem_poison_permanently_blocks_dual_publish(g: DualReleaseGate)
    requires
        g.poisoned_spec(),
    ensures
        !g.all_evidence_sound_spec(),
{
}

} // verus!
