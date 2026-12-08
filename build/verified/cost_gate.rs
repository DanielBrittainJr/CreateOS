//! CreateOS v2 — Verus-Proved Cost & Budget Gate (Making Rule R11 / Statement 7)
//!
//! Gate 8 compliant: ZERO `requires` clauses on any `pub` exec function.
//!
//! Computes `floor = sum_i(card[i] * costs[i])` where `costs[i]` is in hundredths
//! of a unit and `margin_pct` is in hundredths (e.g. 150 = 1.50x).
//! `measured` (whole units) is `WITHIN` iff `measured * 10000 <= floor * margin_pct`.
//! Overflow, length mismatch, or zero margin always yields `UNKNOWN` (never `WITHIN`).

use vstd::prelude::*;

verus! {

pub const WITHIN: u8 = 0;
pub const OVER: u8 = 1;
pub const UNKNOWN: u8 = 2;

pub open spec fn dot(card: Seq<u32>, costs: Seq<u32>) -> nat
    decreases card.len(),
{
    if card.len() == 0 || costs.len() != card.len() {
        0
    } else {
        dot(card.drop_last(), costs.drop_last()) + (card.last() as nat) * (costs.last() as nat)
    }
}

pub fn limit_of(card: &Vec<u32>, costs: &Vec<u32>) -> (r: Option<u64>)
    ensures
        r is Some ==> card@.len() == costs@.len()
            && (r.unwrap() as nat) == dot(card@, costs@),
        r is None ==> card@.len() != costs@.len()
            || dot(card@, costs@) > u64::MAX as nat,
{
    if card.len() != costs.len() {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < card.len()
        invariant
            card@.len() == costs@.len(),
            i <= card.len(),
            acc as nat == dot(card@.take(i as int), costs@.take(i as int)),
        decreases card.len() - i,
    {
        let c: u64 = card[i] as u64;
        let w: u64 = costs[i] as u64;
        assert(c <= u32::MAX as u64 && w <= u32::MAX as u64);
        assert((c as nat) * (w as nat) <= (u32::MAX as nat) * (u32::MAX as nat)) by (nonlinear_arith)
            requires c <= u32::MAX as u64, w <= u32::MAX as u64;
        assert((u32::MAX as nat) * (u32::MAX as nat) <= u64::MAX as nat) by (compute);
        let term: u64 = c * w;

        let ghost next_card = card@.take(i as int + 1);
        let ghost next_costs = costs@.take(i as int + 1);
        assert(next_card.drop_last() =~= card@.take(i as int));
        assert(next_costs.drop_last() =~= costs@.take(i as int));
        assert(next_card.last() == card@[i as int]);
        assert(next_costs.last() == costs@[i as int]);

        if acc > u64::MAX - term {
            proof {
                lemma_dot_monotone(card@, costs@, i as int + 1);
            }
            return None;
        }
        acc = acc + term;
        i += 1;
    }
    assert(card@.take(i as int) =~= card@);
    assert(costs@.take(i as int) =~= costs@);
    Some(acc)
}

proof fn lemma_dot_monotone(card: Seq<u32>, costs: Seq<u32>, k: int)
    requires
        card.len() == costs.len(),
        0 <= k <= card.len(),
    ensures
        dot(card.take(k), costs.take(k)) <= dot(card, costs),
    decreases card.len() - k,
{
    if k < card.len() {
        let m = card.len() - 1;
        assert(card.drop_last().len() == m);
        assert(costs.drop_last().len() == m);
        assert(card.drop_last().take(k) =~= card.take(k));
        assert(costs.drop_last().take(k) =~= costs.take(k));
        lemma_dot_monotone(card.drop_last(), costs.drop_last(), k);
    } else {
        assert(card.take(k) =~= card);
        assert(costs.take(k) =~= costs);
    }
}

pub fn verdict(card: &Vec<u32>, costs: &Vec<u32>, margin_pct: u32, measured: u64) -> (v: u8)
    ensures
        v == WITHIN || v == OVER || v == UNKNOWN,
        v == WITHIN ==> card@.len() == costs@.len()
            && margin_pct > 0
            && dot(card@, costs@) <= u64::MAX as nat
            && (measured as nat) * 10000 <= dot(card@, costs@) * (margin_pct as nat),
        v == OVER ==> card@.len() == costs@.len()
            && margin_pct > 0
            && dot(card@, costs@) <= u64::MAX as nat
            && (measured as nat) * 10000 > dot(card@, costs@) * (margin_pct as nat),
        (card@.len() != costs@.len() || margin_pct == 0 || dot(card@, costs@) > u64::MAX as nat)
            ==> v == UNKNOWN,
{
    if margin_pct == 0 {
        return UNKNOWN;
    }
    let lim = match limit_of(card, costs) {
        Some(x) => x,
        None => return UNKNOWN,
    };
    let lhs_a: u128 = measured as u128;
    let lhs_b: u128 = 10000u128;
    assert(lhs_a <= u64::MAX as u128);
    assert((lhs_a as nat) * 10000 <= (u64::MAX as nat) * 10000) by (nonlinear_arith)
        requires lhs_a <= u64::MAX as u128;
    assert((u64::MAX as nat) * 10000 <= u128::MAX as nat) by (compute);
    let lhs: u128 = lhs_a * lhs_b;

    let rhs_a: u128 = lim as u128;
    let rhs_b: u128 = margin_pct as u128;
    assert(rhs_a <= u64::MAX as u128 && rhs_b <= u32::MAX as u128);
    assert((rhs_a as nat) * (rhs_b as nat) <= (u64::MAX as nat) * (u32::MAX as nat)) by (nonlinear_arith)
        requires rhs_a <= u64::MAX as u128, rhs_b <= u32::MAX as u128;
    assert((u64::MAX as nat) * (u32::MAX as nat) <= u128::MAX as nat) by (compute);
    let rhs: u128 = rhs_a * rhs_b;

    if lhs <= rhs {
        WITHIN
    } else {
        OVER
    }
}

} // verus!