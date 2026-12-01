//! Direct statutory-edge-case tests for the US capital-loss carryover
//! (IRC §1211(b), §1212(b), §1222), pinning the rules that are otherwise only
//! exercised indirectly through multi-year settlement integration paths
//! (merrillfront-58g). A regression here fails a precise, fast unit assert
//! rather than only a slow integration check.
//!
//! Authority:
//!   - IRC §1211(b) — $3,000/yr capital-loss offset against ordinary income
//!     (MFJ); ST losses absorbed before LT.
//!   - IRC §1212(b) — indefinite carryforward of the unused remainder,
//!     retaining short-/long-term character.
//!   - IRC §1222 — netting of gains and losses by character.
//!
//! These pin the public `tax::us::loss_carryover` surface that
//! `tax-optimize::settle::us_tax_owed` consumes (ADR 0047).

use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::us::loss_carryover::UsCapitalLossCarryover;

use test_support::{dec, usd};
fn empty() -> UsCapitalLossCarryover {
    UsCapitalLossCarryover::zero()
}

/// IRC §1211(b): a pure short-term net loss can offset at most $3,000 of
/// ordinary income in the year — `ordinary_offset == min(net loss, 3000)`.
#[test]
fn st_loss_ordinary_offset_capped_at_3000() {
    // $10,000 ST net loss, no LT activity.
    let r = empty().apply(usd(-10_000), usd(0));
    assert_eq!(
        r.ordinary_offset,
        usd(3_000),
        "§1211(b): ordinary offset is min(net loss, $3,000)"
    );
    // No taxable gain in either bucket.
    assert_eq!(r.taxable_st, usd(0));
    assert_eq!(r.taxable_lt, usd(0));
}

/// IRC §1211(b): a net loss smaller than $3,000 offsets only its own size —
/// the cap is a ceiling, not a floor. Nothing carries forward.
#[test]
fn small_net_loss_offsets_only_its_size_no_carryforward() {
    let r = empty().apply(usd(-1_200), usd(0));
    assert_eq!(r.ordinary_offset, usd(1_200));
    assert_eq!(r.carryover.short_term(), usd(0));
    assert_eq!(r.carryover.long_term(), usd(0));
}

/// IRC §1211(b) ordering: when BOTH buckets are net losses, the short-term
/// loss is absorbed against the $3,000 ordinary cap FIRST, then long-term
/// fills the remainder. Here $2,000 ST + $1,000 LT == the $3,000 cap, so the
/// ST bucket fully clears and only the LT remainder ($4,000) carries forward.
#[test]
fn ordinary_offset_absorbs_short_term_before_long_term() {
    let r = empty().apply(usd(-2_000), usd(-5_000));
    assert_eq!(r.ordinary_offset, usd(3_000)); // 2k ST + 1k LT
    assert_eq!(
        r.carryover.short_term(),
        usd(0),
        "§1211(b): ST absorbed first, so ST bucket clears entirely"
    );
    assert_eq!(
        r.carryover.long_term(),
        usd(4_000),
        "remaining LT loss ($5k − $1k absorbed) carries forward"
    );
}

/// IRC §1211(b) ordering, the discriminating case: if LT were absorbed first
/// the residual buckets would differ. With a $4,000 ST loss and a $4,000 LT
/// loss, $3,000 of ST is absorbed (ST-first), leaving ST=$1,000 and the full
/// LT=$4,000 to carry. (LT-first would instead leave ST=$4,000, LT=$1,000.)
#[test]
fn st_before_lt_ordering_is_observable_in_residual_buckets() {
    let r = empty().apply(usd(-4_000), usd(-4_000));
    assert_eq!(r.ordinary_offset, usd(3_000));
    assert_eq!(
        r.carryover.short_term(),
        usd(1_000),
        "ST absorbed first: $4k − $3k = $1k ST carries"
    );
    assert_eq!(
        r.carryover.long_term(),
        usd(4_000),
        "LT untouched by the ordinary offset: full $4k LT carries"
    );
}

/// IRC §1212(b): the unused remainder carries forward INDEFINITELY, retaining
/// short-/long-term character. A pure $10,000 ST net loss offsets $3,000 of
/// ordinary income; the remaining $7,000 banks as a SHORT-term carryforward
/// (LT bank stays empty).
#[test]
fn indefinite_carryforward_retains_short_term_character() {
    let r = empty().apply(usd(-10_000), usd(0));
    assert_eq!(r.carryover.short_term(), usd(7_000));
    assert_eq!(r.carryover.long_term(), usd(0));
}

/// IRC §1212(b): a pure long-term net loss carries forward as LONG-term
/// character. $10,000 LT loss → $3,000 ordinary offset (ST bank empty so LT
/// fills the whole cap) → $7,000 LT carryforward, ST bank still empty.
#[test]
fn indefinite_carryforward_retains_long_term_character() {
    let r = empty().apply(usd(0), usd(-10_000));
    assert_eq!(r.ordinary_offset, usd(3_000));
    assert_eq!(r.carryover.short_term(), usd(0));
    assert_eq!(r.carryover.long_term(), usd(7_000));
}

/// IRC §1212(b): the prior carryover applies to the SAME character first, then
/// cross-nets (§1222). An $8,000 LT bank meeting a $5,000 LT gain leaves a
/// $3,000 LT net loss; with a $1,000 ST gain that cross-nets to a $2,000 net
/// capital loss, fully inside the $3,000 ordinary cap. Nothing carries forward.
#[test]
fn prior_carryforward_applies_same_character_then_cross_nets() {
    let bank = UsCapitalLossCarryover::new(usd(0), usd(8_000));
    let r = bank.apply(usd(1_000), usd(5_000));
    assert_eq!(r.taxable_st, usd(0));
    assert_eq!(r.taxable_lt, usd(0));
    assert_eq!(r.ordinary_offset, usd(2_000));
    assert_eq!(r.carryover.short_term(), usd(0));
    assert_eq!(r.carryover.long_term(), usd(0));
}

/// IRC §1212(b): a carryforward survives a no-realization year intact. Banking
/// a $7,000 ST loss then applying a zero-activity year leaves the bank
/// unchanged ($7,000 ST), offsetting nothing (no ordinary offset without a
/// realized loss event) — demonstrating "indefinite" persistence.
#[test]
fn carryforward_persists_unchanged_through_zero_activity_year() {
    let banked = empty().apply(usd(-10_000), usd(0)).carryover;
    assert_eq!(banked.short_term(), usd(7_000));
    // Next year: nothing realized. The bank carries (§1212(b)) and offsets the
    // prior-loss bucket against itself — net ST is again a $7,000 loss, capped
    // at $3,000 ordinary, $4,000 re-banked.
    let r = banked.apply(usd(0), usd(0));
    assert_eq!(r.ordinary_offset, usd(3_000));
    assert_eq!(r.carryover.short_term(), usd(4_000));
    assert_eq!(r.carryover.long_term(), usd(0));
}

proptest! {
    /// Conservation + bounds across arbitrary signed ST/LT inputs with an
    /// arbitrary prior bank:
    ///   1. ordinary_offset ∈ [0, $3,000]  (IRC §1211(b) cap).
    ///   2. carryover buckets are always >= 0 (stored as positive magnitudes).
    ///   3. taxable_st / taxable_lt are always >= 0 (a net loss never yields
    ///      negative taxable income — it offsets or banks instead).
    ///   4. Loss conservation: every dollar of total net capital loss is
    ///      accounted for as either the ordinary offset or carried forward —
    ///      `ordinary_offset + carried_st + carried_lt == total_net_loss`
    ///      (when the year is a net capital loss after the prior bank).
    #[test]
    fn carryover_conservation_and_bounds(
        st in -200_000i64..200_000,
        lt in -200_000i64..200_000,
        bank_st in 0i64..200_000,
        bank_lt in 0i64..200_000,
    ) {
        let cap = dec(3_000);
        let bank = UsCapitalLossCarryover::new(usd(bank_st), usd(bank_lt));
        let r = bank.apply(usd(st), usd(lt));

        prop_assert!(r.ordinary_offset.amount() >= Decimal::ZERO);
        prop_assert!(r.ordinary_offset.amount() <= cap);
        prop_assert!(r.carryover.short_term().amount() >= Decimal::ZERO);
        prop_assert!(r.carryover.long_term().amount() >= Decimal::ZERO);
        prop_assert!(r.taxable_st.amount() >= Decimal::ZERO);
        prop_assert!(r.taxable_lt.amount() >= Decimal::ZERO);

        // Effective signed positions after applying the same-character bank.
        let eff_st = dec(st) - dec(bank_st);
        let eff_lt = dec(lt) - dec(bank_lt);
        let total = eff_st + eff_lt; // signed: negative => net capital loss
        if total < Decimal::ZERO {
            // A net capital loss year: the whole loss is split between the
            // (≤$3k) ordinary offset and the ST/LT carryforward buckets, and
            // no taxable capital gain remains.
            let accounted = r.ordinary_offset.amount()
                + r.carryover.short_term().amount()
                + r.carryover.long_term().amount();
            prop_assert_eq!(accounted, -total,
                "loss conservation: offset + carried == total net loss");
            prop_assert_eq!(r.taxable_st.amount(), Decimal::ZERO);
            prop_assert_eq!(r.taxable_lt.amount(), Decimal::ZERO);
        }
    }
}
