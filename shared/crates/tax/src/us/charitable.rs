//! US charitable contribution deduction for in-kind gifts of long-term
//! appreciated capital-gain property (IRC § 170).
//!
//! Authority:
//! - IRC § 170(a) — charitable contribution deduction
//! - IRC § 170(b)(1)(C)(i) — 30%-of-AGI ceiling for capital-gain property gifted
//!   at fair market value to public charities
//! - IRC § 170(d)(1) — 5-year carryover of the excess, current-year gifts taking
//!   precedence over carryovers within the ceiling
//! - IRC § 170(e)(1) — gifts of long-term appreciated publicly traded securities
//!   are NOT reduced to basis (FMV deduction)
//!
//! No capital gain is recognized on the gifted shares (§ 170 in-kind transfer);
//! that suppression lives at the realization site in `sim`. This module is the
//! pure deduction-limit + carryover arithmetic, patterned on
//! [`crate::us::loss_carryover::UsCapitalLossCarryover`].

use domain::currency::{Currency, USD};
use rust_decimal::Decimal;

/// Number of succeeding tax years an unused contribution may be carried
/// (IRC § 170(d)(1)).
pub const CARRYFORWARD_YEARS: usize = 5;

/// 30%-of-AGI deduction ceiling for capital-gain property (IRC § 170(b)(1)(C)(i)),
/// read from the vendored 2026 data.
fn agi_limit_fraction() -> Decimal {
    use rust_decimal::prelude::FromPrimitive;
    super::brackets_doc_2026()["charitable_capital_gain_property_agi_limit"]
        .as_f64()
        .and_then(Decimal::from_f64)
        .expect("charitable_capital_gain_property_agi_limit present in us/brackets_2026.yaml")
}

/// Five-vintage charitable-deduction carryover (IRC § 170(d)(1)).
///
/// `buckets[k]` holds carried dollars with exactly `k + 1` years of remaining
/// life at the start of the current tax year (so `buckets[0]` is the oldest —
/// its last usable year — and `buckets[4]` the newest). Stored as positive
/// magnitudes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UsCharitableCarryforward {
    buckets: [Currency<USD>; CARRYFORWARD_YEARS],
}

impl Default for UsCharitableCarryforward {
    fn default() -> Self {
        Self::zero()
    }
}

/// The deduction allowed this year and the aged-forward carryover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CharitableDeductionResult {
    /// Charitable deduction allowed this year (current gift + carryovers, capped
    /// at 30% of AGI).
    pub deduction: Currency<USD>,
    /// The carryover threaded to the next year (excess of this year's gift +
    /// surviving prior carryovers; oldest expiring vintage dropped).
    pub carryforward: UsCharitableCarryforward,
}

impl UsCharitableCarryforward {
    /// Re-express monetary units without consuming or aging any vintage.
    /// Preserves vintages under IRC § 170(d)(1); this operation only changes units.
    pub fn scaled(self, factor: Decimal) -> Self {
        assert!(
            factor > Decimal::ZERO,
            "carryforward unit scale must be positive"
        );
        Self {
            buckets: self
                .buckets
                .map(|amount| Currency::new(amount.amount() * factor)),
        }
    }

    /// Empty carryover — the per-path seed before any gift (IRC § 170(d)(1)).
    pub fn zero() -> Self {
        Self {
            buckets: [Currency::new(Decimal::ZERO); CARRYFORWARD_YEARS],
        }
    }

    /// Total carried dollars across all surviving vintages (IRC § 170(d)(1)).
    pub fn total(self) -> Currency<USD> {
        Currency::new(self.buckets.iter().map(|c| c.amount()).sum())
    }

    /// Apply one tax year: deduct `current_gift` (FMV of in-kind appreciated
    /// property) plus prior carryovers against the 30%-of-AGI ceiling
    /// (IRC § 170(b)(1)(C)(i)), current-year first then carryovers oldest-first
    /// (IRC § 170(d)(1)), carrying the excess forward and expiring any vintage
    /// that has exhausted its 5-year life.
    ///
    /// Authority: IRC § 170(b)(1)(C)(i), § 170(d)(1).
    pub fn apply(
        self,
        agi: Currency<USD>,
        current_gift: Currency<USD>,
    ) -> CharitableDeductionResult {
        let limit = (agi.amount() * agi_limit_fraction()).max(Decimal::ZERO);
        let gift = current_gift.amount().max(Decimal::ZERO);

        // Current-year contributions take precedence within the ceiling.
        let mut deduction = gift.min(limit);
        let mut room = limit - deduction;
        let excess_current = gift - deduction;

        // Carryovers oldest-first (buckets[0] is the oldest = last usable year).
        let mut after_use = [Decimal::ZERO; CARRYFORWARD_YEARS];
        for (slot, bucket) in after_use.iter_mut().zip(self.buckets.iter()) {
            let used = bucket.amount().min(room);
            deduction += used;
            room -= used;
            *slot = bucket.amount() - used;
        }

        // Age forward: a vintage with `k+1` years left now has `k` years — index
        // `k` moves to `k-1`. `after_use[0]` (0 years left) expires and is
        // dropped. This year's unused current gift enters with full 5-year life.
        let mut next = [Currency::new(Decimal::ZERO); CARRYFORWARD_YEARS];
        for k in 0..CARRYFORWARD_YEARS - 1 {
            next[k] = Currency::new(after_use[k + 1]);
        }
        next[CARRYFORWARD_YEARS - 1] = Currency::new(excess_current);

        CharitableDeductionResult {
            deduction: Currency::new(deduction),
            carryforward: Self { buckets: next },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::prelude::FromPrimitive;
    use test_support::usd;

    #[test]
    fn fully_deductible_under_the_cap() {
        // AGI $1M → 30% cap $300k; a $100k gift is fully deductible, no carry.
        let r = UsCharitableCarryforward::zero().apply(usd(1_000_000), usd(100_000));
        assert_eq!(r.deduction, usd(100_000));
        assert_eq!(r.carryforward.total(), usd(0));
    }

    #[test]
    fn capped_at_thirty_percent_excess_carries() {
        // AGI $200k → cap $60k; a $400k gift deducts $60k, carries $340k.
        let r = UsCharitableCarryforward::zero().apply(usd(200_000), usd(400_000));
        assert_eq!(r.deduction, usd(60_000));
        assert_eq!(r.carryforward.total(), usd(340_000));
    }

    #[test]
    fn current_year_precedes_carryover_within_cap() {
        // Seed a $50k carryover, then a year with AGI $200k (cap $60k) and a
        // $40k current gift: current $40k first, then $20k of carryover; $30k
        // of carryover survives.
        let seeded = UsCharitableCarryforward::zero()
            .apply(usd(0), usd(50_000)) // AGI 0 ⇒ all $50k carries
            .carryforward;
        assert_eq!(seeded.total(), usd(50_000));
        let r = seeded.apply(usd(200_000), usd(40_000));
        assert_eq!(r.deduction, usd(60_000));
        assert_eq!(r.carryforward.total(), usd(30_000));
    }

    #[test]
    fn carryover_expires_after_five_years() {
        // $100k excess created (AGI 0), then 5 years with no room (AGI 0) — on
        // the 6th apply the original vintage has expired unused.
        let mut cf = UsCharitableCarryforward::zero()
            .apply(usd(0), usd(100_000))
            .carryforward;
        assert_eq!(cf.total(), usd(100_000));
        for _ in 0..CARRYFORWARD_YEARS {
            cf = cf.apply(usd(0), usd(0)).carryforward;
        }
        assert_eq!(cf.total(), usd(0), "vintage should expire after 5 years");
    }

    #[test]
    fn carryover_used_within_five_years_is_not_lost() {
        // $100k excess, then 4 dry years, then a high-AGI year that absorbs it.
        let mut cf = UsCharitableCarryforward::zero()
            .apply(usd(0), usd(100_000))
            .carryforward;
        for _ in 0..CARRYFORWARD_YEARS - 1 {
            cf = cf.apply(usd(0), usd(0)).carryforward;
        }
        let r = cf.apply(usd(10_000_000), usd(0)); // cap $3M absorbs the $100k
        assert_eq!(r.deduction, usd(100_000));
        assert_eq!(r.carryforward.total(), usd(0));
    }

    #[test]
    fn zero_gift_zero_carryforward_is_inert() {
        let r = UsCharitableCarryforward::zero().apply(usd(500_000), usd(0));
        assert_eq!(r.deduction, usd(0));
        assert_eq!(r.carryforward.total(), usd(0));
    }

    #[test]
    fn limit_fraction_is_thirty_percent() {
        assert_eq!(agi_limit_fraction(), Decimal::from_f64(0.30).unwrap());
    }
}
