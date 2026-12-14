//! CA charitable donation tax credit for in-kind gifts of publicly listed
//! securities (ITA § 118.1) plus the 0%-inclusion treatment of the donated gain
//! (ITA § 38(a.1), realized by non-emission of the gain in `sim`).
//!
//! Authority:
//! - ITA § 118.1(3) — non-refundable donation credit: lowest rate on the first
//!   $200, then 33% to the extent of taxable income in the top bracket else 29%
//!   (federal); BC § 4.4 uses its own threshold and 16.8%/20.5% tiers.
//! - ITA § 118.1(1) — "total gifts" limit B: eligible amount claimable per year
//!   ≤ 75% of net income; excess carried forward up to 5 years (§ 118.1(1)(c)).
//! - ITA § 38(a.1) — 0% capital-gains inclusion on a gift of publicly listed
//!   securities (the gain is simply not emitted at the realization site).
//!
//! The credit is non-refundable; the caller floors post-credit tax at zero.

use super::bc;
use super::federal;
use super::{CaTaxError, brackets_doc_2026};
use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;

/// Number of succeeding tax years an unclaimed donation may be carried
/// (ITA § 118.1(1)(c)).
pub const CARRYFORWARD_YEARS: usize = 5;

fn first_tier_threshold() -> Decimal {
    brackets_doc_2026()["charitable_credit_first_tier_threshold"]
        .as_i64()
        .and_then(Decimal::from_i64)
        .expect("charitable_credit_first_tier_threshold present in ca/brackets_2026.yaml")
}

fn high_rate() -> Decimal {
    brackets_doc_2026()["charitable_credit_high_rate"]
        .as_f64()
        .and_then(Decimal::from_f64)
        .expect("charitable_credit_high_rate present in ca/brackets_2026.yaml")
}

fn mid_rate() -> Decimal {
    brackets_doc_2026()["charitable_credit_mid_rate"]
        .as_f64()
        .and_then(Decimal::from_f64)
        .expect("charitable_credit_mid_rate present in ca/brackets_2026.yaml")
}

fn net_income_limit_fraction() -> Decimal {
    brackets_doc_2026()["charitable_net_income_limit"]
        .as_f64()
        .and_then(Decimal::from_f64)
        .expect("charitable_net_income_limit present in ca/brackets_2026.yaml")
}

/// Federal + BC non-refundable donation tax credit on a `claimed` eligible
/// amount, given the member's `taxable_income` (for the § 118.1(3) high-income
/// tier test). All CAD.
///
/// Federal (ITA § 118.1(3)): `lowest_rate × min(claimed, $200)` + `33% ×
/// min(above-$200, taxable_income over the top-bracket threshold)` + `29% ×`
/// the remaining above-$200. BC (§ 4.4) uses the same first-$200 structure,
/// then its own top-bracket income threshold for the 20.5% portion and 16.8%
/// for the remainder. Each jurisdiction determines its high-rate portion.
///
/// Authority: ITA § 118.1(3); BC ITA § 4.4.
pub fn donation_credit(
    claimed: Currency<CAD>,
    taxable_income: Currency<CAD>,
    tax_year: i32,
) -> Result<Currency<CAD>, CaTaxError> {
    donation_credit_at_index(
        claimed,
        taxable_income,
        tax_year,
        crate::numeraire::PriceLevel::BASE,
    )
}

/// Inputs are expressed in indexed-table units. The first $200 tier is a
/// nominal statutory amount; unlike the bracket threshold it is not indexed.
/// Authority: ITA § 118.1(3), BC ITA § 4.4.
pub fn donation_credit_at_index(
    claimed: Currency<CAD>,
    taxable_income: Currency<CAD>,
    tax_year: i32,
    index: crate::numeraire::PriceLevel,
) -> Result<Currency<CAD>, CaTaxError> {
    donation_credit_at_indices(claimed, taxable_income, tax_year, index, index)
}

/// Both inputs and result use federal indexed-CAD units. The BC top-bracket
/// threshold uses its independent provincial index; $200 remains nominal.
/// Authority: ITA § 118.1(3); BC ITA § 4.4 and § 4.52.
pub fn donation_credit_at_indices(
    claimed: Currency<CAD>,
    taxable_income: Currency<CAD>,
    tax_year: i32,
    index: crate::numeraire::PriceLevel,
    bc_index: crate::numeraire::PriceLevel,
) -> Result<Currency<CAD>, CaTaxError> {
    let claimed = claimed.amount().max(Decimal::ZERO);
    let threshold = first_tier_threshold() / index.value();
    let first_tier = claimed.min(threshold);
    let above = (claimed - threshold).max(Decimal::ZERO);

    // Federal: first-tier at the lowest marginal rate; above-$200 split between
    // the 33% high-income tier (to the extent of income in the top bracket) and
    // the 29% tier.
    let fed_lowest = federal::lowest_marginal_rate(tax_year)?;
    let top_threshold = federal::top_bracket_threshold(tax_year)?.amount();
    let income_in_top = (taxable_income.amount() - top_threshold).max(Decimal::ZERO);
    let high_portion = above.min(income_in_top);
    let mid_portion = above - high_portion;
    let fed_credit =
        first_tier * fed_lowest + high_portion * high_rate() + mid_portion * mid_rate();

    // BC has a separate high-income test. Applying 20.5% to every dollar
    // above $200 would overstate the credit below its top income bracket.
    let bc_lowest = bc::lowest_marginal_rate(tax_year)?;
    let bc_highest = bc::highest_marginal_rate(tax_year)?;
    let bc_top = bc::load_brackets(tax_year)?
        .brackets()
        .last()
        .ok_or_else(|| CaTaxError::Malformed("missing BC top bracket".into()))?
        .threshold
        .amount();
    let bc_top = bc_top * bc_index.value() / index.value();
    let bc_high_portion = above.min((taxable_income.amount() - bc_top).max(Decimal::ZERO));
    let bc_credit = first_tier * bc_lowest
        + bc_high_portion * bc_highest
        + (above - bc_high_portion) * bc::charitable_mid_rate(tax_year)?;

    Ok(Currency::new(fed_credit + bc_credit))
}

/// Five-vintage donation carryover (ITA § 118.1(1)(c)). `buckets[k]` holds
/// carried donation dollars with `k + 1` years of remaining life at the start of
/// the current year (`buckets[0]` oldest). Stored as positive magnitudes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CaCharitableCarryforward {
    buckets: [Currency<CAD>; CARRYFORWARD_YEARS],
}

impl Default for CaCharitableCarryforward {
    fn default() -> Self {
        Self::zero()
    }
}

/// The eligible amount claimable this year and the aged-forward carryover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DonationClaimResult {
    /// Eligible donation amount claimed this year (≤ 75% of net income), the
    /// base [`donation_credit`] is computed on.
    pub claimed: Currency<CAD>,
    /// The carryover threaded to next year (excess current gift + surviving
    /// prior carryovers; oldest expiring vintage dropped).
    pub carryforward: CaCharitableCarryforward,
}

impl CaCharitableCarryforward {
    /// Re-express monetary units without consuming or aging any vintage.
    /// Preserves vintages under ITA § 118.1(1)(c); this operation only changes units.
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

    /// Empty carryover — the per-path seed before any gift (ITA § 118.1(1)(c)).
    pub fn zero() -> Self {
        Self {
            buckets: [Currency::new(Decimal::ZERO); CARRYFORWARD_YEARS],
        }
    }

    /// Total carried donation dollars across all vintages (ITA § 118.1(1)(c)).
    pub fn total(self) -> Currency<CAD> {
        Currency::new(self.buckets.iter().map(|c| c.amount()).sum())
    }

    /// Apply one tax year: claim `current_gift` plus prior carryovers against the
    /// 75%-of-net-income ceiling (ITA § 118.1(1) limit B), current-year first
    /// then carryovers oldest-first, carrying the excess forward and expiring any
    /// vintage past its 5-year life. Returns the eligible amount claimed (feed it
    /// to [`donation_credit`]).
    ///
    /// Authority: ITA § 118.1(1), § 118.1(1)(c).
    pub fn apply(
        self,
        net_income: Currency<CAD>,
        current_gift: Currency<CAD>,
    ) -> DonationClaimResult {
        let limit = (net_income.amount() * net_income_limit_fraction()).max(Decimal::ZERO);
        let gift = current_gift.amount().max(Decimal::ZERO);

        let mut claimed = gift.min(limit);
        let mut room = limit - claimed;
        let excess_current = gift - claimed;

        let mut after_use = [Decimal::ZERO; CARRYFORWARD_YEARS];
        for (slot, bucket) in after_use.iter_mut().zip(self.buckets.iter()) {
            let used = bucket.amount().min(room);
            claimed += used;
            room -= used;
            *slot = bucket.amount() - used;
        }

        let mut next = [Currency::new(Decimal::ZERO); CARRYFORWARD_YEARS];
        for k in 0..CARRYFORWARD_YEARS - 1 {
            next[k] = Currency::new(after_use[k + 1]);
        }
        next[CARRYFORWARD_YEARS - 1] = Currency::new(excess_current);

        DonationClaimResult {
            claimed: Currency::new(claimed),
            carryforward: Self { buckets: next },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cad(x: i64) -> Currency<CAD> {
        Currency::new(Decimal::new(x, 0))
    }

    #[test]
    fn claim_capped_at_seventy_five_percent_of_net_income() {
        // Net income $200k → 75% cap $150k; a $400k gift claims $150k, carries $250k.
        let r = CaCharitableCarryforward::zero().apply(cad(200_000), cad(400_000));
        assert_eq!(r.claimed, cad(150_000));
        assert_eq!(r.carryforward.total(), cad(250_000));
    }

    #[test]
    fn carryover_expires_after_five_years() {
        let mut cf = CaCharitableCarryforward::zero()
            .apply(cad(0), cad(100_000)) // net income 0 ⇒ all carries
            .carryforward;
        assert_eq!(cf.total(), cad(100_000));
        for _ in 0..CARRYFORWARD_YEARS {
            cf = cf.apply(cad(0), cad(0)).carryforward;
        }
        assert_eq!(cf.total(), cad(0));
    }

    #[test]
    fn credit_first_200_at_lowest_then_high_low_tiers() {
        // High taxable income ($500k > top threshold $258,482) so the entire
        // above-$200 amount gets the 33% federal high tier + BC highest rate.
        // Federal: 200×0.14 + 99_800×0.33 ; BC: 200×0.056 + 99_800×0.205.
        let credit = donation_credit(cad(100_000), cad(500_000), 2026).unwrap();
        let expect = Decimal::new(200, 0) * Decimal::from_f64(0.14).unwrap()
            + Decimal::new(99_800, 0) * Decimal::from_f64(0.33).unwrap()
            + Decimal::new(200, 0) * Decimal::from_f64(0.056).unwrap()
            + Decimal::new(99_800, 0) * Decimal::from_f64(0.205).unwrap();
        assert_eq!(credit.amount(), expect);
    }

    #[test]
    fn credit_uses_29_percent_tier_when_below_top_bracket() {
        // Low taxable income (below the top threshold) ⇒ above-$200 federal tier
        // is 29%, not 33%; the provincial excess-gift rate is 16.8%.
        let credit = donation_credit(cad(10_200), cad(50_000), 2026).unwrap();
        let expect = Decimal::new(200, 0) * Decimal::from_f64(0.14).unwrap()
            + Decimal::new(10_000, 0) * Decimal::from_f64(0.29).unwrap()
            + Decimal::new(200, 0) * Decimal::from_f64(0.056).unwrap()
            + Decimal::new(10_000, 0) * Decimal::from_f64(0.168).unwrap();
        assert_eq!(credit.amount(), expect);
    }

    #[test]
    fn bc_high_credit_is_limited_by_its_own_top_bracket_income() {
        // BC's 20.5% applies only to income above its $265,545 threshold;
        // the remainder above the first $200 receives 16.8%. The federal
        // threshold is different ($258,482), so the two splits cannot share
        // one high-income portion. Hand-computed combined credit amounts.
        for (income, cents) in [(265_545, 490_172), (267_545, 505_572), (275_545, 538_920)] {
            assert_eq!(
                donation_credit(cad(10_200), cad(income), 2026)
                    .unwrap()
                    .amount(),
                Decimal::new(cents, 2),
                "taxable income {income}"
            );
        }
    }

    #[test]
    fn zero_gift_is_inert() {
        let r = CaCharitableCarryforward::zero().apply(cad(200_000), cad(0));
        assert_eq!(r.claimed, cad(0));
        assert_eq!(r.carryforward.total(), cad(0));
        assert_eq!(donation_credit(cad(0), cad(200_000), 2026).unwrap(), cad(0));
    }
}
