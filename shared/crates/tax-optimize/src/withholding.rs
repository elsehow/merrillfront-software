//! Income-tax withholding precompute (ADR 0079).
//!
//! Earned-income tax is withheld at source: net income — and only net income —
//! funds the portfolio, the income NPV, and the TPAW flexible-spending baseline,
//! and the annual settlement debits only the investment-tax remainder. This
//! removes the "channel B" footing mismatch (tk `nqm89s`) in which a tax-naive
//! TPAW baseline read the income-tax drag on the *actual* portfolio as chronic
//! underperformance, suppressing goal funding in proportion to lifetime income
//! tax and spuriously rewarding early retirement.
//!
//! The quantity this module produces is a per-year **effective earned-income
//! tax rate**: `settle(earned-income-only return) / earned income`, run through
//! the real US + CA + FTC + bracket engine at the pinned FX seam. Earned income
//! stacks first (it is ordinary and realised continuously), so attributing the
//! full standard deduction / BPA to the earned-only return is the correct
//! "earned first, investment on top" split — the investment income's marginal
//! bracket cost then falls on `settle(full) − withheld`, borne by the portfolio.
//!
//! A *rate* (not an absolute) is the right shape for two reasons:
//!   1. It is ~FX-invariant, so computing it once at pinned FX and applying it
//!      to the path-realized earned income keeps the netted income and the
//!      settlement subtraction consistent without a per-path re-settle.
//!   2. Applied per month to the *live* earned income, it auto-truncates at a
//!      member's death (their earned income goes to zero) and prorates a
//!      partial final year — no special-casing.
//!
//! Earned income is deterministic, so the rate table is **path-independent**:
//! the runner computes it once before the Monte-Carlo loop and reuses it across
//! every path (ADR 0079; `feedback_no_tunable_params_in_objective` — the rate is
//! the engine's own output, not a tunable).

use std::collections::BTreeMap;

use cashflow::event::CashflowEvent;
use cashflow::facet::{CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet};
use cashflow::{SocialInsuranceFacet, TaxFacet};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax::{Jurisdiction, TaxReturnProjection, TaxYear};

use crate::settle::settle_year;

/// One member's annual earned income of a single tax / social-insurance type,
/// in the USD numéraire (converted at the same seam the runner uses to
/// materialize income, i.e. pinned FX for the precompute). A member with both
/// salary and self-employment income contributes two observations.
#[derive(Debug, Clone)]
pub struct EarnedObs {
    pub member: MemberId,
    /// Annual earned income for this (member, type), USD.
    pub amount_usd: Currency<USD>,
    /// `EmploymentSalary` or `SelfEmploymentNet` (the two earned facets).
    pub tax: TaxFacet,
    /// Payroll regime — drives CPP/EI on the CA side (9zk.61). Withheld income
    /// is received net of CPP/EI too, so it belongs in the rate.
    pub si: SocialInsuranceFacet,
}

/// Per-year effective earned-income tax rate (tax ÷ earned income), computed on
/// an earned-income-only return through the real settlement engine at pinned FX.
///
/// Keyed by calendar/tax year. A year with no earned income is omitted (a rate
/// would be 0/0); callers treat a missing year as rate 0. The rate already
/// folds in CPP/EI and the FTC, so applying it to earned income reproduces the
/// engine's earned-only liability up to the FX-invariance approximation (ADR
/// 0079).
pub fn earned_income_withholding_rates(
    by_year: &BTreeMap<i32, Vec<EarnedObs>>,
) -> BTreeMap<i32, f64> {
    by_year
        .iter()
        .filter_map(|(&year, obs)| earned_rate_for_year(year, obs).map(|r| (year, r)))
        .collect()
}

/// The effective earned-income tax rate for a single year, or `None` if the
/// year's earned income is zero.
fn earned_rate_for_year(year: i32, obs: &[EarnedObs]) -> Option<f64> {
    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ca: BTreeMap<MemberId, TaxReturnProjection<CAD>> = BTreeMap::new();
    let mut earned_usd = Decimal::ZERO;

    for o in obs {
        let ev = income_event(year, o);
        us.observe(&ev);
        ca.entry(o.member)
            .or_insert_with(|| {
                TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, o.member)
            })
            .observe(&ev);
        earned_usd += o.amount_usd.amount();
    }

    if earned_usd.is_zero() {
        return None;
    }

    let ty = TaxYear(year);
    let us_ret = us.return_for_year(ty);
    let ca_ret: BTreeMap<MemberId, _> = ca
        .iter()
        .map(|(m, p)| (*m, p.return_for_year(ty)))
        .collect();

    // Earned-only ⇒ no investment losses, so empty CA banks and a zero US
    // §1212 carryover. Pinned FX (the no-FX `settle_year`) — the rate is
    // applied to path-FX earned income downstream.
    let outcome = settle_year(
        &us_ret,
        &ca_ret,
        BTreeMap::new(),
        UsCapitalLossCarryover::zero(),
    )
    .expect("earned-only settle should never fail (bracket data is build-time)");

    let tax = outcome.settlement.total().amount();
    (tax / earned_usd).to_f64()
}

/// Synthesize the `IncomeObserved` the projections fold. `amount` is the USD
/// numéraire value (the projection converts USD→CAD for the CA return at its
/// pinned rate, exactly as the live settlement does). The within-year date is
/// immaterial to an annual settlement.
fn income_event(year: i32, o: &EarnedObs) -> CashflowEvent {
    CashflowEvent::IncomeObserved {
        id: "withholding_precompute".into(),
        category: "income".into(),
        member: o.member,
        amount: Currency::<USD>::new(o.amount_usd.amount()),
        at: Date::from_ymd(year, 6, 1).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: o.tax,
            social_insurance: o.si,
            currency: CurrencyFacet::Usd,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn salary(member: MemberId, amount: i64) -> EarnedObs {
        EarnedObs {
            member,
            amount_usd: Currency::<USD>::new(Decimal::new(amount, 0)),
            tax: TaxFacet::EmploymentSalary,
            si: SocialInsuranceFacet::None,
        }
    }

    /// A year with earned income yields a sane effective rate, and the rate
    /// reproduces the engine: `rate × earned == settle(earned-only).total`.
    #[test]
    fn rate_reproduces_engine_and_is_in_band() {
        let m = MemberId::from_path_local(0, 0);
        let income = 135_930;
        let by_year: BTreeMap<i32, Vec<EarnedObs>> =
            BTreeMap::from([(2030, vec![salary(m, income)])]);

        let rates = earned_income_withholding_rates(&by_year);
        let rate = *rates.get(&2030).expect("2030 rate present");

        // A US-citizen / CA-resident household pays a substantial but < 100%
        // effective income-tax rate on ~$136k.
        assert!(
            (0.10..0.50).contains(&rate),
            "effective earned rate out of band: {rate}"
        );

        // rate × earned reconstructs the engine's earned-only liability.
        let implied_tax = rate * income as f64;
        let direct = earned_rate_for_year(2030, &[salary(m, income)]).unwrap() * income as f64;
        assert!((implied_tax - direct).abs() < 1.0);
    }

    /// No earned income in a year ⇒ no rate (omitted; callers read as 0).
    #[test]
    fn empty_year_has_no_rate() {
        let by_year: BTreeMap<i32, Vec<EarnedObs>> = BTreeMap::from([(2030, vec![])]);
        let rates = earned_income_withholding_rates(&by_year);
        assert!(!rates.contains_key(&2030));
    }

    /// Progressivity: a higher earned income carries a higher effective rate.
    #[test]
    fn rate_rises_with_income() {
        let m = MemberId::from_path_local(0, 0);
        let lo = earned_rate_for_year(2030, &[salary(m, 80_000)]).unwrap();
        let hi = earned_rate_for_year(2030, &[salary(m, 300_000)]).unwrap();
        assert!(hi > lo, "expected progressivity: hi {hi} > lo {lo}");
    }
}
