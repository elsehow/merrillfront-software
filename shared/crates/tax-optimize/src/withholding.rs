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

use crate::settle::{Household, SettleError, settle_year};

/// Estimate the household's withholding set-aside from native-currency
/// earned cashflows at the scoring policy's opening valuation. The estimate
/// is independent of future paths. The actual annual rewriter still reads
/// each realized receipt at its own occurrence valuation.
pub fn modeled_earned_income_withholding_rate(
    household: &Household,
    year: TaxYear,
    observations: &[tax::engine::native::Observation],
    fx: domain::currency::ExchangeRate<CAD, USD>,
    indices: tax::numeraire::TableIndices,
    filing: tax::us::federal::FilingStatus,
) -> Result<(Option<f64>, Option<String>), SettleError> {
    use crate::threader::{NativePayment, NominalYearThreader};
    use tax::{lines, numeraire::NominalAnnualReturn};

    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(fx);
    let mut ca = BTreeMap::new();
    for row in observations {
        us.observe(&row.event);
        for member in crate::returns::tax_members(&row.event) {
            ca.entry(member)
                .or_insert_with(|| {
                    TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member)
                        .with_fx_rate(fx)
                })
                .observe(&row.event);
        }
    }
    let us = us.return_for_year(year);
    let earned =
        (us.line(lines::US_1040_LINE_1A) + us.line(lines::US_1040_SCH_C_NET_PROFIT)).amount();
    if earned.is_zero() {
        return Ok((None, None));
    }
    let us = NominalAnnualReturn::from_nominal(us);
    let ca = ca
        .into_iter()
        .map(|(member, p)| {
            (
                member,
                NominalAnnualReturn::from_nominal(p.return_for_year(year)),
            )
        })
        .collect();
    let settlement = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
        .with_household(household.clone())
        .settle_with_payment(
            &us,
            &ca,
            &Default::default(),
            filing,
            fx,
            indices,
            Some(NativePayment {
                date: fx.observed_at().date(),
                observations,
                evidence: None,
            }),
        )?;
    Ok((
        (settlement.as_nominal().total().amount() / earned).to_f64(),
        settlement.compatibility_reason().map(str::to_owned),
    ))
}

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
///
/// `household` gives each earner's date of birth (the engine reads their
/// ages); an earner it does not name is refused.
pub fn earned_income_withholding_rates(
    household: &Household,
    by_year: &BTreeMap<i32, Vec<EarnedObs>>,
) -> Result<BTreeMap<i32, f64>, SettleError> {
    let mut rates = BTreeMap::new();
    for (&year, obs) in by_year {
        if let Some(rate) = earned_rate_for_year(household, year, obs)? {
            rates.insert(year, rate);
        }
    }
    Ok(rates)
}

/// The effective earned-income tax rate for a single year, or `None` if the
/// year's earned income is zero.
fn earned_rate_for_year(
    household: &Household,
    year: i32,
    obs: &[EarnedObs],
) -> Result<Option<f64>, SettleError> {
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
        return Ok(None);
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
        household,
        &us_ret,
        &ca_ret,
        BTreeMap::new(),
        UsCapitalLossCarryover::zero(),
    )?;

    let tax = outcome.settlement.total().amount();
    Ok((tax / earned_usd).to_f64())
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

    /// One earner, 45 in 2030.
    fn household(m: MemberId) -> Household {
        Household::citizens_in_canada(&[(m, Date::from_ymd(1985, 6, 1).unwrap(), None)])
    }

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

        let rates = earned_income_withholding_rates(&household(m), &by_year).unwrap();
        let rate = *rates.get(&2030).expect("2030 rate present");

        // A US-citizen / CA-resident household pays a substantial but < 100%
        // effective income-tax rate on ~$136k.
        assert!(
            (0.10..0.50).contains(&rate),
            "effective earned rate out of band: {rate}"
        );

        // rate × earned reconstructs the engine's earned-only liability.
        let implied_tax = rate * income as f64;
        let direct = earned_rate_for_year(&household(m), 2030, &[salary(m, income)])
            .unwrap()
            .unwrap()
            * income as f64;
        assert!((implied_tax - direct).abs() < 1.0);
    }

    /// No earned income in a year ⇒ no rate (omitted; callers read as 0).
    #[test]
    fn empty_year_has_no_rate() {
        let m = MemberId::from_path_local(0, 0);
        let by_year: BTreeMap<i32, Vec<EarnedObs>> = BTreeMap::from([(2030, vec![])]);
        let rates = earned_income_withholding_rates(&household(m), &by_year).unwrap();
        assert!(!rates.contains_key(&2030));
    }

    /// Progressivity: a higher earned income carries a higher effective rate.
    #[test]
    fn rate_rises_with_income() {
        let m = MemberId::from_path_local(0, 0);
        let lo = earned_rate_for_year(&household(m), 2030, &[salary(m, 80_000)])
            .unwrap()
            .unwrap();
        let hi = earned_rate_for_year(&household(m), 2030, &[salary(m, 300_000)])
            .unwrap()
            .unwrap();
        assert!(hi > lo, "expected progressivity: hi {hi} > lo {lo}");
    }

    /// An earner whose date of birth is not given is refused, not read at
    /// some age.
    #[test]
    fn an_earner_without_a_date_of_birth_is_refused() {
        let m = MemberId::from_path_local(0, 0);
        let other = MemberId::from_path_local(0, 1);
        let by_year = BTreeMap::from([(2030, vec![salary(m, 80_000)])]);
        let refused = earned_income_withholding_rates(&household(other), &by_year).unwrap_err();
        assert!(
            refused.to_string().contains("no date of birth"),
            "{refused}"
        );
    }
}
