//! Canadian partial superficial-loss assessment for an admitted ordinary
//! capital disposition. The caller establishes identical property, the relevant
//! taxpayer/affiliated-person scope and absence of a statutory exception. A
//! ticker match, US replacement capacity or missing history cannot establish
//! those facts. This operation does not assign a basis adjustment recipient.
//!
//! Authority: ITA 54 (superficial loss), 40(2)(g)(i), and CRA's administrative
//! partial-loss formula in 2004-0073011E5 and 2023-0972451E5. The latter confirms
//! that closing ownership includes identical holdings acquired before the
//! window. These are CRA letters reproduced by Tax Interpretations:
//! <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-54.html>
//! <https://taxinterpretations.com/cra/severed-letters/2004-0073011e5>
//! <https://taxinterpretations.com/cra/severed-letters/2023-0972451e5>

pub mod basis;
pub mod finalize;
pub mod uncertainty;

use crate::arithmetic::proportional_split_exact;
use crate::quantity::{ExactQuantity, ExactUnits};
use chrono::{Datelike, NaiveDate};
use domain::{
    currency::{CAD, Currency},
    quantity::{Quantity, Share},
};
use rust_decimal::Decimal;

/// Total acquisitions in the complete inclusive window. This is not remaining
/// replacement capacity: dispositions do not remove acquisitions from the sum.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Purchases {
    pub from: NaiveDate,
    pub through: NaiveDate,
    pub units: ExactQuantity<Share>,
}

/// All identical property owned (or rights to acquire it) at the END of this
/// date, including older holdings. A later current balance is not this fact.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClosingOwnership {
    pub at: NaiveDate,
    pub units: ExactQuantity<Share>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub disposed_at: NaiveDate,
    pub disposed_units: Quantity<Share>,
    /// Positive original loss, before this rule, in nominal CAD of the sale.
    pub loss_nominal_cad: Currency<CAD>,
    /// Last fully observed date. A window ending today requires today's
    /// end-of-day facts, not just an opening balance at today's timestamp.
    pub observed_through: NaiveDate,
    pub purchases: Option<Purchases>,
    pub closing_ownership: Option<ClosingOwnership>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Outcome {
    Pending {
        closes_at: NaiveDate,
    },
    MissingEvidence {
        closes_at: NaiveDate,
        purchases: bool,
        closing_ownership: bool,
    },
    Assessed(Assessment),
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Assessment {
    pub disposed_at: NaiveDate,
    pub closes_at: NaiveDate,
    /// Attribution follows the original disposition, not the assessment date.
    pub tax_year: i32,
    pub basis: AssessmentBasis,
    pub affected_units: ExactQuantity<Share>,
    pub denied_nominal_cad: Currency<CAD>,
    /// Other tax rules may still restrict this amount. It is not a certificate
    /// of deductibility or permission to spend an estimated tax saving.
    pub remaining_loss_nominal_cad: Currency<CAD>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AssessmentBasis {
    NoAcquisitions,
    NoClosingOwnership,
    WindowQuantities,
}

impl Assessment {
    /// Tax-only correction, attributed to the original sale and already in
    /// nominal CAD. Its eventual envelope may be recorded after window close;
    /// the accounting adapter must retain the sale's source valuation and must
    /// settle/reassess the affected year. This creates no cash or basis credit.
    /// Records ITA §40(2)(g)(i) denial; annual inclusion remains in tax projection.
    pub fn income_adjustment(
        &self,
        member: domain::id::MemberId,
    ) -> Option<cashflow::CashflowEvent> {
        nominal_adjustment(
            member,
            domain::time::Date::from_ymd(
                self.disposed_at.year(),
                self.disposed_at.month(),
                self.disposed_at.day(),
            )
            .expect("validated calendar date"),
            self.denied_nominal_cad,
            "ca_superficial_loss_adjustment".into(),
        )
    }
}

// One tax-only observation convention for denial and replayed raw-gain deltas.
fn nominal_adjustment(
    member: domain::id::MemberId,
    at: domain::time::Date,
    amount: Currency<CAD>,
    id: String,
) -> Option<cashflow::CashflowEvent> {
    use cashflow::{
        CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
    };
    if amount.amount().is_zero() {
        return None;
    }
    Some(cashflow::CashflowEvent::IncomeObserved {
        id: id.into(),
        category: "capital_gains".into(),
        member,
        amount: Currency::new(amount.amount()),
        at,
        facets: FacetBag {
            category: CategoryFacet::TaxObservation,
            path_dependence: PathDependenceFacet::Nominal,
            tax: TaxFacet::RealizedGainCA,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Cad,
        },
    })
}

/// Assess one otherwise-established ordinary capital loss. Unknown facts are
/// explicit; never substitute zero purchases or zero ownership. No income,
/// custody or pool is mutated here. Accounting must apply the assessed amount
/// to its original sale year and establish any separate ITA 53(1)(f) addition.
/// ITA §54 and §40(2)(g)(i); partial-loss quantities follow the cited CRA letters.
pub fn assess(request: Request) -> Result<Outcome, &'static str> {
    let (from, closes_at) =
        crate::replacement_window::Window::STATUTORY.bounds(request.disposed_at)?;
    let sold = request.disposed_units.amount();
    let loss = request.loss_nominal_cad.amount();
    if sold <= Decimal::ZERO || loss <= Decimal::ZERO {
        return Err("superficial-loss assessment requires positive disposed units and loss");
    }
    if request.observed_through < request.disposed_at {
        return Err("superficial-loss observation precedes its disposition");
    }
    if let Some(p) = &request.purchases {
        if p.from != from || p.through != closes_at {
            return Err("acquisition evidence must cover exactly the complete replacement window");
        }
        if p.through > request.observed_through {
            return Err("acquisition evidence contains unobserved future facts");
        }
    }
    if let Some(o) = &request.closing_ownership {
        if o.at != closes_at {
            return Err("ownership evidence must describe the exact window close");
        }
        if o.at > request.observed_through {
            return Err("ownership evidence contains unobserved future facts");
        }
    }
    if request.observed_through < closes_at {
        return Ok(Outcome::Pending { closes_at });
    }
    // Either complete zero observation rules out a required condition. This
    // is a structural result from an observed fact, not an assumption that a
    // missing quantity is zero. Positive assessments require both observations.
    let (affected, basis) = match (&request.purchases, &request.closing_ownership) {
        (Some(p), _) if p.units.amount() == Decimal::ZERO => {
            (ExactUnits::default(), AssessmentBasis::NoAcquisitions)
        }
        (_, Some(o)) if o.units.amount() == Decimal::ZERO => {
            (ExactUnits::default(), AssessmentBasis::NoClosingOwnership)
        }
        (Some(p), Some(o)) => (
            ExactUnits::from_decimal(sold)
                .min(p.units.amount())
                .min(o.units.amount()),
            AssessmentBasis::WindowQuantities,
        ),
        _ => {
            return Ok(Outcome::MissingEvidence {
                closes_at,
                purchases: request.purchases.is_none(),
                closing_ownership: request.closing_ownership.is_none(),
            });
        }
    };
    // Keep the complete rational product until the one final rounding. Using
    // a common representable grid for both pieces also preserves the original
    // loss exactly, without requiring either intermediate product to fit.
    let (denied, remaining) =
        proportional_split_exact(loss, &affected, &ExactUnits::from_decimal(sold))
            .filter(|(denied, remaining)| {
                affected == Decimal::ZERO
                    || affected == sold
                    || (*denied > Decimal::ZERO && *remaining > Decimal::ZERO)
            })
            .ok_or("partial superficial-loss calculation exceeds supported Decimal precision")?;
    if loss - remaining != denied || denied + remaining != loss {
        return Err("superficial-loss allocation loses monetary precision");
    }
    Ok(Outcome::Assessed(Assessment {
        disposed_at: request.disposed_at,
        closes_at,
        tax_year: request.disposed_at.year(),
        basis,
        affected_units: ExactQuantity::new(affected),
        denied_nominal_cad: Currency::new(denied),
        remaining_loss_nominal_cad: Currency::new(remaining),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aggregate_evidence_remains_exact_beyond_one_decimal() {
        let mut r = request(100, 79, 100, 100);
        let acquired: ExactUnits = "79.0000000000000000000000000001".parse().unwrap();
        assert!(acquired.to_decimal().is_none());
        r.purchases.as_mut().unwrap().units = ExactQuantity::new(acquired.clone());
        let saved = serde_json::to_string(r.purchases.as_ref().unwrap()).unwrap();
        assert_eq!(
            serde_json::from_str::<Purchases>(&saved).unwrap(),
            r.purchases.clone().unwrap()
        );
        let a = result(r);
        assert_eq!(a.affected_units.amount(), acquired);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(79));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(21));

        let mut r = request(1, 1, 1, 100);
        let large: ExactUnits = "79228162514264337593543950336".parse().unwrap();
        r.purchases.as_mut().unwrap().units = ExactQuantity::new(large.clone());
        r.closing_ownership.as_mut().unwrap().units = ExactQuantity::new(large);
        let a = result(r);
        assert_eq!(a.affected_units.amount(), Decimal::ONE);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(100));
    }
    fn date(y: i32, m: u32, d: u32) -> NaiveDate {
        NaiveDate::from_ymd_opt(y, m, d).unwrap()
    }
    fn request(sold: i64, purchased: i64, owned: i64, loss: i64) -> Request {
        let disposed_at = date(2026, 12, 15);
        let (from, through) = crate::replacement_window::Window::STATUTORY
            .bounds(disposed_at)
            .unwrap();
        Request {
            disposed_at,
            disposed_units: Quantity::new(Decimal::from(sold)),
            loss_nominal_cad: Currency::new(Decimal::from(loss)),
            observed_through: through,
            purchases: Some(Purchases {
                from,
                through,
                units: Quantity::new(Decimal::from(purchased)).into(),
            }),
            closing_ownership: Some(ClosingOwnership {
                at: through,
                units: Quantity::new(Decimal::from(owned)).into(),
            }),
        }
    }
    fn result(r: Request) -> Assessment {
        let Outcome::Assessed(a) = assess(r.clone()).unwrap() else {
            panic!("missing assessment")
        };
        a
    }

    #[test]
    fn cra_partial_loss_examples_keep_original_year_and_include_old_holdings() {
        // CRA 2004-0073011E5: 50 sold, 20 acquired, 20 left; 40% denied.
        let a = result(request(50, 20, 20, 1_000));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(400));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(600));
        assert_eq!(a.tax_year, 2026);
        assert_eq!(a.closes_at, date(2027, 1, 14));
        // CRA 2023-0972451E5: 3 sold, 4 bought, 2 left (including 1
        // acquired before the window): $20 of the $30 loss is denied.
        let a = result(request(3, 4, 2, 30));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(20));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(10));
    }

    #[test]
    fn zero_ownership_and_zero_purchases_are_facts_not_missing_defaults() {
        for r in [request(10, 10, 0, 100), request(10, 0, 10, 100)] {
            let a = result(r.clone());
            assert_eq!(a.denied_nominal_cad.amount(), Decimal::ZERO);
            assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::from(100));
        }
        let a = result(request(10, 15, 30, 100));
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(100));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::ZERO);
    }

    #[test]
    fn open_window_and_incomplete_closed_window_do_not_clear_the_loss() {
        let mut r = request(10, 10, 10, 100);
        r.purchases = None;
        r.closing_ownership = None;
        r.observed_through = date(2027, 1, 13);
        assert_eq!(
            assess(r.clone()).unwrap(),
            Outcome::Pending {
                closes_at: date(2027, 1, 14)
            }
        );
        r.observed_through = date(2027, 1, 14);
        assert_eq!(
            assess(r.clone()).unwrap(),
            Outcome::MissingEvidence {
                closes_at: date(2027, 1, 14),
                purchases: true,
                closing_ownership: true
            }
        );
        r.purchases = request(10, 10, 10, 100).purchases;
        assert!(matches!(
            assess(r.clone()).unwrap(),
            Outcome::MissingEvidence {
                purchases: false,
                closing_ownership: true,
                ..
            }
        ));
        r.purchases = request(10, 0, 10, 100).purchases;
        let a = result(r.clone());
        assert_eq!(a.basis, AssessmentBasis::NoAcquisitions);
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::ZERO);
        r.purchases = None;
        r.closing_ownership = request(10, 10, 0, 100).closing_ownership;
        let a = result(r.clone());
        assert_eq!(a.basis, AssessmentBasis::NoClosingOwnership);
        assert!(a.income_adjustment(domain::id::MemberId::new()).is_none());
    }

    #[test]
    fn reject_wrong_dates_future_observations_and_negative_quantities() {
        // Aggregate quantities reject negative evidence at decoding, before
        // assessment. Negative disposed quantities and losses still use its gate.
        assert!(serde_json::from_str::<ExactQuantity<Share>>("\"-1\"").is_err());
        let base = request(10, 10, 10, 100);
        let mut r = base.clone();
        r.observed_through = date(2027, 1, 13);
        assert!(assess(r.clone()).is_err());
        let mut r = base.clone();
        r.closing_ownership.as_mut().unwrap().at = date(2027, 1, 15);
        assert!(assess(r.clone()).is_err());
        let mut r = base.clone();
        r.purchases.as_mut().unwrap().from = date(2026, 11, 16);
        assert!(assess(r.clone()).is_err());
        for r in [request(0, 10, 10, 100), request(10, 10, 10, -1)] {
            assert!(assess(r.clone()).is_err());
        }
    }

    #[test]
    fn fractional_units_conserve_nominal_loss_without_float_conversion() {
        let mut r = request(3, 4, 2, 30);
        r.disposed_units = Quantity::new(Decimal::new(3, 1));
        r.purchases.as_mut().unwrap().units = Quantity::new(Decimal::new(4, 1)).into();
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::new(2, 1)).into();
        let a = result(r.clone());
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::from(20));
        assert_eq!(
            a.denied_nominal_cad.amount() + a.remaining_loss_nominal_cad.amount(),
            r.loss_nominal_cad.amount()
        );
    }

    #[test]
    fn intermediate_decimal_underflow_does_not_erase_a_representable_loss() {
        let mut r = request(2, 1, 1, 1);
        r.loss_nominal_cad = Currency::new(Decimal::new(1, 20));
        r.disposed_units = Quantity::new(Decimal::new(2, 20));
        r.purchases.as_mut().unwrap().units = Quantity::new(Decimal::new(1, 20)).into();
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::new(1, 20)).into();
        let a = result(r.clone());
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::new(5, 21));
        assert_eq!(a.remaining_loss_nominal_cad.amount(), Decimal::new(5, 21));
        // A positive rounded intermediate is also unsafe: 6e-15 * 1e-14
        // rounds from 6e-29 to 1e-28, which would inflate the denial to 5e-15.
        r.loss_nominal_cad = Currency::new(Decimal::new(6, 15));
        r.disposed_units = Quantity::new(Decimal::new(2, 14));
        r.purchases.as_mut().unwrap().units = Quantity::new(Decimal::new(1, 14)).into();
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::new(1, 14)).into();
        let a = result(r.clone());
        assert_eq!(a.denied_nominal_cad.amount(), Decimal::new(3, 15));
        r.loss_nominal_cad = Currency::new(Decimal::MAX);
        r.disposed_units = Quantity::new(Decimal::from(3));
        r.purchases.as_mut().unwrap().units = Quantity::new(Decimal::from(2)).into();
        r.closing_ownership.as_mut().unwrap().units = Quantity::new(Decimal::from(2)).into();
        let a = result(r.clone());
        assert_eq!(
            a.denied_nominal_cad.amount() + a.remaining_loss_nominal_cad.amount(),
            Decimal::MAX
        );
    }

    #[test]
    fn native_partial_loss_with_long_coefficients_rounds_only_the_final_allocation() {
        // Captured from the synthetic paired native rebalancing fixture. The
        // product cannot fit in Decimal, although the $59.39 allocation can.
        // Expected value independently calculated with Python Fraction and
        // Decimal at 100-digit precision, then rounded once to the common grid.
        let mut r = request(2, 1, 1, 1);
        r.loss_nominal_cad = Currency::new("3187.4290678330626016626325696".parse().unwrap());
        r.disposed_units = Quantity::new("40.18680826620348".parse().unwrap());
        r.purchases.as_mut().unwrap().units =
            Quantity::new("0.7487674222769776".parse().unwrap()).into();
        r.closing_ownership.as_mut().unwrap().units = r.disposed_units.into();
        let assessed = result(r.clone());
        assert_eq!(
            assessed.denied_nominal_cad.amount(),
            "59.3887185815451753431671341".parse::<Decimal>().unwrap()
        );
        assert_eq!(
            assessed.denied_nominal_cad.amount() + assessed.remaining_loss_nominal_cad.amount(),
            r.loss_nominal_cad.amount()
        );
        // Share denomination cannot change the monetary assessment.
        r.disposed_units = Quantity::new(r.disposed_units.amount() * Decimal::from(1000));
        r.purchases.as_mut().unwrap().units = Quantity::new(
            r.purchases
                .as_ref()
                .unwrap()
                .units
                .amount()
                .to_decimal()
                .unwrap()
                * Decimal::from(1000),
        )
        .into();
        r.closing_ownership.as_mut().unwrap().units = r.disposed_units.into();
        assert_eq!(
            result(r.clone()).denied_nominal_cad,
            assessed.denied_nominal_cad
        );
    }

    #[test]
    fn partial_loss_cannot_silently_round_away_either_positive_piece() {
        let mut r = request(3, 1, 1, 1);
        r.loss_nominal_cad = Currency::new(Decimal::new(1, 28));
        assert!(assess(r.clone()).is_err());
        r.purchases.as_mut().unwrap().units = Quantity::new(Decimal::from(2)).into();
        r.closing_ownership.as_mut().unwrap().units = r.disposed_units.into();
        assert!(assess(r.clone()).is_err());
    }
}
