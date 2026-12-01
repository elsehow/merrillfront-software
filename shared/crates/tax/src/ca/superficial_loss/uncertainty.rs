//! Conditional bounds from the existing assessor, not completed evidence.
//! The current disposition loss, affiliated-property scope and closing custody
//! are fixed. Earlier unresolved basis changes can alter that loss; these bounds
//! therefore do not bound tax payable, future basis or household consequences.
use super::{Outcome, Purchases, Request, assess};
use crate::quantity::ExactQuantity;
use domain::{
    currency::{CAD, Currency},
    quantity::Share,
};

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct MissingPurchaseBounds {
    pub scope: &'static str,
    pub minimum_denied_nominal_cad: Currency<CAD>,
    pub maximum_denied_nominal_cad: Currency<CAD>,
    pub observed_acquisitions: ExactQuantity<Share>,
}

/// Read the current accounted disposition through the ITA §54 finalizer's
/// shared request builder. This does not finalize its incomplete evidence or
/// assign any ITA §53(1)(f) basis recipient.
pub fn evidence_bounds(
    book: &crate::ca::acb_book::Book,
    evidence: &super::finalize::Evidence,
    observed_acquisitions: ExactQuantity<Share>,
) -> Result<Option<MissingPurchaseBounds>, &'static str> {
    match super::finalize::assess_evidence(book, evidence)? {
        None | Some(Outcome::Pending { .. }) => Ok(None),
        Some(_) => missing_purchase_bounds(
            super::finalize::loss_request(book, evidence)?,
            observed_acquisitions,
        ),
    }
}

/// Bound the ITA §54 / §40(2)(g)(i) loss denial using the SAME assessor at
/// purchase-quantity endpoints. Observed acquisitions are only a lower bound;
/// their absence is not an assertion of complete zero purchases. Saturation at
/// disposed units supplies the upper endpoint without inventing an upper bound
/// on actual purchases. No evidence, basis treatment or income is committed.
/// None means the closing window/ownership is unavailable. A collapsed interval
/// establishes only this denial amount, not who receives ITA §53(1)(f) basis.
pub fn missing_purchase_bounds(
    request: Request,
    observed_acquisitions: ExactQuantity<Share>,
) -> Result<Option<MissingPurchaseBounds>, &'static str> {
    if request.purchases.is_some() {
        return Err("missing-purchase bounds require incomplete acquisition evidence");
    }
    // Validate the original observation first. In particular, no endpoint may
    // turn an unobserved future closing balance into evidence.
    match assess(request.clone())? {
        Outcome::Pending { .. }
        | Outcome::MissingEvidence {
            closing_ownership: true,
            ..
        } => return Ok(None),
        Outcome::MissingEvidence { .. } | Outcome::Assessed(_) => {}
    }
    let (from, through) =
        crate::replacement_window::Window::STATUTORY.bounds(request.disposed_at)?;
    let lower = observed_acquisitions.amount();
    let upper = lower.clone().max(crate::quantity::ExactUnits::from_decimal(
        request.disposed_units.amount(),
    ));
    let endpoint = |units| {
        let mut hypothetical = request.clone();
        hypothetical.purchases = Some(Purchases {
            from,
            through,
            units: ExactQuantity::new(units),
        });
        match assess(hypothetical)? {
            Outcome::Assessed(result) => Ok(result.denied_nominal_cad),
            _ => Err("purchase endpoint lacks a completed ownership observation"),
        }
    };
    Ok(Some(MissingPurchaseBounds {
        scope: "current_recorded_loss_and_closing_ownership_only",
        minimum_denied_nominal_cad: endpoint(lower)?,
        maximum_denied_nominal_cad: endpoint(upper)?,
        observed_acquisitions,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::quantity::ExactUnits;
    use chrono::NaiveDate;
    use domain::quantity::Quantity;
    use rust_decimal::Decimal;

    fn date(month: u32, day: u32) -> NaiveDate {
        NaiveDate::from_ymd_opt(2026, month, day).unwrap()
    }
    fn units(n: i64) -> ExactQuantity<Share> {
        ExactQuantity::new(ExactUnits::from_decimal(Decimal::from(n)))
    }
    fn request() -> Request {
        Request {
            disposed_at: date(3, 15),
            disposed_units: Quantity::new(Decimal::from(10)),
            loss_nominal_cad: Currency::from_f64(100.),
            observed_through: date(4, 14),
            purchases: None,
            closing_ownership: Some(super::super::ClosingOwnership {
                at: date(4, 14),
                units: units(3),
            }),
        }
    }

    #[test]
    fn unknown_purchases_have_bounds_not_an_invented_zero_assessment() {
        let r = request();
        let original = r.clone();
        let bounds = missing_purchase_bounds(r.clone(), units(1))
            .unwrap()
            .unwrap();
        assert_eq!(bounds.minimum_denied_nominal_cad, Currency::from_f64(10.));
        assert_eq!(bounds.maximum_denied_nominal_cad, Currency::from_f64(30.));
        assert_eq!(r, original);
        assert!(matches!(
            assess(r).unwrap(),
            Outcome::MissingEvidence {
                purchases: true,
                ..
            }
        ));
        let unknown = missing_purchase_bounds(request(), units(0))
            .unwrap()
            .unwrap();
        assert_eq!(unknown.minimum_denied_nominal_cad, Currency::zero());
        assert_eq!(unknown.maximum_denied_nominal_cad, Currency::from_f64(30.));
    }

    #[test]
    fn saturated_observed_acquisitions_or_zero_closing_holdings_collapse_only_the_denial_range() {
        for bought in [3, 10, 1000] {
            let b = missing_purchase_bounds(request(), units(bought))
                .unwrap()
                .unwrap();
            assert_eq!(b.minimum_denied_nominal_cad, Currency::from_f64(30.));
            assert_eq!(b.minimum_denied_nominal_cad, b.maximum_denied_nominal_cad);
        }
        let mut r = request();
        r.closing_ownership.as_mut().unwrap().units = units(0);
        let b = missing_purchase_bounds(r, units(0)).unwrap().unwrap();
        assert_eq!(b.minimum_denied_nominal_cad, Currency::zero());
        assert_eq!(b.maximum_denied_nominal_cad, Currency::zero());
    }

    #[test]
    fn pending_or_missing_closing_facts_are_not_bounded_using_future_information() {
        let mut r = request();
        r.closing_ownership = None;
        assert!(
            missing_purchase_bounds(r.clone(), units(0))
                .unwrap()
                .is_none()
        );
        r.observed_through = date(3, 15);
        assert!(missing_purchase_bounds(r, units(0)).unwrap().is_none());
        let mut future = request();
        future.observed_through = date(3, 15);
        assert!(missing_purchase_bounds(future, units(0)).is_err());
    }

    #[test]
    fn every_completed_quantity_above_observed_lower_bound_lies_inside_range() {
        for lower in 0..15 {
            let b = missing_purchase_bounds(request(), units(lower))
                .unwrap()
                .unwrap();
            for bought in lower..50 {
                let mut r = request();
                r.purchases = Some(Purchases {
                    from: date(2, 13),
                    through: date(4, 14),
                    units: units(bought),
                });
                let Outcome::Assessed(a) = assess(r).unwrap() else {
                    panic!("complete fixture");
                };
                assert!(a.denied_nominal_cad.amount() >= b.minimum_denied_nominal_cad.amount());
                assert!(a.denied_nominal_cad.amount() <= b.maximum_denied_nominal_cad.amount());
            }
        }
    }
}
