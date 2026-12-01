use super::*;
use crate::ca::superficial_loss::AssessmentBasis;
use crate::quantity::ExactQuantity;
use chrono::NaiveDate;
use domain::{currency::CAD, quantity::Share};

fn units(value: &str) -> ExactUnits {
    ExactUnits::from_decimal(value.parse().unwrap())
}
fn assessment(money: &str, affected: &str) -> Assessment {
    Assessment {
        disposed_at: NaiveDate::from_ymd_opt(2022, 3, 15).unwrap(),
        closes_at: NaiveDate::from_ymd_opt(2022, 4, 14).unwrap(),
        tax_year: 2022,
        basis: AssessmentBasis::WindowQuantities,
        affected_units: ExactQuantity::<Share>::new(units(affected)),
        denied_nominal_cad: Currency::<CAD>::new(money.parse().unwrap()),
        remaining_loss_nominal_cad: Currency::zero(),
    }
}
fn owners(values: &[(&str, &str)]) -> BTreeMap<MemberId, OwnerReplacement> {
    values
        .iter()
        .enumerate()
        .map(|(i, (bought, held))| {
            (
                MemberId::from_path_local(1, i as u64),
                OwnerReplacement {
                    acquired: units(bought),
                    held: units(held),
                    account: AccountId::from_path_local(2, i as u64),
                    lot: LotId::from_path_local(3, i as u64),
                },
            )
        })
        .collect()
}

#[test]
fn affiliated_replacement_weights_allocate_one_assessed_loss() {
    // CRA2022-0940941C6's 1000/2000/500 ownership weights, with admitted
    // taxable recipients here. This function does not admit RRSP treatment.
    let a = assessment("10000", "2000");
    let treatment = owner_capped_at_close(
        &a,
        owners(&[("1000", "1000"), ("2000", "2000"), ("500", "500")]),
        Point::After(9),
    )
    .unwrap()
    .unwrap();
    let amounts: Vec<_> = treatment
        .destinations
        .iter()
        .map(|d| d.amount.amount())
        .collect();
    assert_eq!(
        amounts.iter().copied().sum::<Decimal>(),
        a.denied_nominal_cad.amount()
    );
    assert!((amounts[1] - amounts[0] * Decimal::from(2)).abs() < Decimal::new(1, 23));
    assert!((amounts[0] - amounts[2] * Decimal::from(2)).abs() < Decimal::new(1, 23));
    assert!(
        treatment
            .destinations
            .iter()
            .all(|d| d.effective == Point::After(9))
    );
    assert_eq!(treatment.uncapitalized, Currency::zero());
}

#[test]
fn caps_acquiring_owners_and_does_not_pay_old_holdings_or_empty_pools() {
    let t = owner_capped_at_close(
        &assessment("60", "3"),
        owners(&[("2", "1"), ("2", "20000"), ("0", "90000"), ("40", "0")]),
        Point::After(9),
    )
    .unwrap()
    .unwrap();
    assert_eq!(t.destinations.len(), 2);
    assert_eq!(t.destinations[0].amount, Currency::from_f64(20.));
    assert_eq!(t.destinations[1].amount, Currency::from_f64(40.));
    assert!(
        owner_capped_at_close(
            &assessment("60", "4"),
            owners(&[("2", "1"), ("2", "20000")]),
            Point::After(9)
        )
        .unwrap()
        .is_none()
    );
}

#[test]
fn original_money_grid_conserves_large_and_subcent_denials() {
    for total in [
        Decimal::MAX,
        Decimal::MAX / Decimal::from(3),
        Decimal::new(1, 28),
        Decimal::new(1234567, 4),
    ] {
        let t = owner_capped_at_close(
            &assessment(&total.to_string(), "1"),
            owners(&[("1", "1"), ("19", "19"), ("7", "7"), ("2", "2")]),
            Point::After(9),
        )
        .unwrap()
        .unwrap();
        let mut sum = Decimal::ZERO;
        for d in t.destinations {
            let next = sum.checked_add(d.amount.amount()).unwrap();
            assert_eq!(next - sum, d.amount.amount());
            assert_eq!(next - d.amount.amount(), sum);
            sum = next;
        }
        assert_eq!(sum, total);
    }
}

#[test]
fn rejects_conflicting_account_ownership() {
    let mut o = owners(&[("1", "1"), ("1", "1")]);
    let first = o.values().next().unwrap().account;
    o.values_mut().last().unwrap().account = first;
    assert!(owner_capped_at_close(&assessment("1", "1"), o, Point::After(9)).is_err());
}

#[test]
fn mixed_recipients_keep_sheltered_denial_out_of_taxable_basis() {
    let recipients = owners(&[("2", "2"), ("1", "1")])
        .into_values()
        .enumerate()
        .map(|(i, replacement)| ReplacementRecipient {
            replacement,
            usable_basis: i == 0,
        })
        .collect();
    let allocation = mixed_capped_at_close(
        &assessment("60", "3"),
        recipients,
        Point::After(9),
        false,
        "declared_sheltered_assumption",
    )
    .unwrap()
    .unwrap();
    assert!(!allocation.normalized_shortfall);
    assert_eq!(allocation.treatment.destinations.len(), 1);
    assert_eq!(
        allocation.treatment.destinations[0].amount,
        Currency::from_f64(40.)
    );
    assert_eq!(allocation.treatment.uncapitalized, Currency::from_f64(20.));
    assert_eq!(
        allocation.treatment.uncapitalized_reason.as_deref(),
        Some("declared_sheltered_assumption")
    );
}

#[test]
fn sheltered_only_and_mixed_allocations_conserve_extreme_money_without_empty_reason() {
    for money in [Decimal::new(1, 28), Decimal::from(60), Decimal::MAX] {
        for all_sheltered in [false, true] {
            let recipients = owners(&[("2", "1"), ("2", "20000"), ("1", "1")])
                .into_values()
                .enumerate()
                .map(|(i, replacement)| ReplacementRecipient {
                    replacement,
                    usable_basis: !all_sheltered && i == 0,
                })
                .collect();
            let allocation = mixed_capped_at_close(
                &assessment(&money.to_string(), "9"),
                recipients,
                Point::After(9),
                true,
                "assumed_no_usable_basis",
            )
            .unwrap()
            .unwrap();
            assert!(allocation.normalized_shortfall);
            let treatment = allocation.treatment;
            assert_eq!(
                treatment
                    .destinations
                    .iter()
                    .map(|d| d.amount.amount())
                    .sum::<Decimal>()
                    + treatment.uncapitalized.amount(),
                money
            );
            if all_sheltered {
                assert!(treatment.destinations.is_empty());
                assert_eq!(treatment.uncapitalized.amount(), money);
            }
        }
    }
    assert!(
        mixed_capped_at_close(&assessment("60", "3"), vec![], Point::After(9), true, "").is_err()
    );
    assert!(
        mixed_capped_at_close(
            &assessment("60", "3"),
            vec![],
            Point::After(9),
            true,
            "assumption"
        )
        .unwrap()
        .is_none()
    );
}

#[test]
fn explicit_normalization_keeps_household_denial_and_conserves_all_basis() {
    for money in [Decimal::from(60), Decimal::new(1, 28), Decimal::MAX] {
        let assessed = assessment(&money.to_string(), "4");
        let recipients = || owners(&[("2", "1"), ("2", "20000"), ("40", "0"), ("0", "90000")]);
        assert!(
            owner_capped_at_close(&assessed, recipients(), Point::After(9))
                .unwrap()
                .is_none()
        );
        let allocation = normalized_owner_capped_at_close(&assessed, recipients(), Point::After(9))
            .unwrap()
            .unwrap();
        assert!(allocation.normalized_shortfall);
        assert_eq!(
            allocation
                .treatment
                .destinations
                .iter()
                .map(|d| d.amount.amount())
                .sum::<Decimal>(),
            money
        );
        assert_eq!(allocation.treatment.uncapitalized, Currency::zero());
        assert!(
            allocation
                .treatment
                .destinations
                .iter()
                .all(|d| d.account == AccountId::from_path_local(2, 0)
                    || d.account == AccountId::from_path_local(2, 1))
        );
        if money == Decimal::from(60) {
            assert_eq!(
                allocation.treatment.destinations[0].amount,
                Currency::from_f64(20.)
            );
            assert_eq!(
                allocation.treatment.destinations[1].amount,
                Currency::from_f64(40.)
            );
        }
        assert_eq!(assessed.affected_units.amount(), units("4"));
        assert_eq!(assessed.denied_nominal_cad.amount(), money);
    }
    // Neither old-only holdings nor an exited buyer supplies a positive weight.
    assert!(
        normalized_owner_capped_at_close(
            &assessment("60", "4"),
            owners(&[("40", "0"), ("0", "90000")]),
            Point::After(9)
        )
        .unwrap()
        .is_none()
    );
    let ordinary = normalized_owner_capped_at_close(
        &assessment("60", "3"),
        owners(&[("2", "1"), ("2", "20000")]),
        Point::After(9),
    )
    .unwrap()
    .unwrap();
    assert!(!ordinary.normalized_shortfall);
    assert_eq!(
        ordinary.treatment,
        owner_capped_at_close(
            &assessment("60", "3"),
            owners(&[("2", "1"), ("2", "20000")]),
            Point::After(9)
        )
        .unwrap()
        .unwrap()
    );
}
