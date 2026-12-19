//! The broker's reporting fields are readings of the proved return,
//! with independent 2026 arithmetic examples on invented people.
use cashflow::TaxFacet::*;
use domain::time::Date;
use rust_decimal::Decimal;
use std::str::FromStr;
use tax::engine::trial::{Trial, TrialPerson, trial};

fn d(s: &str) -> Decimal {
    Decimal::from_str(s).unwrap()
}

fn year() -> Trial {
    Trial {
        year: 2026,
        usd_per_cad: Decimal::ONE,
        joint: true,
        people: vec![
            TrialPerson {
                born: Date::from_ymd(1980, 1, 1).unwrap(),
                us: vec![
                    (EmploymentSalary, d("300000")),
                    (RealizedLTCGUS, d("100000")),
                ],
                canada: vec![
                    (OrdinaryInterest, d("100000")),
                    (RealizedGainCA, d("100000")),
                ],
                canada_losses: d("40000"),
            },
            TrialPerson {
                born: Date::from_ymd(1982, 1, 1).unwrap(),
                us: vec![],
                canada: vec![],
                canada_losses: Decimal::ZERO,
            },
        ],
        us_losses: (Decimal::ZERO, Decimal::ZERO),
    }
}

#[test]
fn report_parts_reconcile_to_the_return_and_use_enacted_figures() {
    let r = trial(&year()).unwrap();
    // $300k wages less the enacted $32,200 joint deduction. The four
    // ordinary bands give 2,480 + 9,120 + 24,332 + 13,536 = 49,468.
    assert_eq!(r.us_ordinary_income, d("267800"));
    assert_eq!(r.us_ordinary_tax, d("49468"));
    assert_eq!(r.us_lt_income, d("100000"));
    assert_eq!(r.us_lt_tax, d("15000"));
    assert_eq!(r.us_niit, d("3800"));
    assert_eq!(r.us_ordinary_rate, d(".24"));
    assert_eq!(r.us_lt_rate, d(".15"));
    assert_eq!(r.us_nii, d("100000"));
    assert_eq!(r.us_regular, r.us_ordinary_tax + r.us_lt_tax);
    assert_eq!(
        r.us_before_credits,
        r.us_regular + r.us_minimum + r.us_niit + r.us_additional
    );
    let c = &r.canada[0];
    // C$100k gain includes C$50k, then the C$40k allowable bank.
    assert_eq!(c.taxable_gain, d("10000"));
    assert_eq!(c.loss_applied, d("40000"));
    assert_eq!(c.losses, Decimal::ZERO);
    assert_eq!(c.taxable_income, d("110000"));
    assert_eq!(c.regular_tax, c.federal_tax + c.bc_tax);
    assert_eq!(c.before_credits, c.regular_tax + c.minimum_tax);
    assert_eq!(c.marginal_rate, d(".31")); // 20.5% federal + 10.5% BC
}

#[test]
fn minimum_tax_excess_and_new_losses_are_reported_by_the_same_return() {
    let mut t = year();
    t.people[0].canada = vec![
        (OrdinaryInterest, d("300000")),
        (RealizedGainCA, d("1000000")),
    ];
    t.people[0].canada_losses = d("500000");
    let r = trial(&t).unwrap();
    let c = &r.canada[0];
    assert_eq!(c.taxable_gain, Decimal::ZERO);
    assert!(c.minimum_tax > d("50000"));
    assert_eq!(c.before_credits, c.regular_tax + c.minimum_tax);
    t.people[0].canada = vec![(RealizedGainCA, d("-20000"))];
    assert_eq!(trial(&t).unwrap().canada[0].losses, d("510000"));
}
