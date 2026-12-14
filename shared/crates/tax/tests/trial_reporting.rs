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

#[test]
fn native_expatriation_allocates_before_losses_then_uses_the_proved_year() {
    use tax::engine::trial::{Expatriation, ExpatriationTrial, expatriation_trial};
    let mut baseline = year();
    baseline.people[0].us = vec![(EmploymentSalary, d("300000"))];
    let disposition = Expatriation {
        st_gains: d("400000"),
        lt_gains: d("1200000"),
        st_losses: d("50000"),
        lt_losses: d("100000"),
        exclusion: d("800000"),
    };
    let (result, allocation) = expatriation_trial(&ExpatriationTrial {
        trial: baseline.clone(),
        disposition: disposition.clone(),
    })
    .unwrap();
    // Half the gross gains are excluded in each character; losses follow.
    assert_eq!(allocation.exclusion, d("800000"));
    assert_eq!(allocation.st, d("150000"));
    assert_eq!(allocation.lt, d("500000"));
    assert_eq!(result.us_taxable_st, allocation.st);
    assert_eq!(result.us_taxable_lt, allocation.lt);
    baseline.people[0].us.push((RealizedSTCGUS, allocation.st));
    baseline.people[0].us.push((RealizedLTCGUS, allocation.lt));
    assert_eq!(result, trial(&baseline).unwrap());

    let loss = Expatriation {
        st_gains: Decimal::ZERO,
        lt_gains: Decimal::ZERO,
        st_losses: d("1000"),
        lt_losses: d("9000"),
        exclusion: d("800000"),
    };
    let allocation = loss.allocate().unwrap();
    assert_eq!(allocation.exclusion, Decimal::ZERO);
    assert_eq!((allocation.st, allocation.lt), (d("-1000"), d("-9000")));
    assert!(
        Expatriation {
            exclusion: d("-1"),
            ..loss
        }
        .allocate()
        .is_err()
    );
}

#[test]
fn expatriation_prices_short_term_at_ordinary_rates_and_long_term_at_preferred_rates() {
    use tax::engine::trial::{Expatriation, ExpatriationTrial, expatriation_trial};
    let mut baseline = year();
    baseline.people[0].us = vec![(EmploymentSalary, d("300000"))];
    let before = trial(&baseline).unwrap();
    for (st, lt, regular) in [("10000", "0", "2400"), ("0", "10000", "1500")] {
        let (after, _) = expatriation_trial(&ExpatriationTrial {
            trial: baseline.clone(),
            disposition: Expatriation {
                st_gains: d(st),
                lt_gains: d(lt),
                st_losses: Decimal::ZERO,
                lt_losses: Decimal::ZERO,
                exclusion: Decimal::ZERO,
            },
        })
        .unwrap();
        assert_eq!(after.us_regular - before.us_regular, d(regular));
        assert_eq!(after.us_niit - before.us_niit, d("380"));
    }
}

#[test]
fn unrepresentable_allocations_and_merged_gains_are_refused() {
    use tax::engine::trial::{Expatriation, ExpatriationTrial, expatriation_trial};
    let bound = Decimal::from_i128_with_scale(1_i128 << 50, 2);
    let mut baseline = year();
    baseline.people[0].us = vec![(RealizedSTCGUS, bound)];
    let disposition = Expatriation {
        st_gains: d(".01"),
        lt_gains: Decimal::ZERO,
        st_losses: Decimal::ZERO,
        lt_losses: Decimal::ZERO,
        exclusion: Decimal::ZERO,
    };
    assert!(
        expatriation_trial(&ExpatriationTrial {
            trial: baseline.clone(),
            disposition: disposition.clone(),
        })
        .unwrap_err()
        .to_string()
        .contains("merged expatriation gain")
    );
    assert!(
        expatriation_trial(&ExpatriationTrial {
            trial: baseline.clone(),
            disposition: Expatriation {
                st_gains: bound + d(".01"),
                ..disposition.clone()
            },
        })
        .unwrap_err()
        .to_string()
        .contains("magnitude exceeds")
    );
    // The scenario and year merge the same facet before classification.
    let (result, _) = expatriation_trial(&ExpatriationTrial {
        trial: baseline.clone(),
        disposition: Expatriation {
            st_gains: Decimal::ZERO,
            st_losses: bound,
            ..disposition.clone()
        },
    })
    .unwrap();
    assert_eq!(result.us_taxable_st, Decimal::ZERO);
    let huge = Expatriation {
        st_gains: Decimal::MAX,
        lt_gains: Decimal::MAX,
        ..disposition
    };
    assert!(huge.allocate().is_err());
    baseline.people[0].us = vec![
        (OrdinaryInterest, Decimal::MAX),
        (OrdinaryInterest, Decimal::MAX),
    ];
    assert!(
        trial(&baseline)
            .unwrap_err()
            .to_string()
            .contains("trial facet amounts")
    );
}
