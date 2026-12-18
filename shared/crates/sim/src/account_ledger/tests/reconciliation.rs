use super::*;
use crate::runner::accounts;
use rust_decimal::{Decimal, prelude::ToPrimitive};
use std::ops::ControlFlow;
use tax::engine::{OneName, one_name_with_baseline};

fn near(got: f64, expected: f64) {
    assert!((got - expected).abs() < 1e-8, "{got} != {expected}");
}

#[test]
fn the_scheduled_settlement_carries_two_year_closes() {
    let date = |year, month, day| Date::from_ymd(year, month, day).unwrap();
    let december = date(2030, 12, 1);
    let january = date(2031, 1, 1);
    let rows = [
        (date(2020, 1, 1), 600_000, 120_000, 120_000),
        (date(2029, 12, 1), 250_000, 400_000, 900_000),
    ];
    let mut positions = vec![held(0, Asset::Cash, 100.)];
    for (acquired, quantity, us, canada) in rows {
        let mut position = lot(Asset::Stock, quantity.into(), us.into(), canada.into());
        position.acquired = Some(acquired);
        positions.push(position);
    }
    let year_one = [-120_000, 0, -40_000].map(Decimal::from);
    let year_two = [0, 200_000, 120_000].map(Decimal::from);

    let mut opening = opening(positions);
    opening.start = YearMonth::from_date(december);
    opening.us_filing_status = FilingStatus::Single;
    opening.dates_of_birth.truncate(1);
    let mut rules = rules();
    rules.review_months.clear();
    let mut scheduled = Ledger::open(&opening, &rules).unwrap();

    // This is the annual engine on the two years' sales, with no sale on the
    // other months.
    let first = OneName {
        year: december.year(),
        joint: false,
        born: opening.dates_of_birth[0],
        spouse_born: None,
        wages: Decimal::ZERO,
        dividends: Decimal::ZERO,
        interest: Decimal::ZERO,
        us_short: year_one[0],
        us_long: year_one[1],
        canada_gain: year_one[2],
        us_losses: (Decimal::ZERO, Decimal::ZERO),
        canada_losses: Decimal::ZERO,
        usd_per_cad: Decimal::ONE,
    };
    let (carry, baseline) = one_name_with_baseline(&first).unwrap();
    assert_eq!(carry.tax, baseline);
    assert!(carry.us_losses.0 > Decimal::ZERO && carry.canada_losses > Decimal::ZERO);
    let second = OneName {
        year: january.year(),
        us_short: year_two[0],
        us_long: year_two[1],
        canada_gain: year_two[2],
        us_losses: carry.us_losses,
        canada_losses: carry.canada_losses,
        ..first
    };
    let (assessment, baseline) = one_name_with_baseline(&second).unwrap();
    let bill = (assessment.tax - baseline).to_f64().unwrap();
    assert!(bill > 1_000.);
    let check_carry = |l: &Ledger, expected: tax::engine::OneNameYear| {
        let carried = [
            expected.us_losses.0,
            expected.us_losses.1,
            expected.canada_losses,
        ];
        for (got, expected) in l.banks[0].into_iter().zip(carried) {
            near(got, expected.to_f64().unwrap());
        }
    };

    let months = accounts::run(
        &mut scheduled,
        &mut (),
        0..15,
        |_, book, month| {
            match month {
                1 => {
                    check_carry(book, carry);
                    assert_eq!(book.gains, [[0.; 3]; 2]);
                    assert_eq!(book.pending, 0.);
                }
                2 => {
                    for (got, expected) in book.gains[0].into_iter().zip(year_two) {
                        near(got, expected.to_f64().unwrap());
                    }
                    assert_eq!(book.pending, 0.);
                }
                13 => {
                    check_carry(book, assessment);
                    assert_eq!(book.gains, [[0.; 3]; 2]);
                    near(book.pending, bill);
                    near(book.resources(), book.available() - bill);
                }
                _ => {}
            }
            Ok::<_, ()>(accounts::Allocation {
                target: 1.,
                level: 1.,
                decision: (),
            })
        },
        |_, _, month, _| {
            let essential = match month {
                0 => 200_100.,
                1 => 300_000.,
                13 => 100.,
                _ => 0.,
            };
            (
                accounts::Spending {
                    income_tax: None,
                    wages: None,
                    income: 0.,
                    essential,
                    flexible: 0.,
                    extra: 0.,
                    payout_rate: 0.,
                },
                essential,
            )
        },
        |_, month| accounts::Market {
            returns: [if month == 0 { 1. } else { 0. }, 0.],
            closing_level: 1.,
        },
        |_, month, receipt, essential| {
            near(receipt.paid.essential, essential);
            assert_eq!(receipt.paid.unfunded, 0.);
            Ok(if month == 13 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            })
        },
    )
    .unwrap();
    assert_eq!(months, 14);
    near(scheduled.realized_gain_tax, bill);
    assert_eq!(scheduled.pending, 0.);
    near(scheduled.total(), 1_000_000. - bill - 100.);
    near(
        scheduled.books[STOCK].units(),
        500_000. - (bill + 100.) / 2.,
    );
    // Funding the prior year's tax realizes a gain in the new tax year.
    // Ten percent of the proceeds is basis. A partial sale removes only
    // whole cents of that cost, carrying the fraction with the remaining lot.
    let proceeds = bill + 100.;
    near(
        scheduled.gains[0][1],
        proceeds - (proceeds * 10.).floor() / 100.,
    );
}
