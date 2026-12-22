use super::*;
use crate::runner::accounts;
use rust_decimal::{Decimal, prelude::ToPrimitive};
use std::ops::ControlFlow;
use tax::engine::{
    Household,
    account::{self, Assessment, CapitalLosses, Filer, Year},
};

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
    let mut scheduled = household(&opening, &rules()).unwrap();

    // This is the annual engine on the two years' gains, with no sale on the
    // other months. The household's gains are all its first filer's.
    let [ada, ben] = filers();
    let couple = Household::citizens_in_canada(&[
        (ada, opening.dates_of_birth[0], None),
        (ben, opening.dates_of_birth[1], None),
    ]);
    let assess = |year: i32, gains: [Decimal; 3], carried: CapitalLosses| {
        let first = Filer {
            us_short: gains[0],
            us_long: gains[1],
            canada_gain: gains[2],
            carried,
            ..Filer::default()
        };
        account::assess(
            &couple,
            &Year {
                year,
                table: 2026,
                joint: true,
                joint_before: true,
                usd_per_cad: Decimal::ONE,
                filers: &[first, Filer::default()],
            },
        )
        .unwrap()
    };
    let carry = assess(december.year(), year_one, CapitalLosses::default());
    assert_eq!(carry.incremental_tax, Decimal::ZERO);
    assert!(carry.carried[0].us_short > 0 && carry.carried[0].canada > 0);
    let assessment = assess(january.year(), year_two, carry.carried[0]);
    let bill = assessment.incremental_tax.to_f64().unwrap();
    assert!(bill > 1_000.);
    let check_carry = |l: &Ledger, expected: &Assessment| {
        let carried = expected.carried[0];
        let carried = [carried.us_short, carried.us_long, carried.canada];
        for (got, expected) in l.banks()[0].into_iter().zip(carried) {
            near(got, expected as f64 / 100.);
        }
    };

    // The stock lots' units, the taxable cash and the gains as April begins.
    let mut april = (0., 0., [[0.; 3]; 2]);
    let months = accounts::run(
        &mut scheduled,
        &mut april,
        0..18,
        |april, book, month| {
            match month {
                1 => {
                    check_carry(book, &carry);
                    assert_eq!(book.gains(), [[0.; 3]; 2]);
                    assert_eq!(book.pending(), 0.);
                }
                // The second year's tax is pending from its sale, as the
                // year so far's, and its close leaves it so.
                2 => {
                    for (got, expected) in book.gains()[0].into_iter().zip(year_two) {
                        near(got, expected.to_f64().unwrap());
                    }
                    near(book.pending(), bill);
                }
                13 => {
                    check_carry(book, &assessment);
                    assert_eq!(book.gains(), [[0.; 3]; 2]);
                    near(book.pending(), bill);
                    near(book.resources(), book.available() - bill);
                }
                // The second year's tax falls due in April. Canada's March
                // instalment toward the third year, which has no tax so far,
                // is a prepayment of it.
                14 | 15 => near(book.pending(), bill),
                16 => {
                    let canada = book.state.owing.this.demanded[books::paying::CANADA];
                    near(book.pending(), bill - canada as f64 / 100.);
                    let cash = book.state.cash.accounts[book.taxable].cash as f64 / 100.;
                    *april = (book.books[STOCK].units(), cash, book.gains());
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
                16 => 100.,
                _ => 0.,
            };
            (quiet_spending(0., essential, 0., 0.), essential)
        },
        |_, month| accounts::Market {
            returns: [if month == 0 { 1. } else { 0. }, 0.],
            closing_level: 1.,
        },
        |_, month, receipt, essential| {
            near(receipt.paid.essential, essential);
            assert_eq!(receipt.paid.unfunded, 0.);
            Ok(if month == 16 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            })
        },
    )
    .unwrap();
    assert_eq!(months, 17);
    near(scheduled.realized_gain_tax, bill);
    // The next year's instalments, of the base the second year's return
    // makes: Canada's in March and the US's in April. What is pending is the
    // third year so far: the tax on April's sale, none at this income, less
    // those instalments.
    let instalments = scheduled.state.owing.this.demanded;
    let [us, canada] = instalments.map(|cents| cents as f64 / 100.);
    assert_eq!(scheduled.tax_on_gains_to_date(1.), 0.);
    near(scheduled.pending(), -us - canada);
    near(scheduled.total(), 1_000_000. - bill - us - canada - 100.);
    // Funding the prior year's tax realizes a gain in the new tax year: in
    // April the rule sells the whole shares, at $2, that raise the balance,
    // the US instalment and the month's spending beyond the cash March left.
    // Ten percent of the proceeds is basis. A partial sale removes only whole
    // cents of that cost, carrying the fraction with the remaining lot.
    let (units, cash, gains) = april;
    let sold = units - scheduled.books[STOCK].units();
    assert_eq!(sold.fract(), 0.);
    let proceeds = 2. * sold;
    let needed = bill + us + 100. - cash;
    assert!(
        proceeds >= needed && proceeds - 2. < needed,
        "{proceeds} {needed}"
    );
    near(
        scheduled.gains()[0][1] - gains[0][1],
        proceeds - (proceeds * 10.).floor() / 100.,
    );
}
