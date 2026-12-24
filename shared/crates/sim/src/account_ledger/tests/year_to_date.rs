//! The opening year's own figures before the opening: the opening states them
//! as the ledger's tallies hold them, so the year's first close assesses the
//! whole year, and the US's instalments count what was withheld before the
//! opening. Every figure is invented.

use super::*;

fn near(got: f64, expected: f64) {
    assert!((got - expected).abs() < 1e-8, "{got} != {expected}");
}

/// Nothing of the year before the opening.
fn nothing() -> YearToDate {
    YearToDate {
        pay: [[0; 2]; 2],
        benefits: [[0; 4]; 2],
        leave: [[0; 2]; 2],
        withheld: [[0; 2]; 2],
        payouts: [[0; 2]; 2],
        gains: [[0; 3]; 2],
        rows: Default::default(),
    }
}

/// The invented household opening in `month` of 2030 with `to_date`, and
/// `next` the base of the year's instalments.
fn opened(month: u32, to_date: YearToDate, next: [u64; 2]) -> Result<Ledger, String> {
    let o = Opening {
        start: YearMonth::new(2030, month).unwrap(),
        year_to_date: to_date,
        tax_position: TaxPosition {
            next,
            ..opening(vec![]).tax_position
        },
        ..opening(vec![held(0, Asset::Cash, 9_000.)])
    };
    household(&o, &rules())
}

#[test]
fn a_march_opening_that_states_its_year_to_date_closes_the_year_as_a_january_one() {
    // January opens and is told two months of Ada's pay, withholding and
    // Ben's CPP; then its tallies are given a payout and two sales.
    let mut january = opened(1, nothing(), [0; 2]).unwrap();
    let wages = [
        Wages {
            usd: 0.,
            cad: 6_300.,
        },
        Wages::default(),
    ];
    let income = [
        IncomeTax {
            withheld: Withheld {
                canada: Wages {
                    usd: 0.,
                    cad: 1_400.,
                },
                ..Withheld::default()
            },
            ..IncomeTax::default()
        },
        IncomeTax {
            cpp_cad: 700.,
            ..IncomeTax::default()
        },
    ];
    for _ in 0..2 {
        january.record_wages(0, 1., Some(wages));
        january.record_income(1., Some(income));
    }
    let tallies = &mut january.ledger.state.tallies;
    tallies.payouts = [[310 * 100 * year::FINE, 45 * 100 * year::FINE], [0; 2]];
    tallies.gains = [[1_700 * 100, 2_300 * 100, 3_100 * 100], [0; 3]];
    tallies.rows = [
        [
            vec![[1_700 * 100, 1_200 * 100]],
            vec![[2_300 * 100, 1_900 * 100]],
        ],
        [vec![], vec![]],
    ];
    // March states the same as its year to date.
    let to_date = YearToDate {
        pay: january.ledger.state.pay.total,
        benefits: january.ledger.state.annual.benefits,
        leave: january.ledger.state.annual.leave,
        withheld: january.ledger.state.annual.withheld,
        payouts: [[310 * 100, 45 * 100], [0; 2]],
        gains: january.ledger.state.tallies.gains,
        rows: january.ledger.state.tallies.rows.clone(),
    };
    assert_ne!(to_date.pay, [[0; 2]; 2]);
    let mut march = opened(3, to_date, [0; 2]).unwrap();
    assert_eq!(march.ledger.state.pay.total, january.ledger.state.pay.total);
    assert_eq!(
        march.ledger.state.annual.withheld,
        january.ledger.state.annual.withheld
    );
    assert_eq!(
        march.ledger.state.annual.benefits,
        january.ledger.state.annual.benefits
    );
    assert_eq!(
        march.ledger.state.tallies.payouts,
        january.ledger.state.tallies.payouts
    );
    assert_eq!(
        march.ledger.state.tallies.rows,
        january.ledger.state.tallies.rows
    );
    near(march.pending(), january.pending());
    near(march.income_withheld, january.income_withheld);
    let mut empty = opened(3, nothing(), [0; 2]).unwrap();
    for (path, end) in [(&mut january, 11), (&mut march, 9), (&mut empty, 9)] {
        path.close_tax_year(end, 1., false);
    }
    assert!(march.assessed_tax > empty.assessed_tax);
    near(march.assessed_tax, january.assessed_tax);
    near(march.pending(), january.pending());
    // A year of months that pay nothing: the first year's balance and the
    // second's instalments fall due, moving cash and what is owed alike.
    for (path, end) in [(&mut january, 11), (&mut march, 9)] {
        let first = path.pending() - path.total();
        for month in end + 1..end + 12 {
            path.pay(month, 0., 0., 0., 0.).unwrap();
        }
        path.close_tax_year(end + 12, 1., false);
        near(path.pending() - path.total(), first);
    }
}

#[test]
fn the_us_instalments_count_what_was_withheld_before_the_opening() {
    // A base of $4,100 for the year: by September 15 three quarters of it,
    // $3,075, are due toward the US, less what was withheld toward it.
    let september = |withheld: u64| {
        let to_date = YearToDate {
            withheld: [[withheld, 0], [0; 2]],
            ..nothing()
        };
        let mut l = opened(7, to_date, [4_100 * 100, 0]).unwrap();
        for month in 0..3 {
            l.begin_month(month, [0; 3], 0.).unwrap();
            // No estimate holds the instalments back here.
            l.ledger.state.estimate = [u64::MAX / 4; 2];
            l.pay(month, 0., 0., 0., 0.).unwrap();
            l.grow([0.; 2]);
        }
        l.ledger.state.owing.this.demanded[books::paying::US]
    };
    assert_eq!(september(0), 3_075 * 100);
    assert_eq!(september(1_000 * 100), 2_075 * 100);
    assert_eq!(september(3_200 * 100), 0);
}

#[test]
fn the_opening_refuses_a_year_to_date_it_cannot_hold() {
    assert!(opened(1, nothing(), [0; 2]).is_ok());
    // Nothing of a year precedes its January.
    let paid = YearToDate {
        pay: [[1, 0], [0; 2]],
        ..nothing()
    };
    assert!(opened(1, paid.clone(), [0; 2]).is_err());
    assert!(opened(2, paid, [0; 2]).is_ok());
    let sold = YearToDate {
        rows: [[vec![[1, 0]], vec![]], [vec![], vec![]]],
        ..nothing()
    };
    assert!(opened(1, sold, [0; 2]).is_err());
    // Payouts the tallies' fine units cannot hold.
    let paid_out = YearToDate {
        payouts: [[0, u64::MAX], [0; 2]],
        ..nothing()
    };
    assert!(opened(5, paid_out, [0; 2]).is_err());
}
