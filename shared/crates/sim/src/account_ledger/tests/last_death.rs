//! The last death: stated beside the first, it ends the run with its month.
//! Every figure is invented.

use super::*;
use crate::runner::accounts::{Allocation, Market, run};
use domain::tax_attribution::TaxAttribution;
use std::ops::ControlFlow;

/// Ada and Ben, Ada owning the taxable lots, with the deaths `first` (Ada's)
/// and `last` stated.
fn facts(first: Option<usize>, last: Option<usize>) -> OwnerOpening {
    let [ada, ben] = filers();
    OwnerOpening {
        filers: [ada, ben],
        purchase_owner: TaxAttribution::SoleOwner(ada),
        cash_interest_owner: TaxAttribution::SoleOwner(ada),
        first_death: first.map(|month| FirstDeath {
            month,
            died: ada,
            elects_out_of_rollover: false,
        }),
        last_death: last.map(|month| LastDeath { month }),
    }
}

fn book(first: Option<usize>, last: Option<usize>) -> Result<Ledger, String> {
    let o = opening(vec![lot(Asset::Stock, 300_000., 120_000., 110_000.)]);
    configured(&o, &rules(), &facts(first, last))
}

/// What a run over `horizon` months, cut at the last death, left: each
/// month's stock share, the estate and the year's assessed tax.
fn lived(mut book: Ledger, horizon: usize) -> (Vec<f64>, f64, f64) {
    let (mut months, mut estate) = (vec![], 0.);
    let end = book.end_of_run(horizon);
    run(
        &mut book,
        &mut (),
        0..end,
        |_, _, _| {
            Ok::<_, ()>(Allocation {
                level: 1.,
                target: 0.6,
                decision: (),
            })
        },
        |_, _, _, _| (quiet_spending(0., 1_500., 0., 0.), ()),
        |_, m| Market {
            returns: [0.004 + 0.003 * (m as f64).sin(), 0.002],
            closing_level: 1.,
        },
        |_, _, _, receipt, _| {
            months.push(receipt.stock);
            if let Some(at) = receipt.estate {
                estate = at;
            }
            Ok(ControlFlow::Continue(()))
        },
    )
    .unwrap();
    (months, estate, book.assessed_tax)
}

#[test]
fn the_run_ends_with_the_month_of_the_last_death() {
    // In the opening month, both deaths in one month; in a December, where
    // the year's close is the run's; in a January, whose run closes the year
    // before and the month; in the horizon's last month.
    for (first, last) in [(0, 0), (4, 11), (4, 12), (12, 12), (4, 23)] {
        let (months, estate, assessed) = lived(book(Some(first), Some(last)).unwrap(), 24);
        assert_eq!(months.len(), last + 1);
        // A run whose horizon is the month of the last death lives the same
        // months, and quotes the same estate from its second return.
        let (cut, quoted, living) = lived(book(Some(first), None).unwrap(), last + 1);
        assert_eq!(months[..last], cut[..last]);
        assert!((estate - quoted).abs() < 0.05, "{estate} {quoted}");
        assert!(estate > 0.);
        // Its own return is the death's: the deemed gain is in the tax.
        assert!(assessed > living, "{assessed} {living}");
    }
    // A last death after the horizon leaves it as it is.
    assert_eq!(book(Some(4), Some(30)).unwrap().end_of_run(24), 24);
}

#[test]
fn a_last_death_needs_a_first_in_its_month_or_before_it() {
    assert!(book(None, Some(5)).is_err());
    assert!(book(Some(6), Some(5)).is_err());
    assert!(book(Some(5), Some(5)).is_ok());
}

#[test]
fn no_one_is_paid_after_their_death_and_no_month_follows_the_last() {
    let mut b = book(Some(0), Some(1)).unwrap();
    b.pass_at_death(0, 1.);
    let mut paid = quiet_spending(0., 0., 0., 0.);
    let market = Market {
        returns: [0.; 2],
        closing_level: 1.,
    };
    paid.wages.as_mut().unwrap()[0].usd = 1.;
    let refused = |b: &Ledger, spending| b.clone().run_month(1., 0.6, spending, &market).err();
    let why = refused(&b, &paid).unwrap();
    assert!(why.contains("pay or benefits after a death"), "{why}");
    let quiet = quiet_spending(0., 0., 0., 0.);
    assert_eq!(refused(&b, &quiet), None);
    b.pass_at_death(1, 1.);
    let why = refused(&b, &quiet).unwrap();
    assert!(why.contains("a month after the last death"), "{why}");
}

/// Months `from..to` of a quiet life.
fn live(b: &mut Ledger, from: usize, to: usize) {
    for month in from..to {
        b.record_wages(1., Some([Wages::default(); 2]));
        b.pay(month, 0., 0., 0., 0.).unwrap();
        b.pass_at_death(month, 1.);
    }
}

#[test]
fn a_path_states_its_own_deaths_on_a_copy_of_the_book() {
    let death = |month| facts(Some(month), None).first_death;
    let last = |month| Some(LastDeath { month });
    // Stated after the opening, the deaths are those of a book opened with
    // them, and clearing them gives the book opened with none.
    let mut stated = book(None, None).unwrap();
    stated.state_deaths(death(4), last(11)).unwrap();
    let mut cleared = stated.clone();
    cleared.state_deaths(None, None).unwrap();
    assert_eq!(
        lived(stated, 24),
        lived(book(Some(4), Some(11)).unwrap(), 24)
    );
    assert_eq!(lived(cleared, 24), lived(book(None, None).unwrap(), 24));

    // Mid-life, only months not yet modeled can change.
    let mut b = book(Some(9), Some(10)).unwrap();
    live(&mut b, 0, 3);
    assert!(b.state_deaths(death(2), None).is_err());
    assert!(b.state_deaths(death(6), last(5)).is_err());
    assert!(b.state_deaths(None, last(5)).is_err());
    let mut stranger = death(5).unwrap();
    stranger.died = MemberId::from_path_local(9, 9);
    assert!(b.state_deaths(Some(stranger), None).is_err());
    // A refusal leaves what was stated.
    assert_eq!(b.end_of_run(24), 11);
    b.state_deaths(death(3), last(8)).unwrap();
    assert_eq!(b.end_of_run(24), 9);

    // Once the first has passed, a copy states another last death or none,
    // and the transfer stays.
    live(&mut b, 3, 5);
    assert_eq!(b.ledger.state.who.died, [Some(3), None]);
    assert!(b.state_deaths(death(6), None).is_err());
    assert!(b.state_deaths(None, last(4)).is_err());
    let mut survived = b.clone();
    survived.state_deaths(None, None).unwrap();
    assert_eq!(survived.end_of_run(24), 24);
    assert_eq!(survived.ledger.state.who.died, [Some(3), None]);
    b.state_deaths(None, last(5)).unwrap();
    live(&mut b, 5, 6);
    assert_eq!(b.ledger.state.who.died, [Some(3), Some(5)]);
    assert!(b.state_deaths(None, None).is_err());
}
