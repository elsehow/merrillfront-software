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
        positions: vec![Some(ada)],
        purchase_owner: TaxAttribution::SoleOwner(ada),
        cash_interest_owner: TaxAttribution::SoleOwner(ada),
        wages_usd: [0.; 2],
        opening_loss_owner: ada,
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
/// month's resources, the estate and the year's assessed tax.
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
        |_, _, receipt, _| {
            months.push(receipt.resources);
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
    let mut b = book(Some(3), None).unwrap();
    assert!(b.set_last_death(Some(LastDeath { month: 2 })).is_err());
    b.set_last_death(Some(LastDeath { month: 3 })).unwrap();
    // The first death is not cleared or moved past the last.
    assert!(b.set_first_death(None).is_err());
    let [ada, _] = filers();
    let later = FirstDeath {
        month: 4,
        died: ada,
        elects_out_of_rollover: false,
    };
    assert!(b.set_first_death(Some(later)).is_err());
    // The last is cleared first.
    b.set_last_death(None).unwrap();
    b.set_first_death(None).unwrap();
    assert!(b.set_last_death(Some(LastDeath { month: 3 })).is_err());
    // After the first death has passed, the last may follow it.
    let mut b = book(Some(0), None).unwrap();
    b.record_wages(0, 1., Some([Wages::default(); 2]));
    b.pass_at_death(0, 1.);
    assert!(b.set_last_death(Some(LastDeath { month: 0 })).is_err());
    b.set_last_death(Some(LastDeath { month: 1 })).unwrap();
    assert_eq!(b.end_of_run(24), 2);
}

#[test]
#[should_panic(expected = "a month after the last death")]
fn no_month_after_the_last_death_is_modeled() {
    let mut b = book(Some(0), Some(0)).unwrap();
    b.record_wages(0, 1., Some([Wages::default(); 2]));
    b.pass_at_death(0, 1.);
    b.record_wages(1, 1., Some([Wages::default(); 2]));
}
