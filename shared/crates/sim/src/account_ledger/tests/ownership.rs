use super::*;
use domain::{
    contribution_share::{ContributionShare, ContributionShares},
    id::MemberId,
    tax_attribution::TaxAttribution,
};
use rust_decimal::Decimal;

fn joint() -> Ownership {
    joint_with(Decimal::new(25, 2))
}

/// Two filers' joint account, the first with `share` of it.
fn joint_with(share: Decimal) -> Ownership {
    let a = MemberId::from_path_local(1, 1);
    let b = MemberId::from_path_local(1, 2);
    let shares = ContributionShares::new(BTreeMap::from([
        (a, ContributionShare::new(share).unwrap()),
        (b, ContributionShare::new(Decimal::ONE - share).unwrap()),
    ]))
    .unwrap();
    Ownership {
        filers: [a, b],
        taxable: TaxAttribution::joint(shares).unwrap(),
        first_death: Some(FirstDeath {
            month: 5,
            died: a,
            elects_out_of_rollover: false,
        }),
    }
}

#[test]
fn ownership_cannot_name_an_unassessed_third_person() {
    let mut f = joint();
    let o = opening(vec![]);
    let stranger = MemberId::from_path_local(1, 3);
    f.taxable = TaxAttribution::SoleOwner(stranger);
    assert!(attributed(&o, &rules(), &f).is_err());
    let mut f = joint();
    f.first_death.as_mut().unwrap().died = stranger;
    assert!(attributed(&o, &rules(), &f).is_err());
}

#[test]
fn a_share_finer_than_the_books_hold_is_refused() {
    let o = opening(vec![]);
    assert!(attributed(&o, &rules(), &joint_with(Decimal::new(33_333_333, 8))).is_ok());
    let finer = attributed(&o, &rules(), &joint_with(Decimal::new(333_333_333, 9)));
    assert!(finer.unwrap_err().contains("at most eight decimals"));
}

fn owner_opening() -> OwnerOpening {
    let [a, b] = joint().filers;
    OwnerOpening {
        filers: [a, b],
        purchase_owner: TaxAttribution::SoleOwner(a),
        cash_interest_owner: TaxAttribution::SoleOwner(b),
        first_death: None,
        last_death: None,
    }
}

fn near(got: f64, expected: f64) {
    assert!((got - expected).abs() < 1e-8, "{got} != {expected}");
}

#[test]
fn lots_closest_to_their_cost_sell_first_and_canadian_cost_pools_by_filer() {
    // Three stock lots of $100, all held more than a year: the first two the
    // first filer's at US costs 20 and 40, the third the second filer's at 80
    // (a Canadian loss of 100). $150 is raised from the lots closest to their
    // US cost: all of the third, then half of the second.
    let mut third = lot(Asset::Stock, 100., 80., 200.);
    third.acquired = Some(Date::from_ymd(2028, 12, 1).unwrap());
    let o = opening(vec![
        lot(Asset::Stock, 100., 20., 10.),
        lot(Asset::Stock, 100., 40., 50.),
        bens(third),
    ]);
    let facts = owner_opening();
    let mut book = configured(&o, &rules(), &facts).unwrap();
    assert_eq!(book.spend(150., 1., 0).unwrap(), 0.);
    near(book.gains()[0][1], 30.);
    near(book.gains()[0][2], 35.);
    near(book.gains()[1][1], 20.);
    near(book.gains()[1][2], -100.);
    near(book.ledger.held.pair[STOCK].canadian_cost(0), 45.);
    near(book.ledger.held.pair[STOCK].canadian_cost(1), 0.);
    let quote = book.tax_on_gains_to_date(1.);
    book.close_tax_year(11, 1., false);
    assert_eq!(book.pending(), quote);
    assert_eq!(book.banks()[0][2], 0.);
    assert_eq!(book.banks()[1][2], 50.);
}

#[test]
fn each_payout_uses_its_source_owner_and_later_purchases_follow_explicit_shares() {
    let o = opening(vec![
        lot(Asset::Stock, 100., 100., 100.),
        bens(lot(Asset::Stock, 300., 300., 300.)),
        lot(Asset::Bond, 200., 100., 100.),
        held(0, Asset::Cash, 1200.),
        held(2, Asset::Stock, 300.),
    ]);
    let mut facts = owner_opening();
    facts.purchase_owner = joint().taxable;
    let mut paying = rules();
    paying.stock_payout_yield = 0.12;
    paying.bond_payout_yield = 0.06;
    paying.cash_interest = 1.01_f64.powi(12) - 1.;
    paying.rebalancing_rule.invest_cash = true;
    let mut book = configured(&o, &paying, &facts).unwrap();
    book.grow([0.01, 0.005]);
    near(book.payouts()[0][0], 1.);
    near(book.payouts()[1][0], 3.);
    near(book.payouts()[0][1], 1.);
    near(book.payouts()[1][1], 12.);
    // A review invests the whole dollars of cash in bonds, at a target just
    // under the stock share, inside the band, so nothing else trades.
    let cash = book.balances()[0][CASH];
    assert_eq!(cash.fract(), 0.);
    let target = book.stock_share() - 0.001;
    book.order(1, 1., target, 0, true).unwrap();
    assert_eq!(book.balances()[0][CASH], 0.);
    near(
        book.ledger.held.pair[BOND].owned_units(0),
        200. + cash * 0.25,
    );
    near(book.ledger.held.pair[BOND].owned_units(1), cash * 0.75);
    near(
        book.ledger.held.pair[BOND].canadian_cost(0),
        100. + cash * 0.25,
    );
    near(book.ledger.held.pair[BOND].canadian_cost(1), cash * 0.75);
    assert_eq!(book.spend(200., 1., 1).unwrap(), 0.);
    // The bonds bought this month are at their cost, so a sale of them could be
    // a loss beside their own purchase, and the first owner's older lot is sold
    // instead: $200 of proceeds and $160.33 of pooled basis. The remaining
    // fraction of a cent stays with the pool.
    near(book.gains()[0][2], 39.67);
    near(
        book.ledger.held.pair[BOND].canadian_cost(0),
        100. + cash * 0.25 - 160.33,
    );
    near(book.gains()[1][2], 0.);
}

#[test]
fn wages_and_opening_losses_affect_the_assessment_of_the_named_filer() {
    let quote = |wages: [f64; 2], loss_owner: usize| {
        let mut o = opening(vec![lot(Asset::Stock, 300_000., 0., 0.)]);
        o.carried_losses[loss_owner][2] = 4_000_000;
        let facts = owner_opening();
        let mut book = configured(&o, &rules(), &facts).unwrap();
        let pay = wages.map(|w| Wages { usd: w, cad: w });
        book.record_wages(0, 1., Some(pay));
        let deferred = book.deferred_gain_tax(0, 1., 1);
        book.spend(300_000., 1., 0).unwrap();
        assert_eq!(deferred, book.tax_on_gains_to_date(1.));
        book.close_tax_year(11, 1., false);
        // The bill is the whole return; the gain tax is what the sale adds.
        assert_eq!(book.realized_gain_tax, deferred);
        book.realized_gain_tax
    };
    assert!(quote([180_000., 20_000.], 1) > quote([20_000., 180_000.], 1));
    assert!(quote([180_000., 20_000.], 1) > quote([180_000., 20_000.], 0));
}

#[path = "annual.rs"]
mod annual;

#[path = "lean_examples.rs"]
mod lean_examples;
